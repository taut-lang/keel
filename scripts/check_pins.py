#!/usr/bin/env python3
"""Keel Microkernel — Native `@verify.pin` Verification & Fail-Closed Self-Test.

Wraps Taut's built-in `taut verify-proofs --pins verify/pins.txt` (D-58) to:
  1. Ensure `build/lean4_export/TautSpecDefs.olean` is freshly exported when `lean` is installed;
  2. Verify all 19 canonical token-SHA256 pins in `verify/pins.txt` and emit a
     strict D-53 non-conflating receipt JSON (`build/pin_receipt.json`);
  3. With `--self-test`, run a fail-closed tamper test in a temp directory proving
     that flipping 1 token in a pinned kernel function is strictly rejected while
     comment/whitespace edits remain hash-invariant.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = ROOT / "build"
EXPORT_DIR = BUILD_DIR / "lean4_export"
PINS_FILE = ROOT / "verify" / "pins.txt"


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    existing = env.get("PATH", "")
    extra_paths = [
        str(Path.home() / ".local" / "bin"),
        str(Path.home() / ".elan" / "bin"),
        "/opt/homebrew/bin",
    ]
    parts = [p for p in existing.split(":") if p]
    for p in extra_paths:
        if os.path.isdir(p) and p not in parts:
            parts.append(p)
    env["PATH"] = ":".join(parts)
    if "TAUT_STD_DIR" not in env:
        default_std = Path.home() / ".local" / "share" / "taut" / "std"
        if default_std.is_dir():
            env["TAUT_STD_DIR"] = str(default_std)
    return env


def find_tool(candidates: list[str], env: dict[str, str]) -> str | None:
    for c in candidates:
        if os.path.isabs(c) and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
        found = shutil.which(c, path=env.get("PATH"))
        if found:
            return found
    return None


def ensure_taut_spec_olean(env: dict[str, str]) -> bool:
    """Build TautSpecDefs.olean if `lean` is available so Lean proof audit passes."""
    lean = find_tool(
        [str(Path.home() / ".elan" / "bin" / "lean"), "/opt/homebrew/bin/lean", "lean"],
        env,
    )
    if not lean:
        return False
    olean = EXPORT_DIR / "TautSpecDefs.olean"
    if not olean.is_file():
        res = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "verify_lean4.py")],
            cwd=str(ROOT),
            env=env,
        )
        if res.returncode != 0:
            raise RuntimeError("verify_lean4.py failed while preparing TautSpecDefs.olean")
    return True


def run_verify(taut: str, pins_path: Path, root_dir: Path, receipt_out: Path, env: dict[str, str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [
            taut,
            "verify-proofs",
            "--pins",
            str(pins_path),
            "--root",
            str(root_dir),
            "--report-json",
            str(receipt_out),
        ],
        cwd=str(ROOT),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )


def run_self_test(taut: str, env: dict[str, str]) -> None:
    with tempfile.TemporaryDirectory(prefix="keel_pin_selftest_") as td:
        tmp = Path(td)
        shutil.copytree(ROOT / "kernel", tmp / "kernel")
        shutil.copytree(ROOT / "proofs", tmp / "proofs")
        shutil.copytree(ROOT / "verify", tmp / "verify")

        # 1. Comment & whitespace edit MUST remain hash-invariant (PASS)
        cap_file = tmp / "kernel" / "cap.taut"
        orig = cap_file.read_text(encoding="utf-8")
        commented = orig.replace(
            "(parent & requested) & (63 as UInt64)",
            "(parent & requested) & (63 as UInt64)  // whitespace + comment invariance test",
            1,
        )
        if commented == orig:
            raise RuntimeError("self-test setup failed: cap_attenuate_rights pattern not found")
        cap_file.write_text(commented, encoding="utf-8")
        r_comment = run_verify(taut, tmp / "verify" / "pins.txt", tmp, tmp / "r1.json", env)
        if r_comment.returncode != 0:
            raise RuntimeError(
                f"self-test FAILED: comment edit unexpectedly broke pin:\n{r_comment.stdout}"
            )

        # 2. 1-token semantic tamper MUST fail closed (NON-ZERO exit)
        tampered = orig.replace(
            "(parent & requested) & (63 as UInt64)",
            "(parent | requested) & (63 as UInt64)",
            1,
        )
        if tampered == orig:
            raise RuntimeError("self-test setup failed: tamper pattern not found")
        cap_file.write_text(tampered, encoding="utf-8")
        r_tamper = run_verify(taut, tmp / "verify" / "pins.txt", tmp, tmp / "r2.json", env)
        if r_tamper.returncode == 0:
            raise RuntimeError("self-test FAILED: 1-token semantic tamper was NOT rejected!")

    print(
        "[pins]  self-test PASS: comment/whitespace invariance verified + 1-token tamper rejected fail-closed!",
        flush=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Keel native @verify.pin manifest")
    parser.add_argument("--self-test", action="store_true", help="Run fail-closed tamper self-test")
    args = parser.parse_args()

    env = build_env()
    taut = find_tool(["taut", str(Path.home() / ".local" / "bin" / "taut")], env)
    if not taut:
        raise RuntimeError("`taut` CLI not found in PATH")

    has_lean = ensure_taut_spec_olean(env)
    if has_lean:
        env["LEAN_PATH"] = str(EXPORT_DIR)

    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    receipt = BUILD_DIR / "pin_receipt.json"
    res = run_verify(taut, PINS_FILE, ROOT, receipt, env)
    print(res.stdout.rstrip("\n"), flush=True)
    if res.returncode != 0:
        return res.returncode

    data = json.loads(receipt.read_text(encoding="utf-8"))
    if not data.get("ok") or not data.get("d53_non_conflating"):
        raise RuntimeError(f"FAIL-CLOSED: unexpected receipt payload: {data}")
    pins_layer = data["layers"]["source_token_pins"]
    if pins_layer["verified"] != pins_layer["total"] or pins_layer["total"] < 19:
        raise RuntimeError(f"FAIL-CLOSED: incomplete pin verification: {pins_layer}")

    if args.self_test:
        run_self_test(taut, env)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
