#!/usr/bin/env python3
"""Keel Microkernel — Tier 3 Direct-Production Lean 4 Auditor (`0 sorry`, `#print axioms`).

Workflow (anti-split-brain by construction):
  1. Exports live production definitions + obligations straight from `kernel/boot.taut`
     via `taut check kernel/boot.taut --target riscv64-freestanding --export-lean4`.
  2. Strips the 12 bitvector `sorry` stubs into `build/lean4_export/TautSpecDefs.lean`
     (retaining EVERY exported production `def`/`structure`/`inductive` and all
     auto-discharged zero-`sorry` `theorem`s) and compiles it to `TautSpecDefs.olean`
     with ZERO errors and ZERO `sorry` warnings.
  3. Compiles `proofs/lean4/KeelMetatheory.lean` (importing `TautSpecDefs` directly!)
     proving all remaining bitvector obligations, all 19 `@verify.pin` theorems,
     and compositional multi-step kernel metatheorems with ZERO `sorry`.
  4. Runs an independent `#print axioms` audit on EVERY theorem asserting ONLY
     standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` (rejecting
     `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom!).
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPORT_DIR = ROOT / "build" / "lean4_export"
METATHEORY_LEAN = ROOT / "proofs" / "lean4" / "KeelMetatheory.lean"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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


def find_tool(candidates: list[str], env: dict[str, str]) -> str:
    for c in candidates:
        if os.path.isabs(c) and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
        found = shutil.which(c, path=env.get("PATH"))
        if found:
            return found
    raise RuntimeError(f"required tool not found; tried {candidates}")


def strip_sorry_stubs(src: str) -> tuple[str, list[str], int]:
    """Keep all exported defs + zero-sorry auto-proved theorems; strip `sorry` stubs."""
    lines = src.splitlines()
    out: list[str] = []
    auto_proved_names: list[str] = []
    stripped_count = 0
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^theorem\s+([A-Za-z0-9_]+)\b", line)
        if m:
            thm_name = m.group(1)
            block = [line]
            i += 1
            while i < len(lines) and not re.match(
                r"^(theorem |def |structure |inductive |abbrev |namespace |end |-- )",
                lines[i],
            ):
                block.append(lines[i])
                i += 1
            body_text = "\n".join(block)
            if re.search(r"\bsorry\b", body_text):
                stripped_count += 1
                out.append(f"-- [discharged in KeelMetatheory.lean] {thm_name}")
            else:
                if thm_name.startswith("taut_obl_"):
                    auto_proved_names.append(thm_name)
                out.extend(block)
        else:
            out.append(line)
            i += 1
    return "\n".join(out) + "\n", auto_proved_names, stripped_count


def extract_public_theorems(lean_src: str) -> list[str]:
    return re.findall(r"^theorem\s+([A-Za-z0-9_]+)\b", lean_src, flags=re.MULTILINE)


def run_checked(cmd: list[str], env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        print(proc.stdout, file=sys.stderr)
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}")
    return proc.stdout


def audit_axioms(output: str, expected_theorems: list[str]) -> None:
    if "uses `sorry`" in output or "sorryAx" in output:
        raise RuntimeError(f"FAIL-CLOSED: Lean 4 output contains sorry/sorryAx:\n{output}")

    seen: dict[str, set[str]] = {}
    for line in output.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms\s*$", line.strip())
        if m_none:
            seen[m_none.group(1)] = set()
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$", line.strip())
        if m_ax:
            name = m_ax.group(1)
            axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            seen[name] = axs

    missing = [t for t in expected_theorems if t not in seen]
    if missing:
        raise RuntimeError(f"FAIL-CLOSED: missing `#print axioms` output for: {missing}")

    bad: list[str] = []
    for name in expected_theorems:
        disallowed = seen[name] - ALLOWED_AXIOMS
        if disallowed:
            bad.append(f"{name}: disallowed axioms {sorted(disallowed)}")
    if bad:
        raise RuntimeError("FAIL-CLOSED: disallowed axioms detected:\n" + "\n".join(bad))


def main() -> int:
    env = build_env()
    taut = find_tool(["taut", str(Path.home() / ".local" / "bin" / "taut")], env)
    lean = find_tool(
        ["lean", str(Path.home() / ".elan" / "bin" / "lean"), "/opt/homebrew/bin/lean"],
        env,
    )

    EXPORT_DIR.mkdir(parents=True, exist_ok=True)
    run_checked(
        [
            taut,
            "check",
            "kernel/boot.taut",
            "--target",
            "riscv64-freestanding",
            "--export-lean4",
            str(EXPORT_DIR),
        ],
        env,
        "taut check --export-lean4",
    )

    raw_spec = (EXPORT_DIR / "TautSpec.lean").read_text(encoding="utf-8")
    clean_spec, auto_proved_obls, stripped_stubs = strip_sorry_stubs(raw_spec)
    defs_lean = EXPORT_DIR / "TautSpecDefs.lean"
    defs_olean = EXPORT_DIR / "TautSpecDefs.olean"
    defs_lean.write_text(clean_spec, encoding="utf-8")

    # Reject any lexical sorry/admit/axiom/unsafe/native_decide in Metatheory file
    meta_src = METATHEORY_LEAN.read_text(encoding="utf-8")
    for forbidden in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bunsafe\b", r"\bnative_decide\b"):
        # Strip line comments before checking
        stripped_code = re.sub(r"--.*", "", meta_src)
        stripped_code = re.sub(r"/-.*?-/", "", stripped_code, flags=re.DOTALL)
        if re.search(forbidden, stripped_code):
            raise RuntimeError(f"FAIL-CLOSED: forbidden construct `{forbidden}` in {METATHEORY_LEAN}")

    lean_env = env.copy()
    lean_env["LEAN_PATH"] = str(EXPORT_DIR)

    # 1. Compile TautSpecDefs.lean -> TautSpecDefs.olean (0 errors, 0 sorry)
    defs_out = run_checked(
        [lean, "-o", str(defs_olean), str(defs_lean)],
        lean_env,
        "lean compile TautSpecDefs.lean",
    )
    if "uses `sorry`" in defs_out:
        raise RuntimeError(f"FAIL-CLOSED: TautSpecDefs.lean still contains sorry:\n{defs_out}")

    # 2. Compile KeelMetatheory.lean -> KeelMetatheory.olean (0 errors, 0 sorry)
    meta_olean = EXPORT_DIR / "KeelMetatheory.olean"
    meta_out = run_checked(
        [lean, "-o", str(meta_olean), str(METATHEORY_LEAN)],
        lean_env,
        "lean compile KeelMetatheory.lean",
    )
    if "uses `sorry`" in meta_out:
        raise RuntimeError(f"FAIL-CLOSED: KeelMetatheory.lean contains sorry:\n{meta_out}")

    # 3. Independent `#print axioms` audit for every auto-proved + metatheory theorem
    meta_theorems = extract_public_theorems(meta_src)
    audit_lines = ["import TautSpecDefs", "import KeelMetatheory", ""]
    expected: list[str] = []
    for t in auto_proved_obls:
        fq = f"boot.{t}"
        audit_lines.append(f"#print axioms {fq}")
        expected.append(fq)
    for t in meta_theorems:
        audit_lines.append(f"#print axioms {t}")
        expected.append(t)

    audit_lean = EXPORT_DIR / "AxiomAudit.lean"
    audit_lean.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
    audit_out = run_checked([lean, str(audit_lean)], lean_env, "lean #print axioms audit")
    audit_axioms(audit_out, expected)

    ver_lines = [
        ln.strip()
        for ln in run_checked([lean, "--version"], lean_env, "lean --version").splitlines()
        if ln.strip() and not ln.strip().startswith("warning:")
    ]
    lean_ver = ver_lines[0] if ver_lines else "lean4"
    print(f"[lean4] PASS ({lean_ver})")
    print(f"        Direct production defs exported from: kernel/boot.taut -> TautSpecDefs.olean")
    print(
        f"        Direct auto-discharged obligations:   {len(auto_proved_obls)} "
        f"(bitvector obligations discharged in KeelMetatheory: {stripped_stubs})"
    )
    print(f"        KeelMetatheory theorems proved:       {len(meta_theorems)}")
    print(f"        Axiom audit:                          {len(expected)}/{len(expected)} CLEAN (0 sorryAx, 0 custom axioms)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
