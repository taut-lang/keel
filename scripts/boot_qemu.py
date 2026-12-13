#!/usr/bin/env python3
"""Keel Microkernel Live QEMU Boot & UART Verification Harness.

Boots `build/keel-riscv64*.elf` on `qemu-system-riscv64 -machine virt -bios none`
and `build/keel-aarch64*.elf` on `qemu-system-aarch64 -machine virt -cpu cortex-a72`,
captures serial UART output, and strictly verifies clean exit + all 8 M0+M1 kernel & userspace self-tests.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = ROOT / "build"

REQUIRED_MARKERS = [
    "[KEEL] PASS mmu_wx",
    "[KEEL] PASS frame_alloc",
    "[KEEL] PASS cspace_mono",
    "[KEEL] PASS ipc_pingpong",
    "[KEEL] PASS scheduler",
    "[KEEL] PASS zero_heap",
    "[KEEL] PASS m1_mmu_live",
    "[USER] hello from U-mode/EL0 Pure-Taut task!",
    "[USER] PASS syscalls=5/5 (tid, console, ipc_rt, cap_deny, bad_ptr_deny)",
    "[KEEL] PASS m1_umode_syscall_ipc",
    "[KEEL] ALL_PASS tests=8/8",
]

FORBIDDEN_MARKERS = [
    "[KEEL] FAIL",
    "[KEEL] TRAP",
]


def find_qemu(binary: str) -> str:
    for candidate in (f"/opt/homebrew/bin/{binary}", f"/usr/bin/{binary}", binary):
        if os.path.isabs(candidate) and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
        found = shutil.which(candidate)
        if found:
            return found
    raise RuntimeError(f"QEMU binary `{binary}` not found in PATH")


def qemu_cmd(arch: str, elf_path: Path) -> list[str]:
    if arch == "riscv64":
        return [
            find_qemu("qemu-system-riscv64"),
            "-machine",
            "virt",
            "-bios",
            "none",
            "-nographic",
            "-serial",
            "mon:stdio",
            "-m",
            "128M",
            "-kernel",
            str(elf_path),
        ]
    if arch == "aarch64":
        return [
            find_qemu("qemu-system-aarch64"),
            "-machine",
            "virt",
            "-cpu",
            "cortex-a72",
            "-nographic",
            "-serial",
            "mon:stdio",
            "-m",
            "128M",
            "-kernel",
            str(elf_path),
        ]
    raise RuntimeError(f"unsupported arch: {arch}")


def boot_arch(arch: str, backend: str, timeout_s: float) -> None:
    suffix = "" if backend == "kova" else f"-{backend}"
    elf_path = BUILD_DIR / f"keel-{arch}{suffix}.elf"
    if not elf_path.is_file():
        raise RuntimeError(
            f"missing kernel image {elf_path}; run `python3 scripts/build_kernel.py --arch {arch} --backend {backend}` first"
        )

    cmd = qemu_cmd(arch, elf_path)
    print(f"[qemu] booting {arch} ({backend}): {' '.join(cmd)}", flush=True)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(ROOT),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout_s,
            text=True,
            errors="replace",
        )
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        print(f"--- partial UART ({arch}) ---\n{out}\n--- end ---", file=sys.stderr)
        raise RuntimeError(f"QEMU {arch} timed out after {timeout_s}s without poweroff") from exc

    elapsed_ms = (time.monotonic() - t0) * 1000.0
    out = proc.stdout
    print(f"--- UART output ({arch}/{backend}, {elapsed_ms:.0f} ms, exit={proc.returncode}) ---")
    print(out.rstrip("\n"))
    print("--- end UART ---", flush=True)

    if proc.returncode != 0:
        raise RuntimeError(f"QEMU {arch} ({backend}) exited with non-zero code {proc.returncode}")

    for bad in FORBIDDEN_MARKERS:
        if bad in out:
            raise RuntimeError(f"QEMU {arch} ({backend}) emitted forbidden marker `{bad}`")

    boot_marker = f"[KEEL] BOOT arch={arch}"
    if boot_marker not in out:
        raise RuntimeError(f"QEMU {arch} ({backend}) missing boot marker `{boot_marker}`")

    missing = [m for m in REQUIRED_MARKERS if m not in out]
    if missing:
        raise RuntimeError(f"QEMU {arch} ({backend}) missing PASS markers: {missing}")

    print(
        f"[qemu] PASS {arch} ({backend}): all 8 kernel+M1 userspace tests passed cleanly in {elapsed_ms:.0f} ms!",
        flush=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Live-boot Keel microkernel images in QEMU")
    parser.add_argument(
        "--arch",
        choices=["riscv64", "aarch64", "all"],
        default="all",
        help="Target architecture(s)",
    )
    parser.add_argument(
        "--backend",
        choices=["kova", "llvm"],
        default="kova",
        help="Compiler backend variant to boot",
    )
    parser.add_argument("--timeout", type=float, default=15.0, help="QEMU timeout in seconds")
    args = parser.parse_args()

    arches = ["riscv64", "aarch64"] if args.arch == "all" else [args.arch]
    for arch in arches:
        boot_arch(arch, args.backend, args.timeout)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
