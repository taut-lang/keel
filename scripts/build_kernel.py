#!/usr/bin/env python3
"""Keel Microkernel Build & ELF64 0-Undefined-Symbol Gate.

Builds the Pure-Taut `@mem.no_heap` microkernel (`kernel/boot.taut`) into a
freestanding ELF64 relocatable object (`--lib obj --no-runtime`), strictly
audits its ELF64 header and `SHT_SYMTAB` for ZERO undefined runtime symbols,
assembles the minimal `< 100 LOC` architecture HAL (`arch/<arch>/hal.S`),
and links the final bootable ELF64 image with `ld.lld`.
"""

from __future__ import annotations

import argparse
import os
import shutil
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = ROOT / "build"

ARCH_SPECS = {
    "riscv64": {
        "taut_target": "riscv64-freestanding",
        "clang_target": "riscv64-unknown-none-elf",
        "clang_extra": ["-march=rv64gc", "-mabi=lp64d", "-mcmodel=medany"],
        "e_machine": 243,  # EM_RISCV
        "e_machine_name": "EM_RISCV",
        "hal_s": ROOT / "arch" / "riscv64" / "hal.S",
        "linker_ld": ROOT / "arch" / "riscv64" / "linker.ld",
    },
    "aarch64": {
        "taut_target": "aarch64-freestanding",
        "clang_target": "aarch64-unknown-none-elf",
        "clang_extra": ["-mcpu=cortex-a72"],
        "e_machine": 183,  # EM_AARCH64
        "e_machine_name": "EM_AARCH64",
        "hal_s": ROOT / "arch" / "aarch64" / "hal.S",
        "linker_ld": ROOT / "arch" / "aarch64" / "linker.ld",
    },
}

SHT_SYMTAB = 2
SHN_UNDEF = 0
STT_SECTION = 3
STT_FILE = 4


def find_tool(candidates: list[str], path: str | None = None) -> str:
    for c in candidates:
        if os.path.isabs(c) and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
        found = shutil.which(c, path=path)
        if found:
            return found
    raise RuntimeError(f"required tool not found; tried: {candidates}")


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    existing = env.get("PATH", "")
    # Preserve existing PATH first (e.g. GitHub Actions $GITHUB_PATH), then append
    # local user/Homebrew fallback locations (keeping ~/.local/bin ahead of /opt/homebrew/bin).
    extra_paths = [
        str(Path.home() / ".local" / "bin"),
        "/opt/homebrew/opt/llvm/bin",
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


def run(cmd: list[str], env: dict[str, str], label: str) -> None:
    print(f"[build] {label}: {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=str(ROOT), env=env)
    if res.returncode != 0:
        raise RuntimeError(f"{label} failed with exit code {res.returncode}")


def parse_elf64_sections(data: bytes) -> tuple[int, int, list[dict]]:
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise RuntimeError("not an ELF binary")
    ei_class = data[4]
    ei_data = data[5]
    if ei_class != 2 or ei_data != 1:
        raise RuntimeError(
            f"expected ELF64 little-endian (class=2, data=1), got class={ei_class}, data={ei_data}"
        )
    e_type, e_machine = struct.unpack_from("<HH", data, 16)
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    if e_shoff == 0 or e_shnum == 0:
        raise RuntimeError("ELF binary has no section header table")

    raw_shdrs = []
    for idx in range(e_shnum):
        off = e_shoff + idx * e_shentsize
        (
            sh_name,
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign,
            sh_entsize,
        ) = struct.unpack_from("<IIQQQQIIQQ", data, off)
        raw_shdrs.append(
            {
                "name_off": sh_name,
                "type": sh_type,
                "flags": sh_flags,
                "addr": sh_addr,
                "offset": sh_offset,
                "size": sh_size,
                "link": sh_link,
                "info": sh_info,
                "entsize": sh_entsize,
            }
        )

    shstr = raw_shdrs[e_shstrndx]
    shstr_bytes = data[shstr["offset"] : shstr["offset"] + shstr["size"]]

    def cstr(buf: bytes, off: int) -> str:
        end = buf.find(b"\x00", off)
        if end < 0:
            end = len(buf)
        return buf[off:end].decode("utf-8", errors="replace")

    for s in raw_shdrs:
        s["name"] = cstr(shstr_bytes, s["name_off"])
    return e_type, e_machine, raw_shdrs


def audit_freestanding_object(obj_path: Path, expected_machine: int, machine_name: str) -> dict:
    data = obj_path.read_bytes()
    e_type, e_machine, sections = parse_elf64_sections(data)
    if e_type != 1:
        raise RuntimeError(f"{obj_path}: expected ET_REL (1), got e_type={e_type}")
    if e_machine != expected_machine:
        raise RuntimeError(
            f"{obj_path}: expected {machine_name} ({expected_machine}), got e_machine={e_machine}"
        )

    defined_syms: set[str] = set()
    undef_syms: list[str] = []

    for sec in sections:
        if sec["type"] != SHT_SYMTAB or sec["entsize"] == 0:
            continue
        strtab = sections[sec["link"]]
        str_bytes = data[strtab["offset"] : strtab["offset"] + strtab["size"]]
        count = sec["size"] // sec["entsize"]
        for i in range(1, count):
            off = sec["offset"] + i * sec["entsize"]
            st_name, st_info, _st_other, st_shndx, _st_value, _st_size = struct.unpack_from(
                "<IBBHQQ", data, off
            )
            st_type = st_info & 0xF
            if st_type in (STT_SECTION, STT_FILE):
                continue
            end = str_bytes.find(b"\x00", st_name)
            name = str_bytes[st_name : (end if end >= 0 else len(str_bytes))].decode(
                "utf-8", errors="replace"
            )
            if not name:
                continue
            if st_shndx == SHN_UNDEF:
                undef_syms.append(name)
            else:
                defined_syms.add(name)

    if undef_syms:
        raise RuntimeError(
            f"FAIL-CLOSED 0-undef gate violated in {obj_path}: undefined symbols = {undef_syms}"
        )
    if "keel_main" not in defined_syms:
        raise RuntimeError(f"FAIL-CLOSED: exported entry `keel_main` missing from {obj_path}")
    if "keel_boot_magic" not in defined_syms:
        raise RuntimeError(f"FAIL-CLOSED: `@codegen.used` symbol `keel_boot_magic` missing from {obj_path}")

    sec_sizes = {s["name"]: s["size"] for s in sections if s["name"]}
    text_total = sum(sz for name, sz in sec_sizes.items() if name == ".text" or name.startswith(".text."))
    if text_total == 0:
        raise RuntimeError(f"FAIL-CLOSED: executable `.text*` section missing from {obj_path}")

    return {
        "obj_bytes": len(data),
        "defined_count": len(defined_syms),
        "undef_count": len(undef_syms),
        "text_bytes": text_total,
        "sec_sizes": sec_sizes,
    }


def inspect_elf_sizes(elf_path: Path) -> dict[str, int]:
    data = elf_path.read_bytes()
    e_type, _e_machine, sections = parse_elf64_sections(data)
    if e_type != 2:
        raise RuntimeError(f"{elf_path}: expected ET_EXEC (2), got e_type={e_type}")
    sizes = {"elf_bytes": len(data)}
    for name in (".text", ".rodata", ".data", ".bss"):
        sizes[name] = sum(s["size"] for s in sections if s["name"] == name)
    return sizes


def build_arch(arch: str, backend: str, opt: str, link_elf: bool, env: dict[str, str]) -> dict:
    spec = ARCH_SPECS[arch]
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    taut = find_tool(["taut", str(Path.home() / ".local" / "bin" / "taut")], env.get("PATH"))

    obj_path = BUILD_DIR / f"keel-{arch}-{backend}.o"
    taut_cmd = [
        taut,
        "build",
        "kernel/boot.taut",
        "--target",
        spec["taut_target"],
        "--backend",
        backend,
        "--lib",
        "obj",
        "--no-runtime",
        "--opt",
        opt,
        "-o",
        str(obj_path),
    ]
    ll_path = BUILD_DIR / f"keel-{arch}-{backend}.ll"
    # Workaround for Taut RV64 LLVM code-model defect: `taut-llvm` currently
    # lowers `riscv64-freestanding` with default `medlow` (`R_RISCV_HI20`),
    # whereas RISC-V kernels load at 0x8000_0000 and require `-mcmodel=medany`.
    # Capture Taut's exact emitted LLVM IR and re-compile with `-mcmodel=medany`.
    needs_rv64_medany = arch == "riscv64" and backend == "llvm"
    if needs_rv64_medany:
        taut_cmd.extend(["--emit-llvm", str(ll_path)])

    run(taut_cmd, env, f"taut build ({arch}/{backend})")

    audit = audit_freestanding_object(obj_path, spec["e_machine"], spec["e_machine_name"])
    print(
        f"[gate] PASS ELF64 0-undef ({arch}/{backend}): "
        f"{spec['e_machine_name']}({spec['e_machine']}), "
        f"{audit['obj_bytes']} B, {audit['defined_count']} defined syms, "
        f"0 undefined syms, .text*={audit['text_bytes']} B",
        flush=True,
    )

    result = {"arch": arch, "backend": backend, "obj": str(obj_path), "audit": audit}
    if not link_elf:
        return result

    clang = find_tool(["/opt/homebrew/opt/llvm/bin/clang", "/opt/homebrew/bin/clang", "clang"], env.get("PATH"))
    lld = find_tool(["/opt/homebrew/opt/llvm/bin/ld.lld", "/opt/homebrew/bin/ld.lld", "ld.lld"], env.get("PATH"))

    link_obj = obj_path
    if needs_rv64_medany:
        medany_obj = BUILD_DIR / f"keel-{arch}-{backend}-medany.o"
        run(
            [
                clang,
                f"--target={spec['clang_target']}",
                *spec["clang_extra"],
                "-ffreestanding",
                "-nostdlib",
                f"-{opt}",
                "-Wno-override-module",
                "-c",
                str(ll_path),
                "-o",
                str(medany_obj),
            ],
            env,
            f"re-lower LLVM IR with -mcmodel=medany ({arch})",
        )
        medany_audit = audit_freestanding_object(
            medany_obj, spec["e_machine"], spec["e_machine_name"]
        )
        print(
            f"[gate] PASS ELF64 0-undef ({arch}/{backend}-medany): "
            f"{spec['e_machine_name']}({spec['e_machine']}), "
            f"{medany_audit['obj_bytes']} B, {medany_audit['defined_count']} defined syms, "
            f"0 undefined syms",
            flush=True,
        )
        link_obj = medany_obj

    hal_obj = BUILD_DIR / f"hal-{arch}.o"
    asm_cmd = [
        clang,
        f"--target={spec['clang_target']}",
        "-ffreestanding",
        "-nostdlib",
        *spec["clang_extra"],
        "-c",
        str(spec["hal_s"]),
        "-o",
        str(hal_obj),
    ]
    run(asm_cmd, env, f"assemble hal.S ({arch})")

    suffix = "" if backend == "kova" else f"-{backend}"
    elf_path = BUILD_DIR / f"keel-{arch}{suffix}.elf"
    ld_cmd = [
        lld,
        "-nostdlib",
        "--gc-sections",
        "-T",
        str(spec["linker_ld"]),
        "-o",
        str(elf_path),
        str(hal_obj),
        str(link_obj),
    ]
    run(ld_cmd, env, f"link ELF64 ({arch}/{backend})")

    sizes = inspect_elf_sizes(elf_path)
    print(
        f"[elf]  {elf_path.relative_to(ROOT)}: "
        f".text={sizes['.text']} B, .rodata={sizes['.rodata']} B, "
        f".data={sizes['.data']} B, .bss={sizes['.bss']} B, total={sizes['elf_bytes']} B",
        flush=True,
    )
    result["elf"] = str(elf_path)
    result["sizes"] = sizes
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Build Keel freestanding microkernel images")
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
        help="Taut compiler backend",
    )
    parser.add_argument("--opt", default="O2", help="Optimization level (O0|O1|O2|O3)")
    parser.add_argument(
        "--obj-only",
        action="store_true",
        help="Only compile and verify ELF64 0-undef .o (skip hal.S assembly & ld.lld link)",
    )
    args = parser.parse_args()

    env = build_env()
    arches = ["riscv64", "aarch64"] if args.arch == "all" else [args.arch]
    for arch in arches:
        build_arch(arch, args.backend, args.opt, not args.obj_only, env)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
