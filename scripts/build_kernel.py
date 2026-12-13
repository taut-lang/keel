#!/usr/bin/env python3
"""Keel Microkernel Build & ELF64 0-Undefined-Runtime-Symbol Gate (M1).

Builds BOTH the Pure-Taut `@mem.no_heap` microkernel (`kernel/boot.taut`) AND
the Pure-Taut userspace payload (`user/hello_ipc.taut`) into freestanding ELF64
relocatable objects (`--lib obj --no-runtime`), strictly audits their ELF64
headers and `SHT_SYMTAB` for ZERO undefined runtime symbols (allowing ONLY
explicit minimal HAL symbols), verifies ZERO `R_RISCV_HI20` medlow relocations
(DEF-68 closed!), assembles `arch/<arch>/hal.S`, and links the final bootable
ELF64 image with `ld.lld` (asserting 0 undefined symbols in final ELF64).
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

KERNEL_ALLOWED_HAL_SYMS = {
    "keel_arch_enable_mmu",
    "keel_arch_enter_user",
    "keel_arch_read_user_u8",
    "keel_arch_write_user_u64",
}

USER_ALLOWED_HAL_SYMS = {
    "keel_ecall",
}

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
SHT_RELA = 4
SHN_UNDEF = 0
STT_SECTION = 3
STT_FILE = 4
R_RISCV_HI20 = 26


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


def audit_freestanding_object(
    obj_path: Path,
    expected_machine: int,
    machine_name: str,
    required_defined: list[str],
    required_section: str,
    allowed_undef: set[str],
) -> dict:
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

    forbidden_undef = [s for s in undef_syms if s not in allowed_undef]
    if forbidden_undef:
        raise RuntimeError(
            f"FAIL-CLOSED 0-undef-runtime gate violated in {obj_path}: forbidden undefined symbols = {forbidden_undef}"
        )
    for req in required_defined:
        if req not in defined_syms:
            raise RuntimeError(f"FAIL-CLOSED: exported symbol `{req}` missing from {obj_path}")

    # DEF-68 permanent guard: RV64 objects MUST have ZERO medlow `R_RISCV_HI20` relocations!
    if expected_machine == 243:
        for sec in sections:
            if sec["type"] == SHT_RELA and sec["entsize"] >= 24:
                for off in range(sec["offset"], sec["offset"] + sec["size"], sec["entsize"]):
                    _r_off, r_info, _r_add = struct.unpack_from("<QQq", data, off)
                    if (r_info & 0xFFFFFFFF) == R_RISCV_HI20:
                        raise RuntimeError(
                            f"FAIL-CLOSED DEF-68: {obj_path} emitted medlow R_RISCV_HI20 in `{sec['name']}`!"
                        )

    sec_sizes = {s["name"]: s["size"] for s in sections if s["name"]}
    if required_section not in sec_sizes or sec_sizes[required_section] == 0:
        raise RuntimeError(
            f"FAIL-CLOSED: required section `{required_section}` missing/empty in {obj_path} (have {sorted(sec_sizes)})"
        )
    text_total = sum(
        sz for name, sz in sec_sizes.items() if name == ".text" or name.startswith(".text.") or name == ".user.text"
    )

    return {
        "obj_bytes": len(data),
        "defined_count": len(defined_syms),
        "hal_undef": sorted(undef_syms),
        "text_bytes": text_total,
        "sec_sizes": sec_sizes,
    }


def namespace_user_rodata_syms(obj_path: Path) -> None:
    """Workaround for DEF-73: Kova ELF64 emits `.L_ro_cstr_*` with `STB_GLOBAL` linkage,
    colliding when linking two freestanding `.o` files (`kernel` + `user`). Rename the
    same-length 6-byte prefix `.L_ro_` -> `.L_ur_` strictly inside `user-*.o`'s `.strtab`."""
    data = bytearray(obj_path.read_bytes())
    _e_type, _e_machine, sections = parse_elf64_sections(bytes(data))
    for sec in sections:
        if sec["name"] == ".strtab" and sec["size"] > 0:
            s0 = sec["offset"]
            s1 = s0 + sec["size"]
            chunk = bytes(data[s0:s1]).replace(b"\x00.L_ro_", b"\x00.L_ur_")
            data[s0:s1] = chunk
    obj_path.write_bytes(bytes(data))


def inspect_elf_sizes(elf_path: Path) -> dict[str, int]:
    data = elf_path.read_bytes()
    e_type, _e_machine, sections = parse_elf64_sections(data)
    if e_type != 2:
        raise RuntimeError(f"{elf_path}: expected ET_EXEC (2), got e_type={e_type}")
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
            if st_shndx == SHN_UNDEF:
                end = str_bytes.find(b"\x00", st_name)
                name = str_bytes[st_name : (end if end >= 0 else len(str_bytes))].decode(
                    "utf-8", errors="replace"
                )
                if name:
                    undef_syms.append(name)
    if undef_syms:
        raise RuntimeError(f"FAIL-CLOSED: final ELF64 {elf_path} has undefined symbols: {undef_syms}")
    sizes = {"elf_bytes": len(data)}
    for name in (".text", ".rodata", ".user.text", ".user.rodata", ".data", ".bss", ".user.bss"):
        sizes[name] = sum(s["size"] for s in sections if s["name"] == name)
    return sizes


def build_arch(arch: str, backend: str, opt: str, link_elf: bool, env: dict[str, str]) -> dict:
    spec = ARCH_SPECS[arch]
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    taut = find_tool(["taut", str(Path.home() / ".local" / "bin" / "taut")], env.get("PATH"))

    # 1. Build Pure-Taut microkernel (`kernel/boot.taut`) — ZERO `.ll` medany workaround (DEF-68 closed!)
    kern_obj = BUILD_DIR / f"keel-{arch}-{backend}.o"
    run(
        [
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
            str(kern_obj),
        ],
        env,
        f"taut build kernel ({arch}/{backend})",
    )
    k_audit = audit_freestanding_object(
        kern_obj,
        spec["e_machine"],
        spec["e_machine_name"],
        required_defined=["keel_main", "keel_boot_magic", "keel_trap_dispatch"],
        required_section=".text.boot",
        allowed_undef=KERNEL_ALLOWED_HAL_SYMS,
    )
    print(
        f"[gate] PASS kernel ELF64 0-undef-rt ({arch}/{backend}): "
        f"{spec['e_machine_name']}({spec['e_machine']}), {k_audit['obj_bytes']} B, "
        f"{k_audit['defined_count']} defined, hal_imports={len(k_audit['hal_undef'])}, "
        f".text.boot={k_audit['sec_sizes']['.text.boot']} B",
        flush=True,
    )

    # 2. Build Pure-Taut userspace payload (`user/hello_ipc.taut`)
    user_obj = BUILD_DIR / f"user-{arch}-{backend}.o"
    run(
        [
            taut,
            "build",
            "user/hello_ipc.taut",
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
            str(user_obj),
        ],
        env,
        f"taut build user ({arch}/{backend})",
    )
    u_audit = audit_freestanding_object(
        user_obj,
        spec["e_machine"],
        spec["e_machine_name"],
        required_defined=["user_main"],
        required_section=".user.text",
        allowed_undef=USER_ALLOWED_HAL_SYMS,
    )
    namespace_user_rodata_syms(user_obj)
    print(
        f"[gate] PASS user   ELF64 0-undef-rt ({arch}/{backend}): "
        f"{spec['e_machine_name']}({spec['e_machine']}), {u_audit['obj_bytes']} B, "
        f"{u_audit['defined_count']} defined, hal_imports={u_audit['hal_undef']}, "
        f".user.text={u_audit['sec_sizes']['.user.text']} B",
        flush=True,
    )

    result = {
        "arch": arch,
        "backend": backend,
        "kernel_obj": str(kern_obj),
        "user_obj": str(user_obj),
        "kernel_audit": k_audit,
        "user_audit": u_audit,
    }
    if not link_elf:
        return result

    clang = find_tool(["/opt/homebrew/opt/llvm/bin/clang", "/opt/homebrew/bin/clang", "clang"], env.get("PATH"))
    lld = find_tool(["/opt/homebrew/opt/llvm/bin/ld.lld", "/opt/homebrew/bin/ld.lld", "ld.lld"], env.get("PATH"))

    hal_obj = BUILD_DIR / f"hal-{arch}.o"
    run(
        [
            clang,
            f"--target={spec['clang_target']}",
            "-ffreestanding",
            "-nostdlib",
            *spec["clang_extra"],
            "-c",
            str(spec["hal_s"]),
            "-o",
            str(hal_obj),
        ],
        env,
        f"assemble hal.S ({arch})",
    )

    suffix = "" if backend == "kova" else f"-{backend}"
    elf_path = BUILD_DIR / f"keel-{arch}{suffix}.elf"
    run(
        [
            lld,
            "-nostdlib",
            "--gc-sections",
            "-T",
            str(spec["linker_ld"]),
            "-o",
            str(elf_path),
            str(hal_obj),
            str(kern_obj),
            str(user_obj),
        ],
        env,
        f"link ELF64 ({arch}/{backend})",
    )

    sizes = inspect_elf_sizes(elf_path)
    print(
        f"[elf]  {elf_path.relative_to(ROOT)}: "
        f".text={sizes['.text']} B, .rodata={sizes['.rodata']} B, "
        f".user.text={sizes['.user.text']} B, .user.rodata={sizes['.user.rodata']} B, "
        f".bss={sizes['.bss']} B, .user.bss={sizes['.user.bss']} B, total={sizes['elf_bytes']} B",
        flush=True,
    )
    result["elf"] = str(elf_path)
    result["sizes"] = sizes
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Build Keel M1 freestanding microkernel & userspace images")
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
        help="Only compile and verify ELF64 0-undef-runtime .o (skip hal.S assembly & ld.lld link)",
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
