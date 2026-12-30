# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) tiered capability OS written in Pure Taut — scaling from 2.5 KiB-SRAM 32-bit MCUs to hardware-MMU microkernels across RISC-V, ARM, and x86_64.**

[![CI](https://github.com/taut-lang/keel/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/keel/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.1.0)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-2%2C139%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/KeelMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-1%2C185%2F1%2C185%20%C2%B7%2015%2F15%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

Keel compiles a single verified zero-heap Tier-0 core (`core/`) and 70/30 formal `arch/` layer into static OS profiles — from **`keel-mcu32`** (4.54 KB Flash / 2.50 KiB SRAM, `@embed` XIP ROMFS, 0 B RamFS) and **`keel-bare`** up to **`keel-micro`** (Sv39 / AArch64 Stage-1 / x86_64 4-level PT MMU, MCS `SchedContext`, zero-copy `SharedRing`, hierarchical CDT, SMP ticket locks & TLB shootdown, isolated userspace drivers, and live `ksh` shell) — booting **12 / 12** freestanding ELF images on QEMU with **0 Python, 0 Shell, and 0 C files**.

---

## Why Keel?

- **One Verified Core, Three Static OS Profiles**: Compile-time static profile selection (`--profile mcu32|bare|micro`) scales from `2.50 KiB` SRAM on ARM Cortex-M4 & RV32IMAC (`-99.8%` static RAM vs `keel-micro`, `0 B` RamFS/driver/SMP bloat) up to a full hardware-MMU capability microkernel — with **zero kernel heap (`@mem.no_heap`)** and **0 undefined ELF symbols**.
- **70/30 Formal `arch/` & Zero-LLVM 64-Bit Pipeline**: Over `70%` of `arch/` (Sv39/AArch64/x86_64 PTE builders, CSR/sysreg/MPU/PMP bitfields, `comptime` ABI layouts, trap decoding) lives in formally verified Pure Taut, leaving only minimal `.S` stubs assembled by `kova as` (zero `clang`/LLVM required for all 64-bit Kova builds across RV64, AArch64, and x86_64 PVH!).
- **Eliminates Entire OS Exploit Classes at Compile Time**: Target-width `USize`/`ISize` nominal addresses, monotonic CSpace & hierarchical CDT revocation, disjoint physical MMIO leases, `@linear` `IrqAckObligation` & `TlbShootdownToken` (`E0821` single-consumption), CWE-22-proved RamFS, and an interactive U-mode/EL0/Ring3 `ksh` shell passing **10 / 10** live hostile exploit probes (`audit`).
- **O(1) Tier-3 Microkernel Primitives**: Verified 4-word 256-frame bitmap allocator, 2-level 256-priority bitset + SWAR64 round-robin scheduler, direct-handoff Fastpath IPC (`Call`/`ReplyRecv`), and 64 B cache-line SWAR64 page zero/copy — each proved behaviorally equivalent to its scalar spec in Lean 4.
- **Full-Repo 100.00% Formal Certification**: **`1,185 / 1,185`** safe functions locked (`15/15 LOCKED_100`, `0 ALLOWLIST`), **`2,139`** `0-sorry` Lean 4.36.0 theorems across `4/4` entries & `11/11` targets (`0` stripped), **`54 / 54`** `@verify.model_check` BFS models (`27` safety + `27` fault), **`312 / 312`** strict-wired SHA-256 pins, and **`12 / 12`** live QEMU images.

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.6.1`), [Kova](https://github.com/taut-lang/kova) (`kova`, `kova as`), `ld.lld`, and QEMU (`qemu-system-riscv64` / `aarch64` / `x86_64`; plus `clang` + `qemu-system-riscv32`/`arm` for `keel-mcu32`).

```bash
# 1. One-command auto-build & live QEMU boot (Zero-LLVM Kova, RV64 + AArch64 + interactive ksh audit)
taut run tools/boot_qemu/main.taut

# 2. Launch an interactive TTY shell on QEMU — type `help`, `cat /proc/proofs`, `audit`, `halt`
KEEL_ARCH=riscv64 KEEL_INTERACTIVE=1 taut run tools/boot_qemu/main.taut

# 3. Build Pure-Taut OS tools & boot all 12 QEMU images (mcu32 + bare + micro across RV32/M4/RV64/A64/x86_64)
mkdir -p build/tools
taut build tools/build_kernel/main.taut --opt O2 -o build/tools/build_kernel
taut build tools/boot_qemu/main.taut    --opt O2 -o build/tools/boot_qemu
./build/tools/build_kernel --profile all --arch all3 --backend kova --validate-lowering
./build/tools/boot_qemu    --profile all --arch all3 --backend kova
./build/tools/build_kernel --profile mcu32 --arch all && ./build/tools/boot_qemu --profile mcu32 --arch all

# 4. Run full 3-tier verification & unit tests (live=0, allocs=0)
taut test tests/kernel_test.taut --backend kova
taut build tools/verify_lean4/main.taut --opt O2 -o build/tools/verify_lean4 && ./build/tools/verify_lean4
taut build tools/check_pins/main.taut   --opt O2 -o build/tools/check_pins   && ./build/tools/check_pins --min-pins 312 --self-test
```

### Live QEMU Boot Highlights (`keel-mcu32` & `keel-micro` Exploit Audit)

**Tier-0.5 `keel-mcu32` on ARM Cortex-M4 (`mps2-an386`, 4.54 KB Flash, 2.50 KiB SRAM, 0 B RamFS)**:
```text
[KEEL-MCU32] BOOT profile=mcu32 arch=armv7em sram=2560B ramfs=0B arena=0x20000000
[KEEL-MCU32] PASS romfs xip=Keel MCU32 XIP cfg=sram=2560B;ramfs=0B crc=0x258abad9
[KEEL-MCU32] PASS sched_ctx (32b compact MCS)
[KEEL-MCU32] PASS ring (32b wrap 0xFFFFFFFC->0x0000000C)
[KEEL-MCU32] PASS cap (32b mono attenuate)
[KEEL-MCU32] ALL_PASS tests=4/4 arch_id=0x00000002
```

**Tier-2 `keel-micro` interactive U-mode/EL0/Ring3 shell (`ksh> audit`, 10/10 hostile probes blocked)**:
```text
keel> cat /proc/proofs
Tier-1 L0/L1-SMT: 0 Unknown (default checked overflow) | Native Pins: 312/312
Tier-2 ModelCheck: 54/54 exhaustive BFS (27 safety + 27 fault-injected)
Tier-3 Direct Lean 4 v4.36.0 (4/4 entries, 11/11 targets, 0 stripped): 2139/2139 clean (567 metatheory + 169 x86_64 parity + 200 isolation + 72 velocity + 406 multi-entry)
keel> audit
[AUDIT] 1/10 PASS cap_escalation -> PermDenied
[AUDIT] 2/10 PASS kernel_ptr_forgery -> BadUserPtr
[AUDIT] 3/10 PASS path_traversal -> InvalidPath
...
[AUDIT] 9/10 PASS driver_mmio_overlap_and_ro -> MmioOverlap/PermDenied
[AUDIT] 10/10 PASS driver_revoked_and_cross_owner -> LeaseRevoked/PermDenied
[AUDIT] 10/10 hostile probes blocked by formally verified kernel invariants
```

---

## Verified Footprint & Live QEMU Scorecard (`12 / 12` Images PASS)

All freestanding ELF32/ELF64 images are audited by `tools/build_kernel` (`0` undefined symbols, `0 R_RISCV_HI20`, `0` RamFS/driver/SMP/CDT symbols on `keel-mcu32`) and booted live on QEMU. Full footprint breakdown and architectural trade-offs live in **[`docs/OS_TIERS.md`](docs/OS_TIERS.md)**.

| Profile | Architecture | Backend | Flash (`.text`+`.rodata`) | Static RAM (`.data`+`.bss`+stack) | `.frame.pool` | Live QEMU Gate |
|---|---|---|---:|---:|---:|---|
| **`keel-mcu32`** | ARM Cortex-M4 (`thumbv7em`) | LLVM `-Oz` | **4.54 KB** (`4,652 B`) | **2.50 KiB** (`2,560 B`) | **0 B** | **PASS 4/4** (`mps2-an386`, `0 B` RamFS, `@embed` XIP ROMFS) |
| **`keel-mcu32`** | RISC-V 32 (`rv32imac`) | LLVM `-Oz` | **4.78 KB** (`4,896 B`) | **2.50 KiB** (`2,560 B`) | **0 B** | **PASS 4/4** (`virt`, `0 B` RamFS, `@embed` XIP ROMFS) |
| **`keel-bare`** | RV64 / AArch64 / x86_64 | **Kova (Zero-LLVM)** | **18.3–23.2 KB** | **24 KiB** (`24,576 B`) | **0 B** | **PASS 5/5** (`mmu=off`, `hal_imports=0`, `-71%` to `-75%` code) |
| **`keel-bare`** | RV64 / AArch64 | LLVM `-O2` | **15.1–15.2 KB** | **24 KiB** (`24,576 B`) | **0 B** | **PASS 5/5** (`mmu=off`, `0 R_RISCV_HI20`) |
| **`keel-micro`** | RV64 / AArch64 / x86_64 | **Kova (Zero-LLVM)** | 63.9–92.8 KB (+`ksh`) | 124 KiB (+24 KiB user) | 1 MiB | **PASS 13/13** + live `ksh` + `driver` SQ/CQ + **10/10 `audit`** |
| **`keel-micro`** | RV64 / AArch64 | LLVM `-O2` | 44.4–91.6 KB (+`ksh`) | 124 KiB (+24 KiB user) | 1 MiB | **PASS 13/13** + live `ksh` + `driver` SQ/CQ + **10/10 `audit`** |

> **Honest Pre-1.0 Gaps**: Keel is pre-1.0 (`v0.1.0`). Zero-LLVM Kova compilation of 32-bit `keel-mcu32` fails closed today (zero silent fallback) pending upstream freestanding 32-bit Kova `.rodata`/reloc emission and `kova as` RV32/Thumb-2 support (documented in [`docs/OS_TIERS.md`](docs/OS_TIERS.md)); multi-core hardware SMP boot beyond single-CPU QEMU verification, IOMMU/DMA virtio drivers, and full POSIX/WASI `keel-server` personalities remain on the roadmap.

---

## Formal Verification Architecture

Keel proves invariants across all 4 entrypoints (`kernel/boot`, `profiles/mcu32`, `profiles/bare`, `user/ksh`) and embeds live telemetry into `/proc/proofs` (checked fail-closed against drift, `D-53` non-conflating):

```mermaid
flowchart LR
    CORE["core/ (Tier-0 Zero-Heap: CSpace, CDT, SMP, MCS, SharedRing, ROMFS)"] --> ARCH["arch/ (70% Pure-Taut PTE/CSR/MPU/PMP + 30% .S Stubs)"]
    ARCH --> MCU["profiles/mcu32/ (keel-mcu32: 2.5 KiB SRAM)"]
    ARCH --> BARE["profiles/bare/ (keel-bare: Flat 64-bit)"]
    ARCH --> MICRO["kernel/ + user/ksh.taut (keel-micro: Sv39 / EL0 / Ring3)"]

    T1["Tier 1: Taut L0/L1-Z3 (1,185/1,185 = 100.00% Safe)"] -.-> CORE
    T2["Tier 2: ModelCheck (54/54 Exhaustive BFS Models)"] -.-> MICRO
    T3["Tier 3: Lean 4.36.0 (2,139 Theorems, 0 sorry)"] -.-> CORE
    PINS["Strict-Wired Pins (312/312 SHA-256 + /proc/proofs Sync)"] -.-> T3
    QEMU["Live QEMU Verification (12/12 Images + 10/10 Audit)"] -.-> MICRO
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_proof_coverage` | **`1,185 / 1,185` (`100.00%`)** safe functions · **`15 / 15 LOCKED_100`** · **`0 ALLOWLIST`** | `@mem.no_heap` across all 11 freestanding targets (`rv32`, `thumbv7em`, `rv64`, `a64`, `x86_64`), `0 Unknown`, `0 W0466` |
| **Tier 2 · Protocol Model Checking** | `taut modelcheck verify/model_check*.taut` | **`54 / 54` PASS** (`27` safety proofs + `27` fault-injected negative controls) | CSpace, Frame, IPC, MMU W^X, RamFS CWE-22, MCS, `SharedRing` rollover/Rel-Acq CAS, XIP ROMFS, MMIO/IRQ leases, SMP ticket lock, TLB shootdown, CDT, & x86_64 PT |
| **Tier 3 · Direct-Production Lean 4** | `tools/verify_lean4` (`Lean v4.36.0` + `lake build`) | **`2,139 / 2,139` audited theorems · `0 sorry`** (`4/4` entries, `11/11` targets, `0` stripped) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; `KeelMetatheory`, `KeelX86_64Parity`, `KeelIsolationSafety`, `KeelTier3VelocitySoundness`, `KeelMultiEntryDischarges` |
| **Source Pins & Hygiene Gate** | `tools/check_pins` + `tools/lint_hygiene` | **`312 / 312`** strict-wired SHA-256 pins (`0` drifted, `0` unwired) + `0 .py/.sh/.c` gate | Tamper `--self-test`, `/proc/proofs` telemetry sync, `@embed` ROMFS byte-for-byte Lean 4 sync, `>= 65%` Pure-Taut `arch/` |
| **Dynamic Tests & Live QEMU** | `taut test` + `tools/boot_qemu` | **`33+`** hosted tests (`live=0`, `allocs=0`) + **`12 / 12`** live QEMU boots | Exact ordered MCU32 transcript check + interactive `ksh` + `10/10` exploit-rejection `audit` |

---

## Documentation & Ecosystem

### Project Docs
- **[Static Tiered OS Architecture (`docs/OS_TIERS.md`)](docs/OS_TIERS.md)** — `keel-mcu32` / `keel-bare` / `keel-micro` / `keel-server` design, measured ELF footprints, and Kova 32-bit readiness audit.
- **[Why a Formally Verified OS? (`docs/WHY_FORMAL_OS.md`)](docs/WHY_FORMAL_OS.md)** — CVE-elimination matrix and empirical defect ledger caught by formal layers.

### Taut Ecosystem
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM native codegen backend & `kova as` assembler.
- **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** — Shared zero-dep Pure-Taut verification, pin, and style tooling libraries.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and benchmark tracking.

---

## Contributing & License

Contributions are welcome — run `tools/lint_hygiene`, `taut fmt --check .`, `tools/check_proof_coverage`, `tools/check_pins --min-pins 312 --self-test`, `tools/verify_lean4`, and `tools/boot_qemu` before opening a PR.
All changes must preserve `0 .py/.sh/.c`, `15/15 LOCKED_100` (`0 ALLOWLIST`), and `0 sorry` Lean 4 proof invariants.
Licensed under the **Apache License 2.0** — see [LICENSE](LICENSE).
