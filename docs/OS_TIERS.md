# Keel Static Tiered OS Architecture (`docs/OS_TIERS.md`)

Keel scales from **low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`keel-mcu32`)** and **64-bit bare-metal controllers (`keel-bare`)** up to **hardware-isolated capability microkernels (`keel-micro`)** and future kernel-bypass multi-personality servers from a **single formally verified, zero-heap (`@mem.no_heap`) Tier-0 foundation (`core/`)**, selected cleanly at **compile time** via static OS profiles (`--profile mcu32|bare|micro|all`) — with **zero runtime feature flags, zero dynamic kernel allocation, zero Python/Shell/C tooling, and zero kernel-logic duplication**.

---

## 1. Layered Package & Profile Architecture

```text
┌───────────────────────────────────────────────────────────────────────────┐
│ Tier 3 (Future): `keel-server` (Userspace Personalities & io_uring Core)  │
│   POSIX/WASI/container/AI-runtime personalities over `SharedRing` SQ/CQ,  │
│   zero-copy DMA/virtio drivers & optional EL2/H-mode hypervisor boundary  │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 2 (Live): `keel-micro` (`kernel/` + `user/ksh.taut` + `hal.S`)       │
│   Hardware MMU (`Sv39` / `EL1 Stage-1` 4 KiB W^X + PXN/UXN), 256-frame    │
│   bitmap allocator, 4-reg sync IPC + deterministic prio/RR scheduler,     │
│   20 capability-gated syscalls (`ecall` / `svc #0`), MCS `SchedContext`   │
│   budgeting, zero-copy `SharedRing` SQ/CQ, optional RamFS + `ksh` shell   │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 1 (Live): `keel-bare` (`profiles/bare/boot.taut` + `hal_bare.S`)     │
│   No-MMU, single-core, zero-thread 64-bit flat-physical image:            │
│   ZERO page tables, ZERO virtual-address translation, ZERO IPC/trap/user  │
│   sections, `hal_imports = 0`, 24 KiB static `.bss` (`0` heap allocs)     │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 0.5 (Live, M4): `keel-mcu32` (`profiles/mcu32/` + `arch/{rv32,m4}`)  │
│   Ultra-tiny 32-bit low-end MCU profile (RV32IMAC & ARM Cortex-M4):       │
│   ZERO RamFS (`0 B` RamFS RAM/Flash/symbols!), static `.rodata` XIP       │
│   `core/romfs.taut`, compact 512 B 32-bit state + 2 KiB stack = 2,560 B   │
│   SRAM (<= 4 KiB budget), 4.57–5.35 KB Flash (<= 6 KB budget), 0 undef!   │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 0 (Shared Foundation): `keel-core` (`core/` — `@mem.no_heap`)        │
│   • `core/types.taut`     Bounded `@distinct ... where` + `T.try_from`    │
│                           (Ppn/CapId/CapSlot/FrameIdx/TaskId/EndpointId/  │
│                            Asid/SchedCtxId/RingIdx/RingSlot/IrqNum)       │
│   • `core/cap.taut`       CSpace monotonic attenuation & revoke           │
│   • `core/romfs.taut`     Zero-SRAM `.rodata` XIP asset table (`@embed`   │
│                           1-line swap seam) + Lean 4 injectivity proofs   │
│   • `core/sched_ctx.taut` MCS `SchedContext` budget/period/attenuation    │
│   • `core/ring.taut`      Zero-copy `SharedRing` SPSC/MPSC 32b rollover   │
│   • `core/uart.taut`      Wave-3 `trait Console`/`ConsoleRx` (16550/PL011)│
│   • `core/ramfs.taut`     [Optional] `.rodata` RamFS + CWE-22 path safety │
└───────────────────────────────────────────────────────────────────────────┘
```

### Key Design Properties of `keel-core` & `keel-mcu32`
1. **Strict Zero-Heap Discipline (`@mem.no_heap`)**: Every Tier-0 module operates exclusively over caller-provided static `.bss` state (`512 B` compact 32-bit arena on `keel-mcu32`, `8 KiB` 64-bit `KMEM_MIN_BYTES` on `keel-bare`/`keel-micro`) and `.rodata` `c"..."`/`b"..."` literals.
2. **Optional `RamFS` + Zero-SRAM Flash XIP `ROMFS` (`core/romfs.taut`)**: `core/ramfs.taut` is 100% decoupled and optional — `profiles/mcu32/boot.taut` omits it completely (enforced by fail-closed ELF32 `SHT_SYMTAB` + `PT_LOAD` + full RamFS string-table auditing, atomic temp-file publish, and linker `ASSERT`s guaranteeing `0` `ramfs_*` symbols, `0` RamFS `.rodata` bytes, `Flash <= 6,144 B`, and `SRAM <= 4,096 B`!). Instead, `core/romfs.taut` serves 4 packed static assets straight from Flash `.rodata` XIP (`b"..."`, `72 B` total, `0 B` SRAM!) via a single 1-line `@embed(...)` swap seam, backed by Lean 4 bounds, pairwise-disjointness, name-injectivity, 32-bit modular checksum soundness, and exact 4-asset golden digest proofs.
3. **Bounded `@distinct ... where` Types & Auto `T.try_from` (`D-54` / `D-64`)**: All 12 domain-bounded kernel/MCU identifier types in `core/types.taut` & `core/romfs.taut` (`Ppn`, `CapId`, `CapSlot`, `FrameIdx`, `TaskId`, `EndpointId`, `Asid`, `SchedCtxId`, `RingIdx`, `RingSlot`, `IrqNum`, `RomAssetId`) enforce tight domain bounds at compile time (`0 B` runtime overhead), eliminating 9 redundant runtime checks in `core/sched_ctx.taut` and `core/ring.taut` while synthesizing safe `T.try_from(...)` boundary constructors automatically.
4. **MCS-Style `SchedContext` Capability (`core/sched_ctx.taut`)**: Shared directly by `keel-mcu32`, `keel-bare`, and `keel-micro` with overflow-free `0 < budget <= period <= 2^30 - 1`, fail-closed `BudgetExhausted` preemption, period-gated refill, and transitive utilization monotonicity (`child_budget * parent_period <= parent_budget * child_period`).
5. **Zero-Copy `SharedRing` SPSC/MPSC Channel (`core/ring.taut`)**: Shared wrap-safe 32-bit modular rollover (`0xFFFFFFFF -> 0`) and slot non-aliasing logic across 32-bit MCU (`keel-mcu32`) and 64-bit ABA-free `(gen32 << 32) | pos32` MPSC (`keel-bare`/`keel-micro`).

---

## 2. Hardware Privilege-Level & Memory-Protection Mapping

| Static Profile | Target Class | RISC-V Privilege & Protection | ARM Privilege & Protection | Isolation / TCB Surface |
|---|---|---|---|---|
| **`keel-mcu32`** *(Tier 0.5, Live — M4)* | Low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`RV32IMAC`, `Cortex-M4`) | **RV32IMAC M-mode** flat Flash/SRAM (`hal_mcu32.S`, 80 LOC; `.data`/`.sdata` relocation + 16-byte ABI stack align + linker `ASSERT`s); MMU OFF; `512 B` arena + `2 KiB` stack (`2,560 B` SRAM) | **Cortex-M4 Thumb-2** Harvard Flash XIP @ `0x0000_0000` + SRAM @ `0x2000_0000` (`hal_mcu32.S`, 107 LOC; 256B-aligned 48-entry NVIC vector table + linker `ASSERT`s); optional Cortex-M MPU | Zero RamFS (`0 B`), zero MMU, zero page tables, zero threads, `hal_imports = 0`, Flash XIP ROMFS, dynamic `sram=<actual>B` budget check |
| **`keel-bare`** *(Tier 1, Live)* | 64-bit bare-metal controllers, safety-critical sensors, bootloaders | **RV64 M-mode** flat physical (`hal_bare.S`, 68 LOC); MMU OFF (`satp=0`); optional **PMP** regions | **AArch64 EL1** flat physical (`hal_bare.S`, 76 LOC); MMU OFF (`SCTLR_EL1.M=0`) | Zero MMU, zero page tables, zero scheduler/IPC, zero userspace (`hal_imports = 0`, `24 KiB` `.bss`) |
| **`keel-micro`** *(Tier 2, Live)* | Hardened real-time / edge / robotics / AR-VR microkernel | **M -> S -> U-mode** (`hal.S`, 325 LOC); PMP0 + `medeleg` + 3-level 4 KiB **Sv39** W^X + stack guards + `ecall`/`sret` | **EL1 -> EL0** (`hal.S`, 384 LOC); 3-level 4 KiB **Stage-1 TTBR0** (`T0SZ=25`) + `WXN` + PXN/UXN + stack guards + `svc #0`/`eret` | Capability-gated syscalls, per-task CSpace ownership, MCS `SchedContext`, `SharedRing` SQ/CQ, `ksh` shell |
| **`keel-server`** *(Tier 3, Planned)* | Multi-personality OS, isolated drivers, container/AI sandboxes | **HS/VS/VU (H-extension)** optional hypervisor + userspace servers over `SharedRing` + IOMMU | **EL2 (Stage-2)** optional hypervisor + **EL1/EL0** servers over `SharedRing` + SMMU | Unprivileged userspace personalities (POSIX/WASI/FS/Net/GPU) with zero kernel bloat |

---

## 3. Measured Binary & Static-RAM Footprint (`keel-mcu32` vs `keel-bare` vs `keel-micro`)

All **10** freestanding ELF images below are freshly built via `./build/tools/build_kernel` (`--profile mcu32` + `--profile all --backend {kova,llvm}`), audited with **0 undefined symbols**, **0 RamFS bytes on `keel-mcu32`**, and booted live on QEMU:

| Target Architecture | Backend | Profile | `.text` | `.rodata` | Flash (`.text`+`.rodata`+pad) | `.user.text` / `.user.rodata` | Static RAM (`.data`+`.bss`+stack) | `.frame.pool` | Final ELF Undef | Budget / Reduction |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **ARM Cortex-M4 (`thumbv7em`)** | LLVM `-Oz` | **`keel-mcu32`** | **4,076 B** | **604 B** | **4,680 B (4.57 KB)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS) |
| **RISC-V 32 (`rv32imac`)** | LLVM `-Oz` | **`keel-mcu32`** | **4,802 B** | **672 B** | **5,476 B (5.35 KB, +2 B `.rodata` pad)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **30,758 B** | **928 B** | 31,686 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-68.4%** code vs `keel-micro` |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | 84,726 B | 2,638 B | 87,364 B | 12,628 B / 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit Kova baseline |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **24,964 B** | **928 B** | 25,892 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-67.0%** code vs `keel-micro` |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | 64,388 B | 2,638 B | 67,026 B | 11,264 B / 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit Kova baseline |
| **RISC-V 64** | LLVM `-O2` | **`keel-bare`** | **16,382 B** | **830 B** | 17,212 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-75.9%** code vs `keel-micro` |
| **RISC-V 64** | LLVM `-O2` | `keel-micro` | 55,158 B | 3,092 B | 58,250 B | 12,818 B / 2,872 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit LLVM baseline |
| **AArch64** | LLVM `-O2` | **`keel-bare`** | **14,452 B** | **816 B** | 15,268 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-67.6%** code vs `keel-micro` |
| **AArch64** | LLVM `-O2` | `keel-micro` | 30,124 B | 2,490 B | 32,614 B | 14,476 B / 2,925 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit LLVM baseline |

**Static RAM scaling**: `keel-mcu32` uses **2.50 KiB (`2,560 B`)** total static SRAM (`512 B` 32-bit state arena + `2,048 B` stack, **0 B** RamFS) — **-89.6% vs `keel-bare` (24 KiB)** and **-99.8% vs `keel-micro` (1,172 KiB)**, fitting comfortably inside an **8 KiB SRAM / 32 KB Flash** low-end MCU with >5.5 KiB SRAM and >26 KB Flash free for application firmware!

---

## 4. Formal Verification Metrics (Strict `D-53` Per-Layer Reporting)

| Verification Tier | Engine / Scope | Measured Results | Audit Gate |
|---|---|---|---|
| **Tier 1 (`keel-mcu32` L0 + L1)** | `taut check profiles/mcu32/boot.taut --strict-overflow` (`rv32` & `thumbv7em`) | **1,293–1,297** L0-fast + **174** L1-Z3 (`0 Unknown`) | Zero-RamFS static XIP ROMFS + compact 32b MCS/Ring/Cap |
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check profiles/bare/boot.taut --strict-overflow` (`rv64` & `a64`) | **1,061** L0-fast + **121** L1-Z3 (`0 Unknown`) | Tier-0 `core/` + Tier-1 flat no-MMU profile |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **2,782** L0-fast + **204** L1-Z3 (`0 Unknown`) | Includes all `core/` + `kernel/` + bounded `@distinct where` |
| **Tier 1 (`ksh` Shell L0 + L1)** | `taut check user/ksh.taut --strict-overflow` (`rv64` & `a64`) | **336** L0-fast + **25** L1-Z3 (`0 Unknown`) | Independent `@mem.no_heap` U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --min-pins 77 --self-test` (`verify/pins.txt`) | **77/77** wired pins (`0` drifted, `0` unwired) + **28/28** exact model bijection & execution | Canonical lexer-token SHA-256 + 1-token tamper reject |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3,_m4}.taut` | **28/28** exhaustive BFS (**14** safety + **14** fault-injected) | Includes Model 12 full 72-byte (15 name + 57 payload) ROMFS bounds/lookup/checksum (3,776 states safe + 34 states OOB fault, 0 `oob_bug` flag) & Model 13 shared Harvard memory-bus Flash XIP zero-SRAM-write isolation (65 states safe + 4 states SRAM-copy fault) |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`Lean v4.36.0`) | **107/107** manifest obls/target (**61** auto + **46** exact-type discharges, **0 stripped**); **343/343** unique audited theorems (**61** RV64 + **61** A64 + **221** `KeelMetatheory`) | `lake build` + `lake setup-file`, `0 sorryAx`, `0` custom axioms, 32-bit modular checksum + exact 4-asset golden digest proofs, 64-hex SHA-256 manifest tamper self-test |
| **Dynamic Tests & Live QEMU** | `taut test` (`kova` & `aot`) + `./build/tools/boot_qemu` | **23/23** hosted tests (`live=0`, kernel/ROMFS/MCU32 `allocs=0`) + **10/10** live QEMU images PASS | `keel-mcu32` (RV32 + Cortex-M4, 4/4 tests across 6 exact ordered lines) + `keel-bare` (5/5) + `keel-micro` (10/10 + 15 `ksh` cmds + 8/8 `audit`) |

---

## 5. Quick Commands

```bash
# Build & boot Tier-0.5 keel-mcu32 (32-bit RV32IMAC & ARM Cortex-M4, <= 6 KB Flash, 2,560 B SRAM, 0 B RamFS):
./build/tools/build_kernel --profile mcu32 --arch all
./build/tools/boot_qemu    --profile mcu32 --arch all

# Build & boot Tier-1 keel-bare (64-bit no-MMU, flat HAL, RV64 + AArch64, Zero-LLVM Kova):
./build/tools/build_kernel --profile bare --arch all --backend kova
./build/tools/boot_qemu    --profile bare --arch all --backend kova

# Build & boot BOTH 64-bit profiles (keel-bare + keel-micro) on RV64 + AArch64:
./build/tools/build_kernel --profile all --arch all --backend kova
./build/tools/boot_qemu    --profile all --arch all --backend kova
```
