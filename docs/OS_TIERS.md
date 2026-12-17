# Keel Static Tiered OS Architecture (`docs/OS_TIERS.md`)

Keel scales from **low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`keel-mcu32`)** and **64-bit bare-metal controllers (`keel-bare`)** up to **hardware-isolated capability microkernels (`keel-micro`)** and future kernel-bypass multi-personality servers from a **single formally verified, zero-heap (`@mem.no_heap`) Tier-0 foundation (`core/`)** and a **70/30 formally verified architecture layer (`arch/`)**, selected cleanly at **compile time** via static OS profiles (`--profile mcu32|bare|micro|all`) — with **zero runtime feature flags, zero dynamic kernel allocation, zero Python/Shell/C tooling, and zero kernel-logic duplication**.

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
│   ZERO RamFS (`0 B` RamFS RAM/Flash/symbols!), real `@embed(...)` static  │
│   `.rodata` XIP `core/romfs.taut`, compact 512 B 32-bit state + 2 KiB     │
│   stack = 2,560 B SRAM (<= 4 KiB budget), 3.88–4.25 KB Flash (<= 6 KB)!   │
├───────────────────────────────────────────────────────────────────────────┤
│ 70/30 Formal `arch/` (`arch/*.taut` 70% + `arch/*/*.S` 30%):              │
│   • `arch/layout.taut`    `comptime size_of`/`offset_of` ABI proof checks │
│   • `arch/riscv64.taut`   Sv39 PTEs, satp/sstatus/mstatus/scause/PMP      │
│   • `arch/aarch64.taut`   Stage-1 PTEs, MAIR/TCR/SCTLR/SPSR/ESR           │
│   • `arch/mcu32.taut`     Cortex-M4 MPU RBAR/RASR + RV32 PMP & mcause     │
│   • `arch/hal.taut`       Verified HAL dispatch & trap decoding           │
│   • `arch/*/*.S`          Minimal hardware-mandatory asm stubs (`kova as`)│
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 0 (Shared Foundation): `keel-core` (`core/` — `@mem.no_heap`)        │
│   • `core/types.taut`     Target-width `USize`/`ISize` nominal `type ...  │
│                           where` + `T.try_from` (PhysAddr/VirtAddr/       │
│                           MmioAddr/Mcu32Addr/ByteLen/AddrOffset/Ppn/      │
│                           CapId/CapSlot/FrameIdx/TaskId/EndpointId/Asid/  │
│                           SchedCtxId/RingIdx/RingSlot/IrqNum)             │
│   • `core/cap.taut`       CSpace monotonic attenuation & revoke           │
│   • `core/romfs.taut`     Real `@embed("assets/mcu32_romfs.bin")` 72 B    │
│                           XIP `.rodata` asset table (0 B SRAM) + Lean 4   │
│   • `core/sched_ctx.taut` MCS `SchedContext` budget/period/attenuation    │
│   • `core/ring.taut`      Zero-copy `SharedRing` SPSC/MPSC 32b rollover   │
│   • `core/uart.taut`      D-76 `impl Console`/`ConsoleRx for MmioUart {}` │
│   • `core/ramfs.taut`     [Optional] `.rodata` RamFS + CWE-22 path safety │
└───────────────────────────────────────────────────────────────────────────┘
```

### Key Design Properties of `keel-core`, `arch/`, & `keel-mcu32`
1. **Strict Zero-Heap Discipline (`@mem.no_heap`)**: Every Tier-0 and `arch/` module operates exclusively over caller-provided static `.bss` state (`512 B` compact 32-bit arena on `keel-mcu32`, `8 KiB` 64-bit `KMEM_MIN_BYTES` on `keel-bare`/`keel-micro`) and `.rodata` `c"..."`/`b"..."`/`@embed(...)` literals.
2. **True Target-Width `USize`/`ISize` Address Model (Upgrade #1)**: Pointer-width addresses, MMIO bases, arena pointers, frame-pool pointers, and byte lengths (`PhysAddr`, `VirtAddr`, `MmioAddr`, `Mcu32Addr`, `ByteLen`, `AddrOffset`, `Ppn`, `Mcu32Ppn`, `BootInfoPtr`, `TrapFramePtr`, `MmioUart`) are modeled with native target-width `USize`/`ISize` (`32-bit` on RV32IMAC & ARM Cortex-M4, `64-bit` on RV64 & AArch64) with zero runtime overhead (`0 B` erasure in Pass 4.4) and explicit `where` range/alignment contracts (`T.try_from(...)`). Explicit `UInt64` is reserved strictly for genuinely 64-bit hardware registers, PTEs, CSRs, timers, IPC payload words, and ABA-free 64-bit `(gen32 << 32) | pos32` ring cursors.
3. **Optional `RamFS` + Real `@embed(...)` Zero-SRAM Flash XIP `ROMFS` (Upgrade #2)**: `core/ramfs.taut` is 100% decoupled and optional — `profiles/mcu32/boot.taut` omits it completely (enforced by fail-closed ELF32 `SHT_SYMTAB` + `PT_LOAD` + full RamFS string-table auditing, atomic temp-file publish, and linker `ASSERT`s guaranteeing `0` `ramfs_*` symbols, `0` RamFS `.rodata` bytes, `Flash <= 6,144 B`, and `SRAM <= 4,096 B`!). Instead, `core/romfs.taut` embeds `core/assets/mcu32_romfs.bin` (`72 B`, 4 packed static assets) straight into Flash `.rodata` via real `@embed("assets/mcu32_romfs.bin")` (`0 B` SRAM!), backed by Lean 4 bounds, pairwise-disjointness, name-injectivity, 32-bit modular checksum soundness, exact 4-asset golden digest proofs, and byte-for-byte binary-to-Lean synchronization enforced by `tools/lint_hygiene`.
4. **70/30 Formal `arch/` Architecture (Upgrade #3)**: Architecture-level trap decoding (`rv64_scause_decode`, `a64_esr_decode`, `rv32_mcause_decode`), CSR/sysreg bitfield encoding & sanitization (`Rv64Satp`, `Rv64Sstatus`, `A64MairEl1`, `A64TcrEl1`, `A64SctlrEl1`, `A64SpsrEl1`, `Armv7mMpuRbar`, `Armv7mMpuRasr`, `Rv32PmpCfg`), Sv39/AArch64 page-table construction & W^X verification, and `comptime size_of`/`offset_of` trap-frame/boot-info ABI layout checks live in formally verified Pure-Taut `arch/*.taut` (**70%** of non-blank `arch/` LOC), verified by L0/L1-SMT + ModelCheck Model 14 + Lean 4! Raw assembly (`arch/*/*.S`, **30%** of `arch/` LOC) is restricted strictly to hardware-mandatory entry, register save/restore, CSR/sysreg instructions, and `sret`/`eret`/`mret`.
5. **MCS-Style `SchedContext` Capability (`core/sched_ctx.taut`)**: Shared directly by `keel-mcu32`, `keel-bare`, and `keel-micro` with overflow-free `0 < budget <= period <= 2^30 - 1`, fail-closed `BudgetExhausted` preemption, period-gated refill, and transitive utilization monotonicity (`child_budget * parent_period <= parent_budget * child_period`).
6. **Zero-Copy `SharedRing` SPSC/MPSC Channel (`core/ring.taut`)**: Shared wrap-safe 32-bit modular rollover (`0xFFFFFFFF -> 0`) and slot non-aliasing logic across 32-bit MCU (`keel-mcu32`) and 64-bit ABA-free `(gen32 << 32) | pos32` MPSC (`keel-bare`/`keel-micro`).

---

## 2. Hardware Privilege-Level & Memory-Protection Mapping

| Static Profile | Target Class | RISC-V Privilege & Protection | ARM Privilege & Protection | Isolation / TCB Surface |
|---|---|---|---|---|
| **`keel-mcu32`** *(Tier 0.5, Live — M4)* | Low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`RV32IMAC`, `Cortex-M4`) | **RV32IMAC M-mode** flat Flash/SRAM (`hal_mcu32.S`, 80 LOC; `.data`/`.sdata` relocation + 16-byte ABI stack align + linker `ASSERT`s); MMU OFF; formal `arch/mcu32.taut` PMP W^X configs; `512 B` arena + `2 KiB` stack (`2,560 B` SRAM) | **Cortex-M4 Thumb-2** Harvard Flash XIP @ `0x0000_0000` + SRAM @ `0x2000_0000` (`hal_mcu32.S`, 107 LOC; 256B-aligned 48-entry NVIC vector table + linker `ASSERT`s); formal `arch/mcu32.taut` Cortex-M4 MPU RBAR/RASR W^X | Zero RamFS (`0 B`), zero MMU, zero page tables, zero threads, `hal_imports = 0`, `@embed(...)` Flash XIP ROMFS, dynamic `sram=<actual>B` budget check |
| **`keel-bare`** *(Tier 1, Live)* | 64-bit bare-metal controllers, safety-critical sensors, bootloaders | **RV64 M-mode** flat physical (`hal_bare.S`, 68 LOC); MMU OFF (`satp=0`); formal `arch/riscv64.taut` PMP W^X regions | **AArch64 EL1** flat physical (`hal_bare.S`, 77 LOC); MMU OFF (`SCTLR_EL1.M=0`) | Zero MMU, zero page tables, zero scheduler/IPC, zero userspace (`hal_imports = 0`, `24 KiB` `.bss`) |
| **`keel-micro`** *(Tier 2, Live)* | Hardened real-time / edge / robotics / AR-VR microkernel | **M -> S -> U-mode** (`hal.S`, 316 LOC); formal `arch/riscv64.taut` `satp`/`sstatus`/`mstatus` + 3-level 4 KiB **Sv39** W^X + stack guards + `ecall`/`sret` | **EL1 -> EL0** (`hal.S`, 366 LOC); formal `arch/aarch64.taut` `MAIR`/`TCR`/`SCTLR`/`SPSR` + 3-level 4 KiB **Stage-1 TTBR0** (`T0SZ=25`) + `WXN` + PXN/UXN + stack guards + `svc #0`/`eret` | Capability-gated syscalls, per-task CSpace ownership, MCS `SchedContext`, `SharedRing` SQ/CQ, `ksh` shell |
| **`keel-server`** *(Tier 3, Planned)* | Multi-personality OS, isolated drivers, container/AI sandboxes | **HS/VS/VU (H-extension)** optional hypervisor + userspace servers over `SharedRing` + IOMMU | **EL2 (Stage-2)** optional hypervisor + **EL1/EL0** servers over `SharedRing` + SMMU | Unprivileged userspace personalities (POSIX/WASI/FS/Net/GPU) with zero kernel bloat |

---

## 3. Measured Binary & Static-RAM Footprint (`keel-mcu32` vs `keel-bare` vs `keel-micro`)

All **10** freestanding ELF images below are freshly built via `./build/tools/build_kernel` (`--profile mcu32` + `--profile all --backend {kova,llvm}`), audited with **0 undefined symbols**, **0 RamFS bytes on `keel-mcu32`**, and booted live on QEMU:

| Target Architecture | Backend | Profile | `.text` | `.rodata` | Flash (`.text`+`.rodata`+pad) | `.user.text` / `.user.rodata` | Static RAM (`.data`+`.bss`+stack) | `.frame.pool` | Final ELF Undef | Budget / Reduction |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **ARM Cortex-M4 (`thumbv7em`)** | LLVM `-Oz` | **`keel-mcu32`** | **3,550 B** | **424 B** | **3,976 B (3.88 KB, +2 B `.rodata` pad)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS) |
| **RISC-V 32 (`rv32imac`)** | LLVM `-Oz` | **`keel-mcu32`** | **3,924 B** | **424 B** | **4,348 B (4.25 KB)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **29,782 B** | **928 B** | 30,710 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-64.9%** code vs `keel-micro` |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | 84,854 B | 2,806 B | 87,660 B | 12,596 B / 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit Kova baseline |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **25,284 B** | **928 B** | 26,212 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-61.4%** code vs `keel-micro` |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | 65,540 B | 2,806 B | 68,346 B | 11,232 B / 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit Kova baseline |
| **RISC-V 64** | LLVM `-O2` | **`keel-bare`** | **16,372 B** | **830 B** | 17,202 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-72.1%** code vs `keel-micro` |
| **RISC-V 64** | LLVM `-O2` | `keel-micro` | 58,774 B | 3,227 B | 62,001 B | 12,848 B / 2,872 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit LLVM baseline |
| **AArch64** | LLVM `-O2` | **`keel-bare`** | **14,440 B** | **816 B** | 15,256 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-52.3%** code vs `keel-micro` |
| **AArch64** | LLVM `-O2` | `keel-micro` | 30,272 B | 2,625 B | 32,897 B | 14,536 B / 2,925 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | 64-bit LLVM baseline |

**Static RAM scaling**: `keel-mcu32` uses **2.50 KiB (`2,560 B`)** total static SRAM (`512 B` 32-bit state arena + `2,048 B` stack, **0 B** RamFS) — **-89.6% vs `keel-bare` (24 KiB)** and **-99.8% vs `keel-micro` (1,172 KiB)**, fitting comfortably inside an **8 KiB SRAM / 32 KB Flash** low-end MCU with >5.5 KiB SRAM and >26 KB Flash free for application firmware!

---

## 4. Formal Verification Metrics (Strict `D-53` Per-Layer Reporting)

| Verification Tier | Engine / Scope | Measured Results | Audit Gate |
|---|---|---|---|
| **Tier 1 (`keel-mcu32` L0 + L1)** | `taut check --warn-redundant-checks profiles/mcu32/boot.taut` (`rv32` & `thumbv7em`) | **1,940–1,955** L0-fast + **117** L1-Z3 (`0 Unknown`, `0` warnings) | Zero-RamFS `@embed(...)` static XIP ROMFS + compact 32b MCS/Ring/Cap |
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check --warn-redundant-checks profiles/bare/boot.taut` (`rv64` & `a64`) | **1,222** L0-fast + **48** L1-Z3 (`0 Unknown`, `0` warnings) | Tier-0 `core/` + Tier-1 flat no-MMU profile |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check --warn-redundant-checks kernel/boot.taut` (`rv64` & `a64`) | **2,964–2,966** L0-fast + **153** L1-Z3 (`0 Unknown`, `0` warnings) | Includes all `core/` + 70/30 `arch/` + `kernel/` + bounded nominal `type ... where` |
| **Tier 1 (`ksh` Shell L0 + L1)** | `taut check --warn-redundant-checks user/ksh.taut` (`rv64` & `a64`) | **350** L0-fast + **13** L1-Z3 (`0 Unknown`, `0` warnings) | Independent `@mem.no_heap` U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --min-pins 108 --self-test` (`verify/pins.txt`) | **108/108** strict-wired pins (`0` drifted, `0` unwired) + **34/34** exact model bijection & execution | Canonical lexer-token SHA-256 + `--strict-wired` + 1-token tamper reject |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3,_m4}.taut` | **34/34** exhaustive BFS (**17** safety + **17** fault-injected) | Includes Model 12 full 72-byte `@embed` ROMFS bounds/lookup/checksum, Model 13 shared Harvard memory-bus Flash XIP zero-SRAM-write isolation, Model 14 formal `arch/` CSR/sysreg/MPU/PMP privilege & W^X safety, and Models 16–17 `SharedRing` `@linear` reservation retry & R4 atomic CAS linearizability |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`Lean v4.36.0`) | **224/224** manifest obls/target (**97** auto + **127** exact-type discharges, **0 stripped**); **635/635** unique audited theorems (**97** RV64 + **97** A64 + **441** `KeelMetatheory`) | `lake build` + `lake setup-file`, `0 sorryAx`, `0` custom axioms, 70/30 `arch/` CSR/MPU/PMP/trap theorems + `FrameAllocator` & `SharedRing` R1–R4 concrete-memory refinement + R3 sealed `@linear` anti-forgery proofs + 64-hex SHA-256 manifest tamper self-test |
| **Dynamic Tests & Live QEMU** | `taut test` (`kova` & `aot`) + `./build/tools/boot_qemu` | **27/27** hosted tests (`live=0`, Kova 27/27 `allocs=0`) + **10/10** live QEMU images PASS | `keel-mcu32` (RV32 + Cortex-M4, 4/4 tests across 6 exact ordered lines) + `keel-bare` (5/5) + `keel-micro` (11/11 + 15 `ksh` cmds + 8/8 `audit`) |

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
