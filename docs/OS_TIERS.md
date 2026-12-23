# Keel Static Tiered OS Architecture (`docs/OS_TIERS.md`)

Keel scales from **low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`keel-mcu32`)** and **64-bit bare-metal controllers (`keel-bare`)** up to **hardware-isolated capability microkernels (`keel-micro`)** and **capability-isolated unprivileged userspace drivers (`keel-server`, M5 foundation slice)** from a **single formally verified, zero-heap (`@mem.no_heap`) Tier-0 foundation (`core/`)** and a **70/30 formally verified architecture layer (`arch/`)**, selected cleanly at **compile time** via static OS profiles (`--profile mcu32|bare|micro|all`) — with **zero runtime feature flags, zero dynamic kernel allocation, zero Python/Shell/C tooling, and zero kernel-logic duplication**.

---

## 1. Layered Package & Profile Architecture

```text
┌───────────────────────────────────────────────────────────────────────────┐
│ Tier 3 (M5 Live Foundation): `keel-server` (Userspace Driver Isolation)   │
│   Disjoint physical MMIO leases (`MmioCapRegion`), monotonic IRQ          │
│   delegation + one-shot `@linear IrqAckObligation` storm-free ack/unmask, │
│   and zero-copy split `SharedRing` SQ/CQ userspace-driver protocol        │
│   (`core/driver_cap.taut` + `kernel/driver.taut` + `user/ksh.taut`),      │
│   booted live in hardware U-mode/EL0 on QEMU RV64 & AArch64 (`0` bloat!)  │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 2 (Live): `keel-micro` (`kernel/` + `user/ksh.taut` + `hal.S`)       │
│   Hardware MMU (`Sv39` / `EL1 Stage-1` 4 KiB W^X + PXN/UXN), 256-frame    │
│   bitmap allocator, 4-reg sync IPC + deterministic prio/RR scheduler,     │
│   28 capability-gated syscalls (`ecall` / `svc #0`), MCS `SchedContext`   │
│   budgeting, zero-copy `SharedRing` SQ/CQ, optional RamFS + `ksh` shell   │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 1 (Live): `keel-bare` (`profiles/bare/boot.taut` + `hal_bare.S`)     │
│   No-MMU, single-core, zero-thread 64-bit flat-physical image:            │
│   ZERO page tables, ZERO virtual-address translation, ZERO IPC/trap/user/ │
│   driver sections, `hal_imports = 0`, 24 KiB static `.bss` (`0` heap)     │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 0.5 (Live, M4): `keel-mcu32` (`profiles/mcu32/` + `arch/{rv32,m4}`)  │
│   Ultra-tiny 32-bit low-end MCU profile (RV32IMAC & ARM Cortex-M4):       │
│   ZERO RamFS (`0 B` RamFS RAM/Flash/symbols!), ZERO driver symbols, real  │
│   `@embed(...)` static `.rodata` XIP `core/romfs.taut`, compact 512 B     │
│   32-bit state + 2 KiB stack = 2,560 B SRAM (<= 4 KiB), 4.54–4.78 KB Flash│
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
│                           where` + `T.try_from` + `@layout.niche` IDs     │
│   • `core/cap.taut`       CSpace monotonic attenuation & revoke           │
│   • `core/cdt.taut`       M6 Hierarchical CDT derivation & complete       │
│                           transitive subtree revocation (`depth <= 7`)    │
│   • `core/smp.taut`       M6 FIFO 32b-wrap ticket spinlocks, cross-core   │
│                           TLB shootdown IPI & `@linear TlbShootdownToken` │
│   • `core/driver_cap.taut` M5 Disjoint MMIO leases, monotonic IRQ cap     │
│                           delegation & `@linear IrqAckObligation` (0 B!)  │
│   • `core/romfs.taut`     Real `@embed("assets/mcu32_romfs.bin")` 72 B    │
│                           XIP `.rodata` asset table (0 B SRAM) + Lean 4   │
│   • `core/sched_ctx.taut` MCS `SchedContext` budget/period/attenuation    │
│   • `core/ring.taut`      Zero-copy `SharedRing` SPSC/MPSC 32b rollover   │
│   • `core/uart.taut`      D-76 `impl Console`/`ConsoleRx for MmioUart {}` │
│   • `core/ramfs.taut`     [Optional] `.rodata` RamFS + CWE-22 path safety │
└───────────────────────────────────────────────────────────────────────────┘
```

### Key Design Properties of `keel-core`, `arch/`, `keel-mcu32`, M5 Driver Isolation & M6 SMP/CDT
1. **Strict Zero-Heap Discipline (`@mem.no_heap`)**: Every Tier-0, `arch/`, `kernel/`, `profiles/`, and `user/` module operates exclusively over static `.bss` state (`512 B` compact 32-bit arena on `keel-mcu32`, `8 KiB` 64-bit `KMEM_MIN_BYTES` on `keel-bare`/`keel-micro`) and `.rodata` `c"..."`/`b"..."`/`@embed(...)` literals. Both M5 driver MMIO/IRQ lease tables (`kmem[704..816)`) and M6 SMP lock / TLB shootdown / CDT tables (`kmem[816..968)`) fit strictly inside the reserved `8 KiB` `.bss` arena with **0 extra `.bss` bytes**!
2. **True Target-Width `USize`/`ISize` Address Model (Upgrade #1)**: Pointer-width addresses, MMIO bases, arena pointers, frame-pool pointers, and byte lengths use native target-width `USize`/`ISize` (`32-bit` on RV32IMAC & ARM Cortex-M4, `64-bit` on RV64 & AArch64) with zero runtime overhead (`0 B` erasure in Pass 4.4) and explicit `where` range/alignment contracts (`T.try_from(...)`).
3. **Optional `RamFS` + Real `@embed(...)` Zero-SRAM Flash XIP `ROMFS` (Upgrade #2)**: `core/ramfs.taut` is 100% decoupled and optional — `profiles/mcu32/boot.taut` omits `core/ramfs.taut`, `core/driver_cap.taut`, `core/smp.taut`, and `core/cdt.taut` completely (verified fail-closed: **0** `ramfs_*` symbols, **0** `driver_*`/`mmio`/`irq` symbols, **0** `smp`/`tlb`/`ticket_lock`/`cdt` symbols, **0 B** RamFS `.rodata`, `Flash <= 6,144 B`, `SRAM <= 4,096 B`!).
4. **70/30 Formal `arch/` Architecture (Upgrade #3)**: Architecture-level trap decoding, CSR/sysreg bitfield encoding & sanitization, Sv39/AArch64 page-table construction & W^X verification, and `comptime size_of`/`offset_of` ABI layout checks live in formally verified Pure-Taut `arch/*.taut` (**71%** of non-blank `arch/` LOC).
5. **M5 Tier-3 Capability-Gated Userspace Driver Isolation (`core/driver_cap.taut` + `kernel/driver.taut`)**:
   - **Disjoint Physical MMIO Ownership**: `DriverCapTable.mmio_bind` validates 4 KiB alignment, strict kernel/physical RAM exclusion (`driver_mmio_range_valid`), and pairwise disjointness against all active leases (`driver_mmio_ranges_disjoint`, rejecting overlaps with `KernelErr.MmioOverlap`), backed by L0/L1, ModelCheck Model 20, and Lean 4 `keel_driver_mmio_disjoint_no_shared_byte` + `keel_driver_mmio_disjoint_from_kernel_ram`.
   - **Monotonic IRQ Delegation & One-Shot Linear Ack**: `DriverCapTable.irq_delegate` enforces live parent ownership, `DriverCapRights.Delegate`, and monotonic rights attenuation (`driver_rights_attenuate`); hardware interrupt delivery masks the IRQ line (`Armed -> PendingAck`) and mints a zero-byte `@linear IrqAckObligation` (`E0821` single-consumption, `E0235` non-forgeable) that MUST be explicitly acknowledged before unmasking (`PendingAck -> Armed`), preventing IRQ storms (`StormBlocked`) and unauthorized IRQ hijacking (proved in ModelCheck Model 21 `deadlock_free = true` and Lean 4 `keel_driver_irq_step_storm_and_ack_sound` + `keel_driver_irq_revoked_absorbing`).
   - **Zero-Copy Split `SharedRing` Userspace Driver Protocol**: Unprivileged client submits requests via `RingDriverEnqueue` (25) onto `SharedRing` SQ with zero kernel loopback; unprivileged userspace driver dequeues via `RingDriverDequeue` (26), performs capability-gated register I/O via `DriverMmioOp` (21), acknowledges & unmasks the completion IRQ via `DriverIrqAck` (23), and posts the completion onto `SharedRing` CQ via `RingDriverPostCq` (27) for the client to reap via `RingComplete` (19). Revocation (`DriverRevoke`, 24) immediately invalidates MMIO & transitively revokes child IRQ leases (`KernelErr.LeaseRevoked`).
6. **M6 Formal SMP Synchronization, Cross-Core TLB Shootdown IPI & Transitive CDT Revocation (`core/smp.taut` + `core/cdt.taut`)**:
   - **Wrap-Safe FIFO Ticket Spinlocks**: 32-bit modular `TicketNum` (`0..2^32-1`) ticket locks (`SmpArena.lock_acquire_ticket`/`lock_is_turn`/`lock_release`) over `kmem[816..824)` with atomic `cas_acq_rel`/`store_rel` semantics, proved mutually exclusive (`keel_ticket_can_enter_mutex`), FIFO turn-preserving across exact `0xFFFFFFFF -> 0` wraparound (`keel_ticket_waiters_wrap_sound`, `keel_ticket_release_fifo_advance`), and `k`-step starvation-free (`keel_ticket_fifo_starvation_free_k_steps`, ModelCheck Model 22 `deadlock_free = true`).
   - **Zero Use-After-Unmap Cross-Core TLB Shootdown IPI**: `SmpArena.tlb_begin_shootdown` -> `tlb_ack_core` -> `tlb_reclaim_frame` enforces strict monotonic `TlbGen` generation tracking and mints a zero-byte `@linear pub ghost record TlbShootdownToken` (`E0821` single-consumption, `E0235` package-private `pending_mask`) that physically prevents reclaiming a unmapped frame until `ack_mask == target_mask` (`pending_mask == 0`) AND every core's TLB shadow has flushed the frame (`keel_tlb_frame_reclaim_zero_stale`, `keel_tlb_ack_preserves_subset`, ModelCheck Model 23 `deadlock_free = true`).
   - **Cycle-Free Hierarchical CDT & Complete Transitive Revocation**: `CdtTable` (`kmem[840..968)`, 32 nodes x 4 words, bit-exact packed metadata proved in `keel_cdt_pack_unpack_exact`) enforces strict depth monotonicity (`child_depth == parent_depth + 1 <= 7`, proving structural acyclicity `keel_cdt_depth_acyclic`), monotonic rights attenuation along arbitrary derivation chains (`keel_cdt_transitive_rights_chain`), and non-recursive bounded-pass complete subtree revocation (`keel_cdt_subtree_revocation_complete` + non-interference `keel_cdt_subtree_revocation_preserves_nondescendants`, ModelCheck Model 24). Zero bytes / zero symbols leaked to `keel-mcu32` or `keel-bare`!

---

## 2. Hardware Privilege-Level & Memory-Protection Mapping

| Static Profile | Target Class | RISC-V Privilege & Protection | ARM Privilege & Protection | Isolation / TCB Surface |
|---|---|---|---|---|
| **`keel-mcu32`** *(Tier 0.5, Live — M4)* | Low-end 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`RV32IMAC`, `Cortex-M4`) | **RV32IMAC M-mode** flat Flash/SRAM (`hal_mcu32.S`, 80 LOC; `.data`/`.sdata` relocation + 16-byte ABI stack align + linker `ASSERT`s); MMU OFF; formal `arch/mcu32.taut` PMP W^X configs; `512 B` arena + `2 KiB` stack (`2,560 B` SRAM) | **Cortex-M4 Thumb-2** Harvard Flash XIP @ `0x0000_0000` + SRAM @ `0x2000_0000` (`hal_mcu32.S`, 107 LOC; 256B-aligned 48-entry NVIC vector table + linker `ASSERT`s); formal `arch/mcu32.taut` Cortex-M4 MPU RBAR/RASR W^X | Zero RamFS (`0 B`), zero driver symbols, zero MMU, zero page tables, zero threads, `hal_imports = 0`, `@embed(...)` Flash XIP ROMFS |
| **`keel-bare`** *(Tier 1, Live)* | 64-bit bare-metal controllers, safety-critical sensors, bootloaders | **RV64 M-mode** flat physical (`hal_bare.S`, 68 LOC); MMU OFF (`satp=0`); formal `arch/riscv64.taut` PMP W^X regions | **AArch64 EL1** flat physical (`hal_bare.S`, 77 LOC); MMU OFF (`SCTLR_EL1.M=0`) | Zero MMU, zero page tables, zero scheduler/IPC/driver code, zero userspace (`hal_imports = 0`, `24 KiB` `.bss`) |
| **`keel-micro` + M5 Driver Slice** *(Tier 2 -> Tier 3, Live)* | Hardened real-time / edge / robotics / isolated userspace drivers | **M -> S -> U-mode** (`hal.S`, 316 LOC); formal `arch/riscv64.taut` `satp`/`sstatus`/`mstatus` + 3-level 4 KiB **Sv39** W^X + stack guards + `ecall`/`sret` | **EL1 -> EL0** (`hal.S`, 366 LOC); formal `arch/aarch64.taut` `MAIR`/`TCR`/`SCTLR`/`SPSR` + 3-level 4 KiB **Stage-1 TTBR0** (`T0SZ=25`) + `WXN` + PXN/UXN + stack guards + `svc #0`/`eret` | 28 capability-gated syscalls, per-task CSpace, MCS `SchedContext`, zero-copy `SharedRing` SQ/CQ, disjoint MMIO & linear-ack IRQ driver isolation, `ksh` shell + 10/10 live audit |
| **`keel-server`** *(Tier 3 Full Roadmap)* | Multi-personality OS, DMA/virtio drivers, container/AI sandboxes | **HS/VS/VU (H-extension)** optional hypervisor + userspace servers over `SharedRing` + IOMMU | **EL2 (Stage-2)** optional hypervisor + **EL1/EL0** servers over `SharedRing` + SMMU | Full POSIX/WASI/FS/Net/GPU userspace personalities layered directly on M5's verified MMIO/IRQ/`SharedRing` primitives |

---

## 3. Measured Binary & Static-RAM Footprint (`keel-mcu32` vs `keel-bare` vs `keel-micro` M6)

All **10** freestanding ELF images below are freshly built via `./build/tools/build_kernel` (`--profile mcu32` + `--profile all --backend {kova,llvm}`), audited with **0 undefined symbols**, **0 RamFS bytes and 0 driver/SMP/CDT symbols on `keel-mcu32`**, **0 driver/SMP/CDT/IPC/MMU bloat on `keel-bare`**, **0 extra `.bss` bytes on `keel-micro`**, and booted live on QEMU:

| Target Architecture | Backend | Profile | `.text` | `.rodata` | Flash (`.text`+`.rodata`+pad) | `.user.text` / `.user.rodata` | Static RAM (`.data`+`.bss`+stack) | `.frame.pool` | Final ELF Undef | Budget / Isolation |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| **ARM Cortex-M4 (`thumbv7em`)** | LLVM `-Oz` | **`keel-mcu32`** | **4,236 B** | **416 B** | **4,652 B (4.54 KB)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS, `0` driver/SMP/CDT syms) |
| **RISC-V 32 (`rv32imac`)** | LLVM `-Oz` | **`keel-mcu32`** | **4,478 B** | **416 B** | **4,896 B (4.78 KB)** | **0 B / 0 B** | **2,560 B (2.50 KiB)** | **0 B** | **0** | **PASS** (`<= 6 KB` Flash, `<= 4 KiB` SRAM, `0 B` RamFS, `0` driver/SMP/CDT syms) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **22,264 B** | **928 B** | 23,192 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-75.2%** code vs `keel-micro` (`0` driver/SMP/CDT syms) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | 89,736 B | 3,070 B | 92,806 B | 11,586 B / 4,000 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | M6 SMP+CDT + M5 driver + 13/13 boot & 10/10 audit (`0` extra `.bss`) |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **17,380 B** | **928 B** | 18,308 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-71.4%** code vs `keel-micro` (`0` driver/SMP/CDT syms) |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | 60,852 B | 3,070 B | 63,922 B | 9,848 B / 4,000 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | M6 SMP+CDT + M5 driver + 13/13 boot & 10/10 audit (`0` extra `.bss`) |
| **RISC-V 64** | LLVM `-O2` | **`keel-bare`** | **14,328 B** | **830 B** | 15,158 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-83.8%** code vs `keel-micro` (`0` driver/SMP/CDT syms) |
| **RISC-V 64** | LLVM `-O2` | `keel-micro` | 88,212 B | 3,371 B | 91,583 B | 15,674 B / 3,602 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | M6 SMP+CDT + M5 driver + 13/13 boot & 10/10 audit (`0` extra `.bss`) |
| **AArch64** | LLVM `-O2` | **`keel-bare`** | **14,276 B** | **816 B** | 15,092 B | 0 B / 0 B | **24,576 B (24 KiB)** | 0 B | 0 | **-65.4%** code vs `keel-micro` (`0` driver/SMP/CDT syms) |
| **AArch64** | LLVM `-O2` | `keel-micro` | 41,232 B | 3,131 B | 44,363 B | 16,740 B / 3,656 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | M6 SMP+CDT + M5 driver + 13/13 boot & 10/10 audit (`0` extra `.bss`) |

**Static RAM scaling**: `keel-mcu32` uses **2.50 KiB (`2,560 B`)** total static SRAM (`512 B` 32-bit state arena + `2,048 B` stack, **0 B** RamFS, **0** driver/SMP/CDT symbols) — **-89.6% vs `keel-bare` (24 KiB)** and **-99.8% vs `keel-micro` (1,172 KiB)**.

### 3.1 Zero-LLVM Kova `keel-mcu32` Readiness Audit (Measured Toolchain Gaps — Fail-Closed)

Direct probing of host `taut 0.6.1` (frozen Stage-0) and `kova 1.3.4` (`kova targets` lists 32-bit `riscv32` `ilp32` ELF32 and `arm32` `aapcs32-thumbv7m` ELF32 target packs) revealed **4 concrete upstream gaps** preventing honest, budget-compliant Zero-LLVM Kova compilation of `keel-mcu32` today. Per Keel's zero-workaround policy, `./build/tools/build_kernel --profile mcu32 --backend kova` and `./build/tools/boot_qemu --profile mcu32 --backend kova` **fail closed** (verified in `--self-test`, zero silent fallback to LLVM):

| Target | Measured Failure / Gap (`taut 0.6.1` + `kova 1.3.4`) | Upstream Prerequisite |
|---|---|---|
| **`riscv32` (`rv32imac`)** | 1. Frozen Stage-0 `taut build --target riscv32 --backend kova --lib obj --no-runtime` evaluates `@target` using the 64-bit host (`os = "unix"` -> emits `"host"`/`"host-unix"`, 64-bit `i64` ABI, omits `@ffi.export`/`.text.boot`) and skips `--no-runtime` reachability pruning — emitting 363 KB KIR containing unreferenced `core/ramfs.taut` (`/etc/motd`, `ramfs_*`), 8 hosted runtime `UND` symbols (`kova_taut_alloc_words`, `taut_rc_inc`, `taut_float_to_text`, etc.), and stdlib `Float`/`Float64` trait impls (`fadd.f64`), which `kova 1.3.4` rejects with `COMPILE ERR (riscv32): emit_rv32: double-precision FP op 79 unsupported on RV32IMAF`.<br>2. Even on a minimal 10-line KIR module with `data @msg = "hello\x00"` + `sym_addr.ptr<as0> @msg`, `kova compile ... riscv32` emits ELF32 containing ONLY `.text` (`396 B`, `.text=48 B`) — **0 `.rodata` section**, **0 data symbols**, and **0 relocations**, blocking `@embed("assets/mcu32_romfs.bin")` XIP ROMFS & `c"..."` strings.<br>3. `kova as` rejects `riscv32` / `riscv32-elf` / `rv32` (`ASM ERR: mod_asm: unsupported target`), so `arch/riscv32/hal_mcu32.S` still requires `clang`. | 1. Pure-Taut `tautc-pure` freestanding 32-bit target lowering (`riscv32-freestanding` with 32-bit `USize`, `@ffi.export`/`.text.boot`, and `--no-runtime` dead-fn pruning).<br>2. `kova` ELF32 `.rodata` / custom section & `R_RISCV_HI20/LO12` (or PCREL) data relocation emission.<br>3. `kova as` RV32IMAC assembler target. |
| **`armv7em` (`cortex-m4` / `arm32`)** | 1. Frozen Stage-0 `taut 0.6.1 --backend kova` rejects `--target cortex-m4` and `--target arm32` outright (`unsupported --backend kova target`).<br>2. Direct `kova compile ... arm32 -Oz` on minimal `ro32.kir` emits ELF32 ARMv7-M Thumb-2 (`380 B`, `.text=32 B`), and on full `mcu32_rv32.kir` emits `72,540 B` (`.text=48,044 B` >> 6 KB Flash budget, 8 hosted `UND` symbols), but identically omits `.rodata`, `.text.boot`, data symbols, and `sym_addr` relocations.<br>3. `kova as` rejects `arm32` / `arm32-elf` / `thumbv7m` (`ASM ERR: mod_asm: unsupported target`), so `arch/armv7em/hal_mcu32.S` still requires `clang`. | 1. Pure-Taut `tautc-pure` freestanding `thumbv7em` Kova lowering + dead-fn pruning.<br>2. `kova` ELF32 ARMv7-M `.rodata` / `.text.boot` & data relocation emission.<br>3. `kova as` Thumb-2 assembler target. |

---

## 4. Formal Verification Metrics (Strict `D-53` Per-Layer Reporting)

| Verification Tier | Engine / Scope | Measured Results | Audit Gate |
|---|---|---|---|
| **Tier 1 (`keel-mcu32` L0 + L1)** | `taut check --warn-redundant-checks profiles/mcu32/boot.taut` (`rv32` & `thumbv7em`) | **3,256–3,257** L0-fast + **557** L1-Z3 (`0 Unknown`, `0` warnings) | Zero-RamFS `@embed(...)` static XIP ROMFS + compact 32b MCS/Ring/Cap |
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check --warn-redundant-checks profiles/bare/boot.taut` (`rv64` & `a64`) | **2,440** L0-fast + **386** L1-Z3 (`0 Unknown`, `0` warnings) | Tier-0 `core/` + Tier-1 flat no-MMU profile |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check --warn-redundant-checks kernel/boot.taut` (`rv64` & `a64`) | **5,245–5,250** L0-fast + **759–760** L1-Z3 (`0 Unknown`, `0` warnings) | Includes all `core/` (incl. M5 `driver_cap.taut`, M6 `smp.taut` & `cdt.taut`) + 71/29 `arch/` + `kernel/` + `@layout.niche` |
| **Tier 1 (`ksh` Shell L0 + L1)** | `taut check --warn-redundant-checks user/ksh.taut` (`rv64` & `a64`) | **661** L0-fast + **14** L1-Z3 (`0 Unknown`, `0` warnings) | Independent `@mem.no_heap` U-mode/EL0 shell + Tier-3 `driver` client/server + 10/10 `audit` |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --min-pins 140 --self-test` (`verify/pins.txt`) | **140/140** strict-wired pins (`0` drifted, `0` unwired) + **48/48** exact model bijection & execution + **20/20** `@linear` negative controls (`13` Ring + `3` `IrqAckObligation` + `4` `TlbShootdownToken`) | Canonical lexer-token SHA-256 + `--strict-wired` + 1-token tamper reject + `E0821`/`E0235`/`E0440`/`V1003` linear checks |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3,_m3_atomic,_m4,_m5,_m6}.taut` | **48/48** exhaustive BFS (**24** safety + **24** fault-injected) | Adds M6 Model 22 3-core FIFO ticket spinlock (`deadlock_free = true`, `keel_smp_ticket_lock_safe` + `keel_smp_ticket_lock_fault_skip_turn`), Model 23 multi-core TLB shootdown IPI (`deadlock_free = true`, `keel_smp_tlb_shootdown_safe` + `keel_smp_tlb_shootdown_fault_early_reclaim`), and Model 24 3-level CDT transitive revocation (`keel_cdt_transitive_revoke_safe` + `keel_cdt_fault_shallow_revoke`) |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`Lean v4.36.0`) | **4/4** entries x 2 targets (**8/8** builds, **0 stripped**): `kernel/boot` 371/371, `mcu32` 336/336, `bare` 224/224, `ksh` 5/5; **1,206/1,206** unique audited theorems (**448** `KeelMetatheory` + **236** `KeelMultiEntryDischarges` + **522** auto) | `lake build` + `lake setup-file`, `0 sorryAx`, `0` custom axioms; M6 proofs of ticket-lock mutual exclusion/wrap-safe distance/`k`-step FIFO starvation-freedom, cross-core zero-stale-TLB frame reclaim, CDT bit-exact pack/unpack, structural acyclicity, transitive rights monotonicity, complete subtree revocation & non-interference, and `.bss` `[816..968)` disjointness |
| **Dynamic Tests & Live QEMU** | `taut test` (`kova` & `aot`) + `./build/tools/boot_qemu` | **33/33** hosted tests (`live=0`, Kova `allocs=0`) + **10/10** live QEMU images PASS | `keel-mcu32` (RV32 + Cortex-M4, 4/4 across 6 exact lines) + `keel-bare` (5/5) + `keel-micro` (13/13 incl. `smp_cdt` + `ksh` + Tier-3 `driver` round-trip + 10/10 `audit`) |

---

## 5. Quick Commands

```bash
# Build & boot Tier-0.5 keel-mcu32 (32-bit RV32IMAC & ARM Cortex-M4, <= 6 KB Flash, 2,560 B SRAM, 0 B RamFS):
./build/tools/build_kernel --profile mcu32 --arch all
./build/tools/boot_qemu    --profile mcu32 --arch all

# Verify fail-closed rejection when requesting Kova on mcu32 (zero silent fallback to LLVM):
./build/tools/build_kernel --profile mcu32 --arch riscv32 --backend kova

# Build & boot Tier-1 keel-bare (64-bit no-MMU, flat HAL, RV64 + AArch64, Zero-LLVM Kova):
./build/tools/build_kernel --profile bare --arch all --backend kova
./build/tools/boot_qemu    --profile bare --arch all --backend kova

# Build & boot BOTH 64-bit profiles (keel-bare + keel-micro M5 Tier-3 driver slice) on RV64 + AArch64:
./build/tools/build_kernel --profile all --arch all --backend kova --validate-lowering
./build/tools/boot_qemu    --profile all --arch all --backend kova
```
