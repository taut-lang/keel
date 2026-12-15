# Keel 3-Tier Static OS Architecture (`docs/OS_TIERS.md`)

Keel scales from bare-metal no-MMU microcontrollers to hardware-isolated capability microkernels and future kernel-bypass multi-personality servers from a **single formally verified, zero-heap (`@mem.no_heap`) Tier-0 foundation (`core/`)**, selected cleanly at **compile time** via static OS profiles (`--profile bare|micro|all`) — with **zero runtime feature flags, zero dynamic kernel allocation, zero Python, and zero Clang (`kova as`)**.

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
│   17 capability-gated syscalls (`ecall` / `svc #0`), MCS `SchedContext`   │
│   budgeting, zero-copy `SharedRing` SQ/CQ stubs, interactive `ksh` shell  │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 1 (Live): `keel-bare` (`profiles/bare/boot.taut` + `hal_bare.S`)     │
│   No-MMU, single-core, zero-thread flat-physical image for MCUs/RTOSes:   │
│   ZERO page tables, ZERO virtual-address translation, ZERO IPC/trap/user  │
│   sections, `hal_imports = 0`, 24 KiB static `.bss` (`0` heap allocs)     │
├───────────────────────────────────────────────────────────────────────────┤
│ Tier 0 (Shared Foundation): `keel-core` (`core/` — `@mem.no_heap`)        │
│   • `core/types.taut`     @distinct PhysAddr/VirtAddr/Ppn/CapId/TaskId/   │
│                           EndpointId/Asid/SchedCtxId/RingIdx + D-60 enums │
│   • `core/cap.taut`       64-slot CSpace monotonic attenuation & revoke   │
│   • `core/uart.taut`      Wave-3 `trait Console`/`ConsoleRx` (16550/PL011)│
│   • `core/ramfs.taut`     `.rodata` RamFS + Lean 4 CWE-22 path safety     │
│   • `core/sched_ctx.taut` MCS `SchedContext` budget/period/attenuation    │
│   • `core/ring.taut`      Zero-copy `SharedRing` SPSC/MPSC 32b rollover   │
└───────────────────────────────────────────────────────────────────────────┘
```

### Key Design Properties of `keel-core`
1. **Strict Zero-Heap Discipline (`@mem.no_heap`)**: Every Tier-0 module operates exclusively over caller-provided static `.bss` state (`8 KiB` `KMEM_MIN_BYTES`, words `[0..704)` populated, `[704..1024)` reserved for Tier-3) and `.rodata` `c"..."`/`b"..."` literals.
2. **MCS-Style `SchedContext` Capability (`core/sched_ctx.taut`)**: Separates CPU execution authority from thread identity for deterministic real-time / robotics / AR-VR workloads:
   - Bounds invariant: `0 < budget_ticks <= period_ticks <= SCHED_MAX_TICKS` (`2^30 - 1`, guaranteeing overflow-free integer cross-multiplication).
   - Fail-closed preemption: `sched_ctx_decide_charge` enforces `consumed + delta <= budget` and returns `BudgetExhausted` immediately on overrun (`keel_sched_ctx_charge_exhausted_preempts`).
   - Period-gated replenishment: `sched_ctx_can_refill` refuses early refill when `elapsed < period`, preventing bandwidth amplification (`keel_sched_ctx_refill_requires_full_period`).
   - Monotonic utilization attenuation: deriving a child `SchedContext` clamps `child_budget <= parent_budget` and requires `child_period >= parent_period`, proving exact integer CPU-share monotonicity `child_budget * parent_period <= parent_budget * child_period` transitively across arbitrary delegation chains (`keel_sched_ctx_attenuate_monotonic_utilization`, `keel_sched_ctx_derive_chain_monotonic`).
3. **Zero-Copy `SharedRing` SPSC/MPSC Channel (`core/ring.taut`)**: io_uring-style kernel-bypass submission/completion ring (`RING_CAP = 16`, `RING_MASK = 15`, nominal `@distinct RingIdx`) using 32-bit modular free-running indices (`0..=0xFFFFFFFF`, mod `2^32`, exact multiple of 16):
   - Native hardware ABA-free 64-bit monotonic `(gen32 << 32) | pos32` MPSC cursors (`ring_mpsc_try_claim` via `atomic_cas_raw` `AcqRel/Acquire` on `claim_tail` -> exclusive `ring_mpsc_write_slot` -> non-blocking ordered Release publication `ring_mpsc_try_publish` via `AcqRel` CAS on `tail`), paired symmetrically with consumer `Acquire` loads of `tail` before payload reads and `Release` stores of `head` after reads (`core/types.taut` `kmem_load_acq` / `kmem_store_rel` / `kmem_cas_acq_rel`). Synchronous `ring_push` claims strictly when `claim == tail` (zero abandoned reservations) and `ring_process_sq_to_cq_one` publishes CQ before popping SQ (lossless backpressure).
   - Wrap-safe occupancy conservation across exact `0xFFFFFFFF -> 0` rollover (`keel_ring_count_wrap_conservation`, `keel_ring_pop_wrap_conservation`).
   - Full/empty fail-closed boundaries (`RingFull` / `RingEmpty`) and MPSC two-phase `claim_tail` slot non-aliasing (`keel_ring_mpsc_claim_disjoint` proving `ring_slot_raw claim_tail ≠ ring_slot_raw ((head + k) % 2^32)` for every unread or already-claimed entry `k`).

---

## 2. Hardware Privilege-Level & Memory-Protection Mapping

| Static Profile | Target Class | RISC-V 64 Privilege & Protection | AArch64 Privilege & Protection | Isolation / TCB Surface |
|---|---|---|---|---|
| **`keel-bare`** *(Tier 1, Live)* | MCUs, bare-metal controllers, safety-critical sensors, bootloaders | **M-mode** flat physical (`hal_bare.S`, 68 LOC); MMU OFF (`satp=0`); optional **PMP** regions (`pmpcfg*`/`pmpaddr*`) for static SRAM/MMIO write-protection | **EL1** flat physical (`hal_bare.S`, 76 LOC); MMU OFF (`SCTLR_EL1.M=0`); optional Cortex-R **PMSAv8 MPU** regions on no-MMU silicon | Zero MMU, zero page tables, zero scheduler/IPC, zero userspace sections (`hal_imports = 0`) |
| **`keel-micro`** *(Tier 2, Live)* | Hardened real-time / edge / robotics / AR-VR microkernel | **M -> S -> U-mode** (`hal.S`, 325 LOC); PMP0 + `medeleg` + 3-level 4 KiB **Sv39** W^X + stack guard pages + `ecall`/`sret` + `SUM` bracketed user access | **EL1 -> EL0** (`hal.S`, 384 LOC); 3-level 4 KiB **Stage-1 TTBR0** (`T0SZ=25`) + `SCTLR_EL1.WXN` + PXN/UXN SMEP + stack guard pages + `svc #0`/`eret` + `ldtrb`/`sttr` + 176B AAPCS64 `d8–d15` save + full FP/SIMD scrub | Capability-gated syscalls, per-task CSpace ownership, MCS `SchedContext`, zero-copy `SharedRing` SQ/CQ |
| **`keel-server`** *(Tier 3, Planned)* | Multi-personality OS, isolated drivers, container/AI sandboxes | **HS/VS/VU (H-extension)** optional hypervisor boundary + userspace servers over `SharedRing` SQ/CQ + capability-gated IOMMU/DMA | **EL2 (Stage-2)** optional hypervisor boundary + **EL1/EL0** servers over `SharedRing` SQ/CQ + SMMU DMA domains | Unprivileged userspace personalities (POSIX/WASI/FS/Net/GPU) with zero kernel bloat |

---

## 3. Measured Binary & Static-RAM Footprint (`keel-bare` vs `keel-micro`)

All 8 ELF64 images below are freshly built via `./build/tools/build_kernel --profile all --arch all --backend {kova,llvm}` using Zero-Clang `kova as`, audited with **0 undefined symbols** and **0 `R_RISCV_HI20`**, and booted live on QEMU `virt`:

| Target Architecture | Backend | Profile | `.text` | `.rodata` | `.user.text` | `.user.rodata` | `.bss` (+ `.user.bss`) | `.frame.pool` | Final ELF Undef | Code Size Delta (`.text` + `.user.text`) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **31,078 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **0 B** | **0** | **-66.4%** (`-61.1%` kernel `.text`) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | 79,846 B | 2,638 B | 12,628 B | 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | baseline |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **25,108 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **0 B** | **0** | **-65.6%** (`-59.3%` kernel `.text`) |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | 61,620 B | 2,638 B | 11,264 B | 3,200 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | baseline |
| **RISC-V 64** | LLVM `-O2` | **`keel-bare`** | **16,382 B** | **830 B** | **0 B** | **0 B** | **24,576 B** | **0 B** | **0** | **-75.9%** (`-70.3%` kernel `.text`) |
| **RISC-V 64** | LLVM `-O2` | `keel-micro` | 55,100 B | 3,090 B | 12,818 B | 2,872 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | baseline |
| **AArch64** | LLVM `-O2` | **`keel-bare`** | **14,452 B** | **816 B** | **0 B** | **0 B** | **24,576 B** | **0 B** | **0** | **-67.6%** (`-51.9%` kernel `.text`) |
| **AArch64** | LLVM `-O2` | `keel-micro` | 30,072 B | 2,488 B | 14,476 B | 2,925 B | 126,976 B (+24,576 B) | 1,048,576 B | 0 | baseline |

**Static RAM reduction**: `keel-bare` uses **24 KiB** total static RAM (`8 KiB` state arena + `16 KiB` stack) vs `keel-micro`'s **1,172 KiB** (`124 KiB` kernel `.bss` incl. 32 KiB page tables + `24 KiB` `.user.bss` + `1,024 KiB` `.frame.pool`) — a **98.0% static RAM reduction**.

---

## 4. Formal Verification Metrics (Strict `D-53` Per-Layer Reporting)

| Verification Tier | Engine / Scope | Measured Results | Audit Gate |
|---|---|---|---|
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check profiles/bare/boot.taut --strict-overflow` (`rv64` & `a64`) | **800** L0-fast + **80** L1-Z3 (`0 Unknown`) | Zero-dep interval/range + Z3 `QF_BV`/LIA + C11 atomic ordering |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **2,498** L0-fast + **162** L1-Z3 (`0 Unknown`) | Includes all `core/` + `kernel/` contracts |
| **Tier 1 (`ksh` Shell L0 + L1)** | `taut check user/ksh.taut --strict-overflow` (`rv64` & `a64`) | **336** L0-fast + **25** L1-Z3 (`0 Unknown`) | Independent `@mem.no_heap` U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --self-test` (`verify/pins.txt`) | **71/71** wired pins (`0` drifted, `0` unwired) + **24/24** exact model bijection & execution | Canonical lexer-token SHA-256 + 1-token tamper reject |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3}.taut` | **24/24** exhaustive BFS (**12** safety + **12** fault-injected) | Includes MCS `SchedContext` (54 states), `SharedRing` full-cap-16 rollover/MPSC (856 states), AND concurrent MPSC publish torn-snapshot interleaving (Model 11: 151 states safe + 65 states R4 fault) |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`Lean v4.36.0`) | **98/98** manifest obls/target (**54** auto + **44** exact-type discharges, **0 stripped**); **317/317** unique audited theorems (**54** RV64 + **54** A64 + **209** `KeelMetatheory`) | `lake build` + `lake setup-file`, `0 sorryAx`, `0` custom axioms, 64-hex SHA-256 manifest tamper self-test |
| **Dynamic Tests & Live QEMU** | `taut test` (`kova` & `aot`) + `./build/tools/boot_qemu --profile all` | **20/20** hosted tests (`allocs=0, live=0`) + **8/8** live QEMU images PASS | `keel-bare` (5/5 core tests) + `keel-micro` (10/10 boot + 15 `ksh` cmds + 8/8 hostile `audit`) |

---

## 5. Quick Commands

```bash
# Build & boot Tier-1 keel-bare (no-MMU, flat HAL, RV64 + AArch64, Zero-LLVM Kova):
./build/tools/build_kernel --profile bare --arch all --backend kova
./build/tools/boot_qemu    --profile bare --arch all --backend kova

# Build & boot BOTH profiles (keel-bare + keel-micro) on BOTH architectures:
./build/tools/build_kernel --profile all --arch all --backend kova
./build/tools/boot_qemu    --profile all --arch all --backend kova
```
