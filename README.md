# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) capability microkernel OS written in Pure Taut — booting live on bare-metal RISC-V 64 and AArch64 QEMU `virt`.**

Keel is the flagship systems-programming proof point of the [Taut](https://github.com/taut-lang/taut) language and [Kova](https://github.com/taut-lang/kova) compiler backend: **1,882 LOC of Pure-Taut kernel code** + **80 LOC RISC-V 64 / 89 LOC AArch64 assembly HAL**, compiled to freestanding ELF64 objects with **zero undefined runtime symbols**, **zero kernel heap allocations**, and **three orthogonal formal verification tiers** (L0/L1-SMT + exhaustive `@verify.model_check` + direct-production Lean 4 proofs).

---

## Architecture Overview

```
                     ┌─────────────────────────────────────────────┐
                     │          Keel Microkernel (Pure Taut)       │
                     │       1,882 LOC • @mem.no_heap • 0 allocs   │
                     ├──────────────────┬──────────────────────────┤
                     │ kernel/types.taut│ @distinct PhysAddr/Ppn/  │
                     │   (353 LOC)      │ VirtAddr/Asid/CapId/     │
                     │                  │ @ffi.repr(UInt8) enums   │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/mmu.taut  │ Sv39 & AArch64 Stage-1   │
                     │   (250 LOC)      │ `: N` bitfields + W^X    │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/frame.taut│ 256-frame static bitmap  │
                     │   (207 LOC)      │ allocator + conservation │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/cap.taut  │ 64-slot CSpace monotonic │
                     │   (266 LOC)      │ attenuation + revoke     │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/ipc.taut  │ 16-task + 16-EP 4-reg    │
                     │   (306 LOC)      │ zero-copy IPC + RR sched │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/uart.taut │ Wave-3 `trait Console`   │
                     │   (204 LOC)      │ NS16550A (RV64) / PL011  │
                     ├──────────────────┼──────────────────────────┤
                     │ kernel/boot.taut │ @ffi.export keel_main    │
                     │   (296 LOC)      │ 6 hardware boot tests    │
                     └─────────┬────────┴────────────┬─────────────┘
                               │ ELF64 0-undef `.o`  │
             ┌─────────────────┴─────────┐ ┌─────────┴─────────────────┐
             │ arch/riscv64/hal.S (80 LOC)│ │ arch/aarch64/hal.S (89 LOC)│
             │ linker.ld @ 0x8000_0000   │ │ linker.ld @ 0x4008_0000   │
             │ QEMU `virt` (-bios none)  │ │ QEMU `virt` (cortex-a72)  │
             │ NS16550A + sifive_test    │ │ PL011 + PSCI SYSTEM_OFF   │
             └───────────────────────────┘ └───────────────────────────┘
```

### Taut Wave 1–3 Systems Idioms Exercised
- **`@mem.no_heap`**: Statically enforced across every single kernel function; all kernel state lives in a statically reserved 4 KiB `.bss` arena (`512 × UInt64` words) passed from `hal.S`.
- **`@distinct` nominal types**: Zero-cost compile-time separation between `PhysAddr`, `VirtAddr`, `Ppn`, `CapId`, `TaskId`, `EndpointId`, `Asid`, and `MmioUart`.
- **`@ffi.repr(UInt64)` `: N` bitfields**: Exact architectural layouts for RISC-V `Sv39Pte` (64/64 bits) and ARMv8 `A64Pte` (64/64 bits), verified bit-equal against pure bitwise W^X constructors.
- **`@ffi.repr(UInt8)` compact enums**: `CapKind`, `SyscallOp`, `TaskState`, and `KernelErr` with zero-heap switch-lowered tags and `.rodata` C-string names.
- **Wave 3 `trait Console`**: Zero-vtable monomorphized console driver (`console_puts[C Console]`, `console_put_hex[C Console]`) over `@target(os = "freestanding", arch = ...)` volatile MMIO UARTs.
- **`.rodata` `c"..."` / `b"..."` & `wrapping { ... }`**: Zero-heap static boot banners/magic bytes and explicit modular arithmetic for MMIO addresses and IPC checksums.

---

## Live Bare-Metal QEMU Boot & ELF64 Metrics (M0)

All freestanding kernel objects are gated by `scripts/build_kernel.py` (`SHT_SYMTAB` parser asserting **0 undefined symbols** — zero `_taut_*`, `kova_*`, `malloc`, `free`, or `libc` references):

| Target Architecture | Backend | ELF64 Machine | Undef Syms | `.text` | `.rodata` | `.data` | `.bss` | Live QEMU `virt` Boot |
|---|---|---|---:|---:|---:|---:|---:|---|
| **AArch64** (`aarch64-freestanding`) | **Kova (Zero LLVM)** | `EM_AARCH64 (183)` | **0** | 19,160 B | 1,107 B | 0 B | 81,920 B | **PASS 6/6 in 27 ms** (exit 0) |
| **AArch64** (`aarch64-freestanding`) | LLVM (`-O2`) | `EM_AARCH64 (183)` | **0** | 9,996 B | 643 B | 0 B | 81,920 B | **PASS 6/6 in 27 ms** (exit 0) |
| **RISC-V 64** (`riscv64-freestanding`) | LLVM (`-O2 -mcmodel=medany`) | `EM_RISCV (243)` | **0** | 14,630 B | 1,155 B | 0 B | 81,920 B | **PASS 6/6 in 24 ms** (exit 0) |
| **RISC-V 64** (`riscv64-freestanding`) | Kova (`--lib obj --no-runtime`) | `EM_RISCV (243)` | **0** | 20,050 B | 1,107 B | 0 B | 81,920 B | ELF64 0-undef PASS (live boot awaiting Kova `R_RISCV_PCREL_LO12_I` fix) |

### Actual Captured UART Boot Logs

**RISC-V 64 (`qemu-system-riscv64 -machine virt -bios none -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=riscv64 cpu=0x0000000000000000 dtb=0x0000000087e00000 kmem=0x0000000080005000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 4 KiB static .bss)
[KEEL] ALL_PASS tests=6/6 arch_id=0x00000000000000f3
```

**AArch64 Kova — Zero LLVM (`qemu-system-aarch64 -machine virt -cpu cortex-a72 -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=aarch64 cpu=0x0000000000000000 dtb=0x0000000000000000 kmem=0x0000000040086000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 4 KiB static .bss)
[KEEL] ALL_PASS tests=6/6 arch_id=0x00000000000000b7
```

---

## 3-Tier Formal Verification Stack (Strict `D-53` Per-Layer Reporting)

Per Taut `D-53`, Keel reports each verification tier and trust boundary independently and **never sums heterogeneous proof layers**:

| Tier | Engine / Artifact | Verified Results | Trust Boundary / Audit |
|---|---|---:|---|
| **Tier 1 (L0-Fast)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **693** obligations (0 Unknown) | Zero-dep abstract interpretation & interval/range kernel |
| **Tier 1 (L1-SMT / QF_BV)** | `taut check kernel/boot.taut --strict-overflow` (Z3) | **29** obligations (0 Unknown) | Exact 64-bit `QF_BV` bitvector + LIA verification |
| **Tier 1 (Source Pins)** | `taut verify-proofs --pins verify/pins.txt` (`scripts/check_pins.py --self-test`) | **19/19** pinned fns (0 drifted) | Canonical lexer-token SHA-256; 1-token tamper fails closed |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check.taut` | **3** safety + **3** negative-control fault models (6/6 PASS) | Shared-MIR exhaustive BFS (`deadlock_free = true` for IPC) |
| **Tier 3 (Direct Lean 4)** | `scripts/verify_lean4.py` (`TautSpecDefs.olean` + `proofs/lean4/KeelMetatheory.lean`) | **12** auto-discharged + **31** `KeelMetatheory` theorems (**43/43 CLEAN**) | Live Lean 4 `v4.36.0`; `0 sorryAx`, `0 admit`, `0 native_decide`, `#print axioms` allowlist `{propext, Classical.choice, Quot.sound}` only |
| **Dynamic Tests & Coverage** | `taut test tests/kernel_test.taut` (Kova + LLVM) & `taut coverage` | **7/7** tests (`allocs=0, live=0`), **99.0%** fn cov, **0** P0 blind spots, **0** untested `unsafe` | Real production `kernel/*.taut` executed on host & QEMU |

### Highlighted Machine-Checked Lean 4 Theorems (`proofs/lean4/KeelMetatheory.lean`)
All proofs directly `import TautSpecDefs` freshly exported from `kernel/boot.taut` (zero detached parallel models):
- `keel_cap_attenuate_monotonic` & `keel_cap_derive_chain_monotonic`: Arbitrary-length capability derivation chains can never escalate rights beyond the root capability.
- `keel_cap_pack_unpack_{valid,kind,rights}`: Exact bit-level pack/unpack round-trips for capability slot metadata.
- `keel_frame_trace_conservation`: Inductive proof that arbitrary finite sequences of `alloc`/`free` transitions preserve `0 ≤ free`, `0 ≤ used`, and `free + used == total`.
- `keel_sv39_make_leaf_wx`, `keel_sv39_make_leaf_passes_wx_check`, `keel_sv39_make_leaf_ppn_roundtrip`: RISC-V Sv39 PTE W^X enforcement and 44-bit PPN extraction round-trip.
- `keel_a64_make_leaf_wx`, `keel_a64_make_leaf_passes_wx_check`, `keel_a64_make_leaf_ppn_roundtrip`: AArch64 Stage-1 4KB descriptor W^X (`AP[2]` RO or `PXN & UXN`) and 36-bit OA extraction round-trip.

---

## Quickstart (3 Commands)

Prerequisites: `taut`, `kova`, `clang` + `ld.lld`, `qemu-system-riscv64` / `qemu-system-aarch64`, and (for Tier 3) `lean` (`v4.36.0`).

```bash
# 1. Verify all 3 formal tiers (L0/L1 strict-overflow, Tier-2 modelcheck, Tier-3 Lean 4 + pins)
taut check kernel/boot.taut --strict-overflow --target riscv64-freestanding \
  && taut modelcheck verify/model_check.taut \
  && python3 scripts/verify_lean4.py \
  && python3 scripts/check_pins.py --self-test

# 2. Build freestanding ELF64 kernels (enforcing 0-undefined-symbol gate) & live-boot on QEMU
python3 scripts/build_kernel.py --arch all --backend kova \
  && python3 scripts/build_kernel.py --arch all --backend llvm \
  && python3 scripts/boot_qemu.py --arch riscv64 --backend llvm \
  && python3 scripts/boot_qemu.py --arch aarch64 --backend kova

# 3. Run hosted unit & integration tests (0 Perceus heap allocations, live=0)
taut test tests/kernel_test.taut --backend kova && taut test tests/kernel_test.taut --backend aot
```

---

## Roadmap
- **M0 (Current)**: Zero-heap capability microkernel core (MMU Sv39/AArch64 W^X, 256-frame bitmap allocator, 64-slot CSpace, 4-register IPC + priority/RR scheduler, MMIO UART `trait Console`), live QEMU RV64 & AArch64 boot, 3-tier verification (`43/43` Lean 4, `6/6` modelcheck, `19/19` pins).
- **M1**: Live Sv39 / AArch64 Stage-1 MMU activation, trap/syscall frame dispatch (`ecall`/`svc`), timer preemption (`CLINT`/ARM Generic Timer), and first user-space ELF64 task (`init`) communicating over verified IPC endpoints.

## License
Apache-2.0 — see [LICENSE](LICENSE).
