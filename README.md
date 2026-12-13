# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) capability microkernel OS written in Pure Taut — booting live with hardware virtual memory (MMU ON), real unprivileged user mode (`U-mode` / `EL0`), and hardware `ecall`/`svc #0` syscalls on BOTH RISC-V 64 and AArch64 QEMU `virt` using Zero-LLVM Kova.**

Keel is the flagship systems-programming proof point of the [Taut](https://github.com/taut-lang/taut) language and [Kova](https://github.com/taut-lang/kova) compiler backend: **2,702 LOC of Pure-Taut kernel code** + **138 LOC Pure-Taut userspace payload (`user/hello_ipc.taut`)** + **248 LOC RISC-V 64 / 245 LOC AArch64 assembly HAL**, compiled to freestanding ELF64 objects with **zero undefined runtime symbols**, **zero kernel heap allocations**, and **three orthogonal formal verification tiers** (L0/L1-SMT + exhaustive `@verify.model_check` + direct-production Lean 4 proofs).

---

## Architecture Overview (M1)

```
                     ┌──────────────────────────────────────────────────────────┐
                     │        Unprivileged Userspace (`U-mode` / `EL0`)         │
                     │  user/hello_ipc.taut (138 LOC • @mem.no_heap • 0 allocs) │
                     │  `.user.text` (U+R+X, PXN=1) • `.user.bss` (U+R+W, XN)   │
                     └───────────────────────────┬──────────────────────────────┘
                                                 │ Hardware `ecall` (RV64) / `svc #0` (A64)
                     ┌───────────────────────────▼──────────────────────────────┐
                     │          Keel Microkernel (`S-mode` / `EL1`)             │
                     │       2,702 LOC • @mem.no_heap • 0 heap allocs           │
                     ├──────────────────┬───────────────────────────────────────┤
                     │ kernel/types.taut│ @distinct PhysAddr/Ppn/VirtAddr/Asid/ │
                     │   (246 LOC)      │ CapId, native D-60 `@ffi.repr` enums, │
                     │                  │ BootInfo (18w) + TrapFrame (10w)      │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/mmu.taut  │ 3-level 4 KiB Sv39 & EL1 Stage-1 PTEs,│
                     │   (663 LOC)      │ `: N` bitfields, W^X + PXN/UXN SMEP,  │
                     │                  │ static `.bss` boot page-table builders│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/frame.taut│ 256-frame static bitmap allocator +   │
                     │   (207 LOC)      │ free + used == total conservation     │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/cap.taut  │ 64-slot CSpace monotonic attenuation  │
                     │   (266 LOC)      │ + transitive subtree revocation       │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/ipc.taut  │ 16-task + 16-EP 4-register zero-copy  │
                     │   (306 LOC)      │ IPC + priority/round-robin scheduler  │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/trap.taut │ @ffi.export `keel_trap_dispatch`:     │
                     │   (404 LOC)      │ capability-gated syscalls + user-ptr  │
                     │                  │ bounds validation (`PermDenied`/`Bad`)│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/uart.taut │ Wave-3 `trait Console` over volatile  │
                     │   (204 LOC)      │ NS16550A (RV64) & PL011 (AArch64)     │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/boot.taut │ @codegen.link_section(".text.boot")   │
                     │   (406 LOC)      │ `keel_main`: 6 core + live MMU + EL0  │
                     └─────────┬────────┴──────────────┬────────────────────────┘
                               │ ELF64 0-undef `.o`    │
             ┌─────────────────┴───────────┐ ┌─────────┴───────────────────┐
             │ arch/riscv64/hal.S (248 LOC)│ │ arch/aarch64/hal.S (245 LOC)│
             │ linker.ld @ 0x8000_0000     │ │ linker.ld @ 0x4008_0000     │
             │ M->S (PMP+medeleg) -> Sv39  │ │ EL1 Stage-1 TTBR0 (T0SZ=25) │
             │ -> U-mode (`sret`/`ecall`)  │ │ -> EL0 (`eret`/`svc #0`)    │
             │ NS16550A + sifive_test      │ │ PL011 + PSCI SYSTEM_OFF     │
             └─────────────────────────────┘ └─────────────────────────────┘
```

### Key M1 Hardware & Verification Milestones
- **Zero-LLVM Kova Primary on BOTH RISC-V 64 and AArch64**: Every M0 workaround (`DEF-63`–`DEF-71`) is gone — zero `.ll` `-mcmodel=medany` patching (`DEF-68`), `@codegen.link_section(".text.boot")` active on both architectures (`DEF-69`), native `@ffi.repr(UInt8)` `.tag()` directly inside `@mem.no_heap` (`DEF-63`/`DEF-64`), and direct `QF_BV` + Lean 4 bitfield `.raw()` proofs (`DEF-66`/`DEF-71`).
- **Live Hardware Virtual Memory (Strict 4 KiB W^X + Kernel/User Isolation)**:
  - **RISC-V 64**: `hal.S` boots in M-mode (`-bios none`), configures PMP + `medeleg`, drops cleanly via `mret` to **S-mode**, then Pure-Taut `sv39_build_boot_tables` builds real 3-level 4 KiB Sv39 tables in a static `.bss` 24 KiB page pool (`.text` R+X, `.rodata` R, `.data`/`.bss`/MMIO R+W, `.user.text` U+R+X, `.user.rodata` U+R, `.user.bss` U+R+W) and activates `satp` (`MODE=8`) + `sfence.vma`.
  - **AArch64**: Pure-Taut `a64_build_boot_tables` builds real 3-level 4 KiB EL1 Stage-1 TTBR0 tables (`T0SZ=25`, `MAIR_EL1` Normal WBWA + Device-nGnRnE) with hardware **PXN/UXN SMEP enforcement** (kernel pages have `UXN=1`; user code pages have `PXN=1, UXN=0` so EL1 can never execute user code!) and activates `SCTLR_EL1.M=1`.
- **Real Unprivileged Userspace & Capability-Gated Syscalls**:
  - `user/hello_ipc.taut` is independently compiled as a freestanding `@mem.no_heap` ELF64 object (`--lib obj --no-runtime`), placed in page-isolated `.user.text`/`.user.rodata`/`.user.bss` sections, and entered via `sret` (U-mode) / `eret` (EL0).
  - Executes 8 real hardware traps (`ecall` / `svc #0`) handled in Pure-Taut `keel_trap_dispatch`: `SYS_GET_TASK_ID`, `SYS_CONSOLE_WRITE`, `SYS_IPC_SEND`, `SYS_IPC_RECV` (4-word round-trip with badge `0x1337`), `SYS_EXIT`, **plus two live negative security probes**: unauthorized endpoint send without `RIGHT_SEND` -> `KernelErr.PermDenied (3)` and forged kernel-address pointer (`0x0010_0000`) -> `KernelErr.BadUserPtr (11)`.
- **Transparent Assembly HAL Budget**: `arch/riscv64/hal.S` is **248 LOC** and `arch/aarch64/hal.S` is **245 LOC** (expanded cleanly from M0's 80/89 LOC solely for M->S delegation, `satp`/`TTBR0` MMU activation, full 32-register trap save/restore vectors, `sret`/`eret` ring switch, `SUM`-guarded user-memory copy helpers, and the 3-instruction `.user.text` `keel_ecall` trampoline).

---

## Live Bare-Metal QEMU Boot & ELF64 Metrics (M1)

All freestanding kernel (`kernel/boot.taut`) and userspace (`user/hello_ipc.taut`) objects — AND the final linked ELF64 images — are gated by `scripts/build_kernel.py` (`SHT_SYMTAB` parser asserting **0 undefined runtime symbols** and **0 medlow `R_RISCV_HI20` relocations**):

| Target Architecture | Backend | ELF64 Machine | Final ELF Undef | `.text` | `.rodata` | `.user.text` | `.user.rodata` | `.bss` + `.user.bss` | Live QEMU `virt` Boot (MMU ON + U/EL0) |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| **RISC-V 64** (`riscv64-freestanding`) | **Kova (Zero LLVM)** | `EM_RISCV (243)` | **0** | 29,354 B | 944 B | 1,062 B | 121 B | 139,264 B | **PASS 8/8 in 59 ms** (exit 0, `satp=0x800000000008000c`) |
| **AArch64** (`aarch64-freestanding`) | **Kova (Zero LLVM)** | `EM_AARCH64 (183)` | **0** | 24,244 B | 944 B | 952 B | 121 B | 139,264 B | **PASS 8/8 in 49 ms** (exit 0, `SCTLR_EL1=0xc5183d`) |
| **RISC-V 64** (`riscv64-freestanding`) | LLVM (`-O2`, zero `.ll` hacks) | `EM_RISCV (243)` | **0** | 25,164 B | 928 B | 372 B | 119 B | 139,264 B | **PASS 8/8 in 28 ms** (exit 0) |
| **AArch64** (`aarch64-freestanding`) | LLVM (`-O2`) | `EM_AARCH64 (183)` | **0** | 13,736 B | 829 B | 552 B | 183 B | 139,264 B | **PASS 8/8 in 29 ms** (exit 0) |

### Actual Captured Zero-LLVM Kova UART Boot Logs

**RISC-V 64 Kova — Zero LLVM (`qemu-system-riscv64 -machine virt -bios none -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=riscv64 cpu=0x0000000000000000 dtb=0x0000000087e00000 info=0x0000000080014000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 4 KiB static .bss)
[KEEL] PASS m1_mmu_live ctrl=0x800000000008000c
[USER] hello from U-mode/EL0 Pure-Taut task!
[USER] PASS syscalls=5/5 (tid, console, ipc_rt, cap_deny, bad_ptr_deny)
[KEEL] PASS m1_umode_syscall_ipc syscalls=0x0000000000000008 cap_denies=0x0000000000000001 bad_ptrs=0x0000000000000001
[KEEL] ALL_PASS tests=8/8 arch_id=0x00000000000000f3
```

**AArch64 Kova — Zero LLVM (`qemu-system-aarch64 -machine virt -cpu cortex-a72 -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=aarch64 cpu=0x0000000000000000 dtb=0x0000000000000000 info=0x0000000040092000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 4 KiB static .bss)
[KEEL] PASS m1_mmu_live ctrl=0x0000000000c5183d
[USER] hello from U-mode/EL0 Pure-Taut task!
[USER] PASS syscalls=5/5 (tid, console, ipc_rt, cap_deny, bad_ptr_deny)
[KEEL] PASS m1_umode_syscall_ipc syscalls=0x0000000000000008 cap_denies=0x0000000000000001 bad_ptrs=0x0000000000000001
[KEEL] ALL_PASS tests=8/8 arch_id=0x00000000000000b7
```

---

## 3-Tier Formal Verification Stack (Strict `D-53` Per-Layer Reporting)

Per Taut `D-53`, Keel reports each verification tier and trust boundary independently and **never sums heterogeneous proof layers**:

| Tier | Engine / Artifact | Verified Results | Trust Boundary / Audit |
|---|---|---:|---|
| **Tier 1 (Kernel L0-Fast)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **1,173** obligations (0 Unknown) | Zero-dep abstract interpretation & interval/range kernel |
| **Tier 1 (Kernel L1-SMT / QF_BV)** | `taut check kernel/boot.taut --strict-overflow` (Z3) | **47** obligations (0 Unknown) | Exact 64-bit `QF_BV` bitvector (incl. `: N` bitfield `.raw()`) + LIA |
| **Tier 1 (User L0-Fast + L1-SMT)** | `taut check user/hello_ipc.taut --strict-overflow` (`rv64` & `a64`) | **102** L0-fast + **2** L1-Z3 (0 Unknown) | Independent `@mem.no_heap` freestanding userspace payload |
| **Tier 1 (Native Source Pins)** | `taut verify-proofs --pins verify/pins.txt` (`scripts/check_pins.py --self-test`) | **28/28** pinned fns (0 drifted) | Canonical lexer-token SHA-256; 1-token tamper fails closed |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check.taut` | **5** safety + **5** fault-injected negative controls (**10/10 PASS**) | Shared-MIR exhaustive BFS: CSpace, Frame, IPC (`deadlock_free`), MMU W^X/Isolation, Syscall Cap-Gate |
| **Tier 3 (Direct Lean 4)** | `scripts/verify_lean4.py` (`TautSpecDefs.olean` + `proofs/lean4/KeelMetatheory.lean`) | **21** auto-discharged + **46** `KeelMetatheory` theorems (**67/67 CLEAN**) | Live Lean 4 `v4.36.0`; `0 sorryAx`, `0 admit`, `0 native_decide`, `#print axioms` allowlist `{propext, Classical.choice, Quot.sound}` only |
| **Dynamic Tests & Coverage** | `taut test tests/kernel_test.taut` (Kova + LLVM) & `taut coverage` | **9/9** tests (`allocs=0, live=0`), **118/118 (100%)** hand-written kernel fns (**93.7%** incl. 8 pruned auto-derived `from_tag`/`name`), **84.4%** lines, **0** Unknown, **0** untested `unsafe` | Real production `kernel/*.taut` executed on host & QEMU |

### Highlighted Machine-Checked Lean 4 Theorems (`proofs/lean4/KeelMetatheory.lean`)
All 46 theorems directly `import TautSpecDefs` freshly exported from `kernel/boot.taut` (zero detached parallel models):
- **MMU & Bitfield Equivalence (M0 + M1)**:
  - `keel_sv39_record_raw_eq_leaf` & `keel_a64_record_raw_eq_leaf`: Exact bit-for-bit equivalence between `@ffi.repr(UInt64)` `: N` bitfield `.raw()` packing and pure bitwise constructors (`DEF-71` live!).
  - `keel_sv39_make_leaf_wx`, `keel_a64_make_leaf_wx`, `keel_sv39_make_leaf_ppn_roundtrip`, `keel_a64_make_leaf_ppn_roundtrip`: Hardware W^X enforcement and PPN/OA extraction round-trips.
  - `keel_a64_user_page_pxn_enforced` & `keel_a64_kernel_page_uxn_enforced`: Hardware SMEP/isolation — every AArch64 user leaf sets `PXN=1` (EL1 cannot execute user memory) and every kernel leaf sets `UXN=1` (EL0 cannot execute kernel memory).
  - `keel_user_buf_disjoint_from_kernel` & `keel_addr_ranges_disjoint_symm`: Validated user buffers `[ptr, ptr + len)` inside `[u_lo, u_hi)` can never overlap any disjoint kernel memory range.
- **Capability & Syscall Gate (M0 + M1)**:
  - `keel_cap_attenuate_monotonic` & `keel_cap_derive_chain_monotonic`: Arbitrary-length capability derivation chains can never escalate rights beyond the root capability.
  - `keel_syscall_cap_gate_sound` & `keel_syscall_resource_requires_valid_cap`: Resource-touching syscalls (`ConsoleWrite`, `IpcSend`, `IpcRecv`, `IpcReply`, `CapDerive`, `CapRevoke`) strictly require a valid capability holding the required right bit.
- **Physical Frame Conservation (M0)**:
  - `keel_frame_trace_conservation`: Inductive proof that arbitrary finite sequences of `alloc`/`free` transitions preserve `0 ≤ free`, `0 ≤ used`, and `free + used == total`.

---

## Quickstart (3 Commands)

Prerequisites: `taut`, `kova`, `clang` + `ld.lld`, `qemu-system-riscv64` / `qemu-system-aarch64`, and (for Tier 3) `lean` (`v4.36.0`).

```bash
# 1. Verify all 3 formal tiers (L0/L1 strict-overflow, Tier-2 10/10 modelcheck, Tier-3 67/67 Lean 4 + 28/28 pins)
taut check kernel/boot.taut --strict-overflow --target riscv64-freestanding \
  && taut check user/hello_ipc.taut --strict-overflow --target riscv64-freestanding \
  && taut modelcheck verify/model_check.taut \
  && python3 scripts/verify_lean4.py \
  && python3 scripts/check_pins.py --self-test

# 2. Build freestanding ELF64 kernel + user images (0-undef gate) & live-boot Zero-LLVM Kova on QEMU (RV64 + AArch64)
python3 scripts/build_kernel.py --arch all --backend kova \
  && python3 scripts/boot_qemu.py --arch all --backend kova

# 3. Run hosted unit & integration tests (9/9 PASS, 0 Perceus heap allocations, live=0)
taut test tests/kernel_test.taut --backend kova && taut test tests/kernel_test.taut --backend aot
```

---

## Roadmap
- **M0 (Done)**: Zero-heap capability microkernel core (MMU Sv39/AArch64 W^X, 256-frame bitmap allocator, 64-slot CSpace, 4-register IPC + priority/RR scheduler, MMIO UART `trait Console`), live QEMU boot, 3-tier verification (`43/43` Lean 4, `6/6` modelcheck, `19/19` pins).
- **M1 (Current)**: Zero-LLVM Kova primary on BOTH RISC-V 64 & AArch64, live 3-level Sv39 & EL1 Stage-1 4 KiB W^X/PXN/UXN MMU activation, real `M->S->U` & `EL1->EL0` privilege ring drop, real `ecall`/`svc #0` capability-gated syscalls, first Pure-Taut userspace payload (`user/hello_ipc.taut`) with live negative capability & forged-pointer rejection, expanded 3-tier verification (`67/67` Lean 4, `10/10` modelcheck, `28/28` pins).
- **M2 (Next)**: Hardware timer preemption (`CLINT` / ARM Generic Timer IRQ), multi-task user address-space context switch (ASID-tagged `satp` / `TTBR0_EL1`), multi-process userspace client/server IPC ping-pong, and ELF64 userloader.

## License
Apache-2.0 — see [LICENSE](LICENSE).
