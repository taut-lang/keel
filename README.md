# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) capability microkernel OS written in Pure Taut — booting live with hardware virtual memory (MMU ON), an interactive unprivileged shell (`ksh` in `U-mode` / `EL0`), verified RamFS, and live exploit-rejection proofs on BOTH RISC-V 64 and AArch64 QEMU `virt` using Zero-LLVM Kova (`0` Python files!).**

Keel is the flagship systems-programming proof point of the [Taut](https://github.com/taut-lang/taut) language and [Kova](https://github.com/taut-lang/kova) compiler backend: **3,438 LOC of Pure-Taut kernel code** + **630 LOC Pure-Taut interactive userspace shell (`user/ksh.taut`)** + **1,512 LOC Pure-Taut build/QEMU/proof tooling (`0 .py` files!)** + **257 LOC RISC-V 64 / 251 LOC AArch64 assembly HAL**, compiled to freestanding ELF64 objects with **zero undefined runtime symbols**, **zero kernel heap allocations**, and **three orthogonal formal verification tiers** (L0/L1-SMT + `14/14` exhaustive `@verify.model_check` + `94/94` direct-production Lean 4 proofs).

> See **[`docs/WHY_FORMAL_OS.md`](docs/WHY_FORMAL_OS.md)** for the full CVE-elimination matrix (CWE-119/787, CWE-190, CWE-415/416, CWE-269, CWE-22, W^X/SMEP) and the empirical ledger of 14 real compiler/backend/HAL bugs caught by Keel's formal gates.

---

## Architecture Overview (M2)

```
                     ┌──────────────────────────────────────────────────────────┐
                     │        Unprivileged Userspace (`U-mode` / `EL0`)         │
                     │    user/ksh.taut (630 LOC • @mem.no_heap • 0 allocs)     │
                     │  Interactive shell: help, uname, echo, ps, mem, caps,    │
                     │  ls, cat, ipc, audit (5 live hostile probes!), halt/exit │
                     │  `.user.text` (U+R+X, PXN=1) • `.user.bss` (U+R+W, XN)   │
                     └───────────────────────────┬──────────────────────────────┘
                                                 │ Hardware `ecall` (RV64) / `svc #0` (A64)
                     ┌───────────────────────────▼──────────────────────────────┐
                     │          Keel Microkernel (`S-mode` / `EL1`)             │
                     │       3,438 LOC • @mem.no_heap • 0 heap allocs           │
                     ├──────────────────┬───────────────────────────────────────┤
                     │ kernel/types.taut│ @distinct PhysAddr/Ppn/VirtAddr/Asid/ │
                     │   (263 LOC)      │ CapId, native D-60 `@ffi.repr` enums, │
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
                     │   (278 LOC)      │ + transitive subtree revocation       │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/ipc.taut  │ 16-task + 16-EP 4-register zero-copy  │
                     │   (322 LOC)      │ IPC + priority/round-robin scheduler  │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/ramfs.taut│ Static `.rodata` RamFS (/etc/motd,    │
                     │   (291 LOC)      │ /etc/version, /proc/proofs, cve_shield│
                     │                  │ + Lean 4 CWE-22 traversal rejection)  │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/trap.taut │ @ffi.export `keel_trap_dispatch`: 13  │
                     │   (682 LOC)      │ capability-gated syscalls + bounds    │
                     │                  │ validation (`PermDenied`/`BadUserPtr`)│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/uart.taut │ Wave-3 `trait Console` Tx + Rx over   │
                     │   (304 LOC)      │ NS16550A (RV64) & PL011 (AArch64)     │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/boot.taut │ @codegen.link_section(".text.boot")   │
                     │   (428 LOC)      │ `keel_main`: boot self-tests + `ksh`  │
                     └─────────┬────────┴──────────────┬────────────────────────┘
                               │ ELF64 0-undef `.o`    │
             ┌─────────────────┴───────────┐ ┌─────────┴───────────────────┐
             │ arch/riscv64/hal.S (257 LOC)│ │ arch/aarch64/hal.S (251 LOC)│
             │ linker.ld @ 0x8000_0000     │ │ linker.ld @ 0x4008_0000     │
             │ M->S (PMP+medeleg) -> Sv39  │ │ EL1 Stage-1 TTBR0 (T0SZ=25) │
             │ -> U-mode (`sret`/`ecall`)  │ │ -> EL0 (`eret`/`svc #0`)    │
             │ NS16550A + sifive_test      │ │ PL011 + PSCI SYSTEM_OFF     │
             └─────────────────────────────┘ └─────────────────────────────┘
```

### Pure-Taut Tooling (`tools/`, **0 `.py` Files!**)
Every build, ELF64 symbol-gate, QEMU harness, Lean 4 axiom auditor, and pin verifier script is implemented in **100% Pure Taut** (compiled natively with Zero-LLVM Kova, enforced in CI by a fail-closed `0 .py` policy gate):
- `tools/build_kernel/main.taut` — compiles `kernel/boot.taut` + `user/ksh.taut`, parses ELF64 `SHT_SYMTAB` + `SHT_RELA` natively in Pure Taut (`0` forbidden undefined symbols, `0 R_RISCV_HI20`), assembles `hal.S`, links with `ld.lld`, and enforces `0` undefined symbols on final ELF64 images.
- `tools/boot_qemu/main.taut` — launches QEMU with automated interactive UART shell verification (`help`, `uname`, `echo`, `ps`, `mem`, `caps`, `ls`, `cat`, `ipc`, `audit`, `halt`) OR `--interactive` live TTY pass-through so you can type commands directly at `keel> `!
- `tools/verify_lean4/main.taut` — runs `--export-lean4`, compiles `TautSpecDefs.olean` + `KeelMetatheory.olean`, rejects `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and runs `#print axioms` on all 94 theorems.
- `tools/check_pins/main.taut` — wraps `taut verify-proofs --pins verify/pins.txt` + strict `D-53` receipt check + fail-closed `--self-test` tamper verification.

---

## Live Bare-Metal QEMU Boot & ELF64 Metrics (M2)

All freestanding kernel (`kernel/boot.taut`), userspace shell (`user/ksh.taut`), and final linked ELF64 images are gated by `tools/build_kernel` (`0` undefined symbols, `0 R_RISCV_HI20`):

| Target Architecture | Backend | ELF64 Machine | Final ELF Undef | `.text` | `.rodata` | `.user.text` | `.user.rodata` | Live QEMU `virt` Interactive Shell + 5/5 Audit |
|---|---|---|---:|---:|---:|---:|---:|---|
| **RISC-V 64** (`riscv64-freestanding`) | **Kova (Zero LLVM)** | `EM_RISCV (243)` | **0** | 41,722 B | 1,952 B | 10,392 B | 2,184 B | **PASS 8/8 + 13 cmds + 5/5 audit in 69 ms** (`satp=0x8000000000080011`) |
| **AArch64** (`aarch64-freestanding`) | **Kova (Zero LLVM)** | `EM_AARCH64 (183)` | **0** | 33,300 B | 1,952 B | 9,328 B | 2,184 B | **PASS 8/8 + 13 cmds + 5/5 audit in 69 ms** (`SCTLR_EL1=0xc5183d`) |
| **RISC-V 64** (`riscv64-freestanding`) | LLVM (`-O2`) | `EM_RISCV (243)` | **0** | 33,972 B | 1,952 B | 7,806 B | 1,970 B | **PASS 8/8 + 13 cmds + 5/5 audit in 80 ms** (`0 R_RISCV_HI20`) |
| **AArch64** (`aarch64-freestanding`) | LLVM (`-O2`) | `EM_AARCH64 (183)` | **0** | 17,700 B | 1,809 B | 11,388 B | 2,077 B | **PASS 8/8 + 13 cmds + 5/5 audit in 76 ms** |

### Actual Captured Zero-LLVM Kova Interactive Shell Transcripts

**RISC-V 64 Kova — Zero LLVM (`qemu-system-riscv64 -machine virt -bios none -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=riscv64 cpu=0x0000000000000000 dtb=0x0000000087e00000 info=0x0000000080019000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 4 KiB static .bss)
[KEEL] PASS m1_mmu_live ctrl=0x8000000000080011
[KSH] Keel M2 interactive shell online in hardware U-mode/EL0 (tid=1, 0 heap)
keel> uname
Keel OS M2 (riscv64 Sv39 U-mode) Zero-Heap Verified Microkernel
keel> ps
tid=1 ksh [U/EL0] state=Ready prio=8 asid=1
tid=2 ipc-echo [U/EL0] state=Ready prio=5 asid=2
keel> mem
mem: total=256 used=3 free=253 invariant=OK
keel> ls
/etc/motd
/etc/version
/proc/proofs
/proc/cve_shield
keel> cat /proc/proofs
Tier-1 L0/L1-SMT: 0 Unknown (--strict-overflow) | Native Pins: 36/36
Tier-2 ModelCheck: 14/14 exhaustive BFS (7 safety + 7 fault-injected)
Tier-3 Direct Lean 4 v4.36.0: 94/94 theorems, 0 sorryAx, 0 custom axioms
keel> cat /etc/../kernel
[ksh] cat error: InvalidPath (traversal rejected)
keel> ipc
[IPC] PASS 4-reg zero-copy roundtrip badge=0x1337
keel> audit
[AUDIT] 1/5 PASS cap_escalation -> PermDenied
[AUDIT] 2/5 PASS kernel_ptr_forgery -> BadUserPtr
[AUDIT] 3/5 PASS path_traversal -> InvalidPath
[AUDIT] 4/5 PASS oob_buffer_slice -> BadUserPtr
[AUDIT] 5/5 PASS unauth_halt -> PermDenied
[AUDIT] 5/5 hostile probes blocked by formally verified kernel invariants
keel> halt
[KSH] halting cleanly via CAP_POWER (SYS_HALT)
[KEEL] PASS m2_umode_shell syscalls=0x00000000000000e2 cap_denies=0x0000000000000002 bad_ptrs=0x0000000000000002 bad_paths=0x0000000000000002
[KEEL] ALL_PASS tests=8/8 arch_id=0x00000000000000f3
```

**AArch64 Kova — Zero LLVM (`qemu-system-aarch64 -machine virt -cpu cortex-a72 -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=aarch64 cpu=0x0000000000000000 dtb=0x0000000000000000 info=0x0000000040097000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
...
[KEEL] PASS m1_mmu_live ctrl=0x0000000000c5183d
[KSH] Keel M2 interactive shell online in hardware U-mode/EL0 (tid=1, 0 heap)
keel> uname
Keel OS M2 (aarch64 EL1-Stage1 EL0) Zero-Heap Verified Microkernel
...
keel> audit
[AUDIT] 1/5 PASS cap_escalation -> PermDenied
[AUDIT] 2/5 PASS kernel_ptr_forgery -> BadUserPtr
[AUDIT] 3/5 PASS path_traversal -> InvalidPath
[AUDIT] 4/5 PASS oob_buffer_slice -> BadUserPtr
[AUDIT] 5/5 PASS unauth_halt -> PermDenied
[AUDIT] 5/5 hostile probes blocked by formally verified kernel invariants
keel> halt
[KSH] halting cleanly via CAP_POWER (SYS_HALT)
[KEEL] PASS m2_umode_shell syscalls=0x00000000000000e2 cap_denies=0x0000000000000002 bad_ptrs=0x0000000000000002 bad_paths=0x0000000000000002
[KEEL] ALL_PASS tests=8/8 arch_id=0x00000000000000b7
```

---

## 3-Tier Formal Verification Stack (Strict `D-53` Per-Layer Reporting)

Per Taut `D-53`, Keel reports each verification tier and trust boundary independently and **never sums heterogeneous proof layers**:

| Tier | Engine / Artifact | Verified Results | Trust Boundary / Audit |
|---|---|---:|---|
| **Tier 1 (Kernel L0-Fast)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **1,509** obligations (0 Unknown) | Zero-dep abstract interpretation & interval/range kernel |
| **Tier 1 (Kernel L1-SMT / QF_BV)** | `taut check kernel/boot.taut --strict-overflow` (Z3) | **68** obligations (0 Unknown) | Exact 64-bit `QF_BV` bitvector (incl. `: N` bitfield `.raw()`) + LIA |
| **Tier 1 (User Shell L0 + L1)** | `taut check user/ksh.taut --strict-overflow` (`rv64` & `a64`) | **276** L0-fast + **21** L1-Z3 (0 Unknown) | Independent `@mem.no_heap` freestanding U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --self-test` (`verify/pins.txt`) | **36/36** pinned fns (0 drifted) | Canonical lexer-token SHA-256; 1-token tamper fails closed |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check.taut` | **7** safety + **7** fault-injected negative controls (**14/14 PASS**) | Exhaustive BFS: CSpace, Frame, IPC (`deadlock_free`), MMU W^X, Syscall Cap-Gate, RamFS CWE-22, Shell/Power Isolation |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`TautSpecDefs.olean` + `proofs/lean4/KeelMetatheory.lean`) | **26** auto-discharged + **68** `KeelMetatheory` theorems (**94/94 CLEAN**) | Live Lean 4 `v4.36.0`; `0 sorryAx`, `0 admit`, `0 native_decide`, `#print axioms` allowlist `{propext, Classical.choice, Quot.sound}` only |
| **Dynamic Tests & Coverage** | `taut test tests/kernel_test.taut` (Kova + LLVM) & `taut coverage` | **10/10** tests (`allocs=0, live=0`), **143/143 (100%)** hand-written kernel fns (**94.7%** incl. 8 pruned enum derives), **82.5%** lines, **0** Unknown, **0** untested `unsafe` | Real production `kernel/*.taut` executed on host & QEMU |

---

## Quickstart (One-Command Boot — Zero Python!)

Prerequisites: `taut`, `kova`, `clang` + `ld.lld`, `qemu-system-riscv64` / `qemu-system-aarch64`, and (for Tier 3) `lean` (`v4.36.0`).

### One-Command Build + Live QEMU Boot (From a Fresh Checkout)
`tools/boot_qemu/main.taut` automatically builds missing ELF64 kernel + shell images on first run (pass `KEEL_BUILD=1` or `--build` to force a rebuild):

```bash
# Auto-build & boot BOTH RISC-V 64 (Sv39 U-mode) + AArch64 (EL1-Stage1 EL0) via Zero-LLVM Kova
# Runs all 8 boot self-tests + 13 interactive `ksh` commands + 5/5 live exploit-rejection `audit`!
taut run tools/boot_qemu/main.taut

# Single architecture (RISC-V 64 or AArch64):
KEEL_ARCH=riscv64 taut run tools/boot_qemu/main.taut

# Live interactive TTY shell — type `help`, `ls`, `cat /proc/proofs`, `audit`, `halt` at `keel> `:
KEEL_ARCH=riscv64 KEEL_INTERACTIVE=1 taut run tools/boot_qemu/main.taut
KEEL_ARCH=aarch64 KEEL_INTERACTIVE=1 taut run tools/boot_qemu/main.taut
```

### Full 3-Tier Formal Verification & Prebuilt Native Tools
```bash
# 1. Compile all 4 Pure-Taut CLI tools (Zero-LLVM Kova, 0 Python)
mkdir -p build/tools \
  && taut build tools/build_kernel/main.taut --opt O2 -o build/tools/build_kernel \
  && taut build tools/boot_qemu/main.taut    --opt O2 -o build/tools/boot_qemu \
  && taut build tools/verify_lean4/main.taut --opt O2 -o build/tools/verify_lean4 \
  && taut build tools/check_pins/main.taut   --opt O2 -o build/tools/check_pins

# 2. Verify all 3 formal tiers (L0/L1 strict-overflow, 14/14 modelcheck, 94/94 Lean 4, 36/36 pins)
taut check kernel/boot.taut --strict-overflow --target riscv64-freestanding \
  && taut check user/ksh.taut --strict-overflow --target riscv64-freestanding \
  && taut modelcheck verify/model_check.taut \
  && ./build/tools/verify_lean4 \
  && ./build/tools/check_pins --self-test

# 3. Direct CLI flags on prebuilt binaries (including `--build` and `--interactive`):
./build/tools/boot_qemu --arch riscv64 --backend kova --build
./build/tools/boot_qemu --arch riscv64 --backend kova --interactive
```

---

## Roadmap
- **M0 (Done)**: Zero-heap capability microkernel core (MMU Sv39/AArch64 W^X, 256-frame bitmap allocator, 64-slot CSpace, 4-register IPC + priority/RR scheduler, MMIO UART `trait Console`), live QEMU boot, `43/43` Lean 4, `6/6` modelcheck, `19/19` pins.
- **M1 (Done)**: Zero-LLVM Kova primary on BOTH RISC-V 64 & AArch64, live 3-level Sv39 & EL1 Stage-1 4 KiB W^X/PXN/UXN MMU activation, real `M->S->U` & `EL1->EL0` ring drop, real `ecall`/`svc #0` syscalls, `67/67` Lean 4, `10/10` modelcheck, `28/28` pins.
- **M2 (Frozen Security-Evaluation Baseline)**: **0 Python files** (100% Pure-Taut tooling under `tools/`), one-command `taut run` auto-build + QEMU boot, UART Rx (NS16550A + PL011), verified `.rodata` RamFS with Lean 4 CWE-22 path-traversal proofs, interactive U-mode/EL0 shell (`user/ksh.taut`) with 11 commands + live 5-probe `audit` exploit-rejection demo, `94/94` Lean 4 theorems, `14/14` modelcheck, `36/36` pins, `docs/WHY_FORMAL_OS.md`. **Feature scope is intentionally frozen at M2** to serve as a minimal, auditable formally verified microkernel baseline without OS feature bloat.

## License
Apache-2.0 — see [LICENSE](LICENSE).
