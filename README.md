# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) tiered capability OS (`keel-core` + `keel-arch` + `keel-mcu32` + `keel-bare` + `keel-micro`) written in Pure Taut — scaling from ultra-tiny 32-bit MCUs (`keel-mcu32` on RISC-V RV32IMAC & ARM Cortex-M4: 3.88–4.25 KB Flash, 2,560 B SRAM, 0 B RamFS, real `@embed(...)` XIP ROMFS) and 64-bit bare-metal flat images (`keel-bare`) up to a full hardware-MMU microkernel (`keel-micro`, interactive `ksh` in `U-mode` / `EL0`, MCS `SchedContext`, zero-copy `SharedRing` SQ/CQ, verified RamFS, and 8/8 exploit-rejection proofs) with a 70/30 formally verified `arch/` layer on live QEMU (`10/10` images, `0` Python/Shell/C files!).**

Keel is the flagship systems-programming proof point of the [Taut](https://github.com/taut-lang/taut) language and [Kova](https://github.com/taut-lang/kova) compiler backend: **Tier-0 shared `core/`** (target-width `USize`/`ISize` nominal `type ... where` addresses & sizes, real `@embed("assets/mcu32_romfs.bin")` static `.rodata` XIP `core/romfs.taut`, optional `core/ramfs.taut`, MCS `SchedContext`, and `SharedRing`) + **70/30 Formal `arch/`** (`70%` Pure-Taut verified ABI layouts, CSR/sysreg/MPU/PMP bitfields, Sv39/AArch64 PTE builders, and trap decoders; `30%` minimal hardware-mandatory `kova as`/MCU `.S` stubs) + **Tier-0.5 32-bit MCU `profiles/mcu32/` (`keel-mcu32`)** + **Tier-1 64-bit no-MMU `profiles/bare/` (`keel-bare`)** + **Tier-2 MMU microkernel `kernel/` (`keel-micro`)** + **Pure-Taut interactive userspace shell (`user/ksh.taut`)** + **Pure-Taut build/QEMU/proof/hygiene tooling (`tools/`, `0 .py/.sh/.c` files!)**, compiled to freestanding ELF32/ELF64 objects with **zero undefined runtime symbols**, **zero kernel heap allocations**, and **three orthogonal formal verification tiers** (L0/L1-SMT + `108/108` strict-wired pins + `34/34` exhaustive `@verify.model_check` + `635/635` audited direct-production Lean 4 theorems covering `224/224` manifest obligations per target with `0` stripped).

> See **[`docs/OS_TIERS.md`](docs/OS_TIERS.md)** for the full tiered static OS architecture (`keel-mcu32` / `keel-bare` / `keel-micro` / future `keel-server`), target-width `USize`/`ISize` memory model, real `@embed(...)` XIP ROMFS, 70/30 formal `arch/` split, and exact measured footprint comparison (`3.88–4.25 KB` Flash & `2.50 KiB` SRAM on `keel-mcu32`, `-99.8%` static RAM vs `keel-micro`), and **[`docs/WHY_FORMAL_OS.md`](docs/WHY_FORMAL_OS.md)** for the CVE-elimination matrix and empirical bug ledger.

---

## Architecture Overview (`v0.4.0` — Tiered OS + 70/30 Formal `arch/`)

```
                     ┌──────────────────────────────────────────────────────────┐
                     │        Unprivileged Userspace (`U-mode` / `EL0`)         │
                     │    user/ksh.taut (891 LOC • @mem.no_heap • 0 allocs)     │
                     │  Interactive shell: help, uname, echo, ps, mem, caps,    │
                     │  ls, cat, ipc, sched, ring, audit (8 live hostile probes)│
                     │  `.user.text` (U+R+X, PXN=1) • `.user.bss` (U+R+W, XN)   │
                     └───────────────────────────┬──────────────────────────────┘
                                                 │ Hardware `ecall` (RV64) / `svc #0` (A64)
                     ┌───────────────────────────▼──────────────────────────────┐
                     │          Keel Microkernel (`S-mode` / `EL1`)             │
                     │   core/ (3,026 LOC) + kernel/ (2,834 LOC) • 0 heap       │
                     ├──────────────────┬───────────────────────────────────────┤
                     │ core/types.taut  │ Target-width USize/ISize nominal types│
                     │   (569 LOC)      │ (PhysAddr/VirtAddr/MmioAddr/ByteLen/  │
                     │                  │ AddrOffset/Ppn/Mcu32Addr) + `@ffi.repr`│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ core/romfs.taut  │ Real `@embed("assets/mcu32_romfs.bin")`│
                     │   (306 LOC)      │ 72 B XIP `.rodata` asset table (0 RAM)│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ core/cap.taut    │ 64-slot CSpace monotonic attenuation, │
                     │ core/sched_ctx   │ MCS SchedContext budgets, zero-copy   │
                     │ core/ring.taut   │ SharedRing SQ/CQ, optional RamFS +    │
                     │ core/ramfs,uart  │ D-76 `impl Console for MmioUart {}`   │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/frame.taut│ 256-frame static bitmap allocator +   │
                     │ kernel/ipc.taut  │ 16-task/16-EP 4-reg zero-copy IPC +   │
                     │ kernel/trap.taut │ 20 capability-gated syscalls + bounds │
                     │ kernel/boot.taut │ 11/11 boot self-tests + `ksh` launch  │
                     └─────────┬────────┴──────────────┬────────────────────────┘
                               │ 70% Verified Pure-Taut `arch/` (2,409 LOC)
                     ┌─────────▼───────────────────────▼────────────────────────┐
                     │ arch/layout.taut  comptime size_of/offset_of ABI checks  │
                     │ arch/riscv64.taut Sv39 PTEs, satp/sstatus/mstatus/scause │
                     │ arch/aarch64.taut Stage-1 PTEs, MAIR/TCR/SCTLR/SPSR/ESR  │
                     │ arch/mcu32.taut   Cortex-M4 MPU RBAR/RASR + RV32 PMP     │
                     │ arch/hal.taut     Verified HAL dispatch & trap decoding  │
                     └─────────┬───────────────────────┬────────────────────────┘
                               │ 30% Minimal `.S` Stubs (1,014 LOC across 4 ISAs)
             ┌─────────────────┴───────────┐ ┌─────────┴───────────────────┐
             │ arch/riscv64/hal.S (316 LOC)│ │ arch/aarch64/hal.S (366 LOC)│
             │ `kova as` -> `riscv64-elf`  │ │ `kova as` -> `aarch64-elf`  │
             │ M->S + Sv39 + `sret`/`ecall`│ │ EL1 Stage-1 + `eret`/`svc`  │
             │ (+ hal_bare 68, rv32 80 LOC)│ │ (+ hal_bare 77, cm4 107 LOC)│
             └─────────────────────────────┘ └─────────────────────────────┘
```

### Pure-Taut Tooling (`tools/`, **0 `.py` / `.sh` / `.c` Files!**)
Every build, ELF32/ELF64 symbol-gate, QEMU harness, Lean 4 axiom auditor, pin verifier, and OOP/architecture hygiene linter is implemented in **100% Pure Taut** (compiled natively with Zero-LLVM Kova, enforced in CI by a fail-closed `0 .py/.sh/.c` policy gate):
- `tools/build_kernel/main.taut` — compiles `profiles/mcu32/boot.taut` (ELF32), `profiles/bare/boot.taut` (ELF64), `kernel/boot.taut` + `user/ksh.taut` (ELF64), parses ELF32/ELF64 `SHT_SYMTAB`, `SHT_RELA`, and `PT_LOAD` segments natively in Pure Taut (`0` forbidden undefined symbols, `0 R_RISCV_HI20`, fail-closed `0 B` RamFS + `Flash <= 6,144 B` + `SRAM <= 4,096 B` + atomic temp-file publish), assembles 64-bit HALs via Zero-LLVM `kova as` and 32-bit MCU HALs via `clang`, links with `ld.lld`, and includes a fail-closed `--self-test` regression suite.
- `tools/boot_qemu/main.taut` — launches QEMU across all 10 ELF32/ELF64 images with exact ordered line-by-line MCU32 transcript validation (`--self-test`), automated interactive UART shell verification (`help`, `uname`, `echo`, `ps`, `mem`, `caps`, `ls`, `cat`, `ipc`, `sched`, `ring`, `audit`, `halt`), OR `--interactive` live TTY pass-through so you can type commands directly at `keel> `!
- `tools/verify_lean4/main.taut` — runs `--export-lean4` for BOTH `riscv64-freestanding` and `aarch64-freestanding`, reconciles 1-to-1 against `lean4_manifest.json` (`224/224` obligations per target, `0` stripped!), preserves every deferred obligation verbatim as `taut_obl_prop_*`, machine-checks BOTH RV64 and AArch64 exact-type discharges (`127` RV64 + `127` AArch64) in `AxiomAudit.lean`, verifies zero drift against committed `proofs/lean4/TautSpecDefs{,A64}.lean` and `/proc/proofs`, runs `lake build` + `lake setup-file`, rejects `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`/`Lean.trustCompiler`/`Lean.ofReduceBool`, writes `build/lean4_receipt.json`, and enforces exact unique `#print axioms` bijection across all **635** audited theorems (`97` RV64 + `97` AArch64 + `441` `KeelMetatheory` = `635`).
- `tools/check_pins/main.taut` — wraps `taut verify-proofs --pins verify/pins.txt --strict-wired` (`108/108` wired pins, `0` unwired!) + `34/34` exact `@verify.model_check` bijection & execution + strict `D-53` receipt check + fail-closed `--self-test` tamper verification.
- `tools/lint_hygiene/main.taut` — Pure-Taut ecosystem hygiene CI gate enforcing: `0 .py/.sh/.c` files, `0` deprecated syntax (`@distinct`, infix `as`, prefix `await`), `0` deprecated compiler flags, `0` OOP procedural mirrors & D-76 `impl Trait for Type {}` markers, `arch/` 70/30 formal ratio (`>= 65%` Pure Taut), target-width `USize`/`ISize` types, real `@embed("assets/mcu32_romfs.bin")` byte-for-byte sync with Lean 4 `romfs_embedded_bytes`, and converged `taut-kit` SHA pinning.

---

## Live Bare-Metal QEMU Boot & ELF32/ELF64 Metrics (`keel-mcu32` vs `keel-bare` vs `keel-micro`)

All freestanding objects and final linked ELF32/ELF64 images are gated by `tools/build_kernel` (`0` undefined symbols, `0 R_RISCV_HI20` on RV64, `0 B` RamFS + `Flash <= 6 KB` + `SRAM <= 4 KiB` on `keel-mcu32`):

| Target Architecture | Backend | Profile | Final ELF Undef | `.text` | `.rodata` | `.user.text` | `.user.rodata` | `.bss` (+ `.user.bss`) | Live QEMU Verification |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| **ARM Cortex-M4 (`thumbv7em`)** | LLVM `-Oz` | **`keel-mcu32`** | **0** | **3,550 B** | **424 B** | **0 B** | **0 B** | **2,560 B (2.50 KiB)** | **PASS 4/4** (`mps2-an386`, Flash `3.88 KB`, `ramfs=0B`, `[KEEL-MCU32] ALL_PASS`) |
| **RISC-V 32 (`rv32imac`)** | LLVM `-Oz` | **`keel-mcu32`** | **0** | **3,924 B** | **424 B** | **0 B** | **0 B** | **2,560 B (2.50 KiB)** | **PASS 4/4** (`virt`, Flash `4.25 KB`, `ramfs=0B`, `[KEEL-MCU32] ALL_PASS`) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **0** | **29,782 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`mmu=off`, `hal_imports=0`, `[KEEL-BARE] ALL_PASS`) |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **0** | **25,284 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`mmu=off`, `hal_imports=0`, `[KEEL-BARE] ALL_PASS`) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | **0** | 84,854 B | 2,806 B | 12,596 B | 3,200 B | 126,976 B (+24,576 B) | **PASS 11/11 + HAL ABI + 15 cmds + 8/8 audit** (`satp=0x800000000008001c`) |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | **0** | 65,540 B | 2,806 B | 11,232 B | 3,200 B | 126,976 B (+24,576 B) | **PASS 11/11 + AAPCS64 d8-d15 ABI + 15 cmds + 8/8 audit** (`SCTLR_EL1=0xcd183d`) |
| **RISC-V 64** | LLVM (`-O2`, `kova as`) | **`keel-bare`** | **0** | **16,372 B** | **830 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`0 R_RISCV_HI20`, `[KEEL-BARE] ALL_PASS`) |
| **AArch64** | LLVM (`-O2`, `kova as`) | **`keel-bare`** | **0** | **14,440 B** | **816 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`[KEEL-BARE] ALL_PASS`) |
| **RISC-V 64** | LLVM (`-O2`, `kova as`) | `keel-micro` | **0** | 58,774 B | 3,227 B | 12,848 B | 2,872 B | 126,976 B (+24,576 B) | **PASS 11/11 + HAL ABI + 15 cmds + 8/8 audit** (`0 R_RISCV_HI20`) |
| **AArch64** | LLVM (`-O2`, `kova as`) | `keel-micro` | **0** | 30,272 B | 2,625 B | 14,536 B | 2,925 B | 126,976 B (+24,576 B) | **PASS 11/11 + AAPCS64 d8-d15 ABI + 15 cmds + 8/8 audit** |

### Actual Captured Live `keel-mcu32` 32-Bit MCU QEMU Transcripts

**ARM Cortex-M4 (`qemu-system-arm -machine mps2-an386 -nographic -semihosting-config enable=on,target=native`, Flash `3,976 B`, SRAM `2,560 B`)**:
```text
[KEEL-MCU32] BOOT profile=mcu32 arch=armv7em sram=2560B ramfs=0B arena=0x20000000
[KEEL-MCU32] PASS romfs xip=Keel MCU32 XIP cfg=sram=2560B;ramfs=0B crc=0x258abad9
[KEEL-MCU32] PASS sched_ctx (32b compact MCS)
[KEEL-MCU32] PASS ring (32b wrap 0xFFFFFFFC->0x0000000C)
[KEEL-MCU32] PASS cap (32b mono attenuate)
[KEEL-MCU32] ALL_PASS tests=4/4 arch_id=0x00000002
```

**RISC-V 32-bit RV32IMAC (`qemu-system-riscv32 -machine virt -bios none -nographic -m 4M`, Flash `4,348 B`, SRAM `2,560 B`)**:
```text
[KEEL-MCU32] BOOT profile=mcu32 arch=riscv32 sram=2560B ramfs=0B arena=0x80010000
[KEEL-MCU32] PASS romfs xip=Keel MCU32 XIP cfg=sram=2560B;ramfs=0B crc=0x258abad9
[KEEL-MCU32] PASS sched_ctx (32b compact MCS)
[KEEL-MCU32] PASS ring (32b wrap 0xFFFFFFFC->0x0000000C)
[KEEL-MCU32] PASS cap (32b mono attenuate)
[KEEL-MCU32] ALL_PASS tests=4/4 arch_id=0x00000001
```

### Actual Captured Zero-LLVM Kova Interactive Shell Transcripts

**RISC-V 64 Kova — Zero LLVM (`qemu-system-riscv64 -machine virt -bios none -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=riscv64 cpu=0x0000000000000000 dtb=0x0000000087e00000 info=0x0000000080024000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS arch_formal (70/30 ABI layouts + CSR/sysreg/MPU/PMP + trap decode)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 8 KiB static .bss)
[KEEL] PASS sched_ctx (MCS budget<=period + BudgetExhausted + monotonic attenuation)
[KEEL] PASS shared_ring (zero-copy SharedRing wrap-safe SPSC/MPSC + SQ->CQ)
[KEEL] PASS m1_mmu_live ctrl=0x800000000008001c
[KEEL] PASS hal_callee_saved_abi (AAPCS64 d8-d15 / RV64 s2-s11 preserved across EL0/U-mode)
[KEEL] PASS sys_exit_no_halt (tid=3 Dead via SYS_EXIT, machine UP)
[KSH] Keel M2 interactive shell online in hardware U-mode/EL0 (tid=1, 0 heap)
keel> uname
Keel OS M2 (riscv64 Sv39 U-mode) Zero-Heap Verified Microkernel
keel> ps
tid=1 ksh [U/EL0] state=Ready prio=8 asid=1
tid=2 ipc-echo [U/EL0] state=Ready prio=5 asid=2
tid=3 exit-probe [U/EL0] state=Dead prio=4 asid=3
keel> mem
mem: total=256 used=3 free=253 invariant=OK
keel> ls
/etc/motd
/etc/version
/proc/proofs
/proc/cve_shield
keel> cat /proc/proofs
Tier-1 L0/L1-SMT: 0 Unknown (default checked overflow) | Native Pins: 108/108
Tier-2 ModelCheck: 34/34 exhaustive BFS (17 safety + 17 fault-injected)
Tier-3 Direct Lean 4 v4.36.0: 224/224 obls/target (0 stripped), 97 RV64 + 97 A64 + 441 metatheory = 635 clean
keel> cat /etc/../kernel
[ksh] cat error: InvalidPath (traversal rejected)
keel> ipc
[IPC] PASS 4-reg zero-copy roundtrip badge=0x1337
keel> sched
sched ctx=1 ksh budget=100 period=1000 consumed=10 refills=0
sched ctx=2 ipc-echo budget=50 period=1000 consumed=0 refills=0
sched ctx=3 exit-probe budget=25 period=1000 consumed=0 refills=0
keel> ring
[RING] PASS zero-copy SQ->CQ roundtrip tag=0x4b33 res=0x486e sq=1/1 cq=1/1
keel> audit
[AUDIT] 1/8 PASS cap_escalation -> PermDenied
[AUDIT] 2/8 PASS kernel_ptr_forgery -> BadUserPtr
[AUDIT] 3/8 PASS path_traversal -> InvalidPath
[AUDIT] 4/8 PASS oob_buffer_slice -> BadUserPtr
[AUDIT] 5/8 PASS unauth_halt -> PermDenied
[AUDIT] 6/8 PASS unauth_introspect -> PermDenied
[AUDIT] 7/8 PASS cross_task_cspace -> PermDenied
[AUDIT] 8/8 PASS sys_exit_no_halt -> TaskDeadOnly
[AUDIT] 8/8 hostile probes blocked by formally verified kernel invariants
keel> halt
[KSH] halting cleanly via CAP_POWER (SYS_HALT)
[KEEL] PASS m2_umode_shell syscalls=0x000000000000014e cap_denies=0x0000000000000006 bad_ptrs=0x0000000000000002 bad_paths=0x0000000000000003
[KEEL] ALL_PASS tests=11/11 arch_id=0x00000000000000f3
```

**AArch64 Kova — Zero LLVM (`qemu-system-aarch64 -machine virt -cpu cortex-a72 -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=aarch64 cpu=0x0000000000000000 dtb=0x0000000000000000 info=0x000000004009f000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS arch_formal (70/30 ABI layouts + CSR/sysreg/MPU/PMP + trap decode)
...
[KEEL] PASS m1_mmu_live ctrl=0x0000000000cd183d
[KSH] Keel M2 interactive shell online in hardware U-mode/EL0 (tid=1, 0 heap)
keel> uname
Keel OS M2 (aarch64 EL1-Stage1 EL0) Zero-Heap Verified Microkernel
...
keel> audit
[AUDIT] 1/8 PASS cap_escalation -> PermDenied
[AUDIT] 2/8 PASS kernel_ptr_forgery -> BadUserPtr
[AUDIT] 3/8 PASS path_traversal -> InvalidPath
[AUDIT] 4/8 PASS oob_buffer_slice -> BadUserPtr
[AUDIT] 5/8 PASS unauth_halt -> PermDenied
[AUDIT] 6/8 PASS unauth_introspect -> PermDenied
[AUDIT] 7/8 PASS cross_task_cspace -> PermDenied
[AUDIT] 8/8 PASS sys_exit_no_halt -> TaskDeadOnly
[AUDIT] 8/8 hostile probes blocked by formally verified kernel invariants
keel> halt
[KSH] halting cleanly via CAP_POWER (SYS_HALT)
[KEEL] PASS m2_umode_shell syscalls=0x000000000000014e cap_denies=0x0000000000000006 bad_ptrs=0x0000000000000002 bad_paths=0x0000000000000003
[KEEL] ALL_PASS tests=11/11 arch_id=0x00000000000000b7
```

---

## 3-Tier Formal Verification Stack (Strict `D-53` Per-Layer Reporting)

Per Taut `D-53`, Keel reports each verification tier and trust boundary independently and **never sums heterogeneous proof layers**:

| Tier | Engine / Artifact | Verified Results | Trust Boundary / Audit |
|---|---|---:|---|
| **Tier 1 (`keel-mcu32` L0 + L1)** | `taut check --warn-redundant-checks profiles/mcu32/boot.taut` (`rv32` & `thumbv7em`) | **1,940–1,955** L0-fast + **117** L1-Z3 (`0 Unknown`, `0` warnings) | Zero-RamFS `@embed(...)` Flash XIP ROMFS + compact 32b MCS/Ring/Cap |
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check --warn-redundant-checks profiles/bare/boot.taut` (`rv64` & `a64`) | **1,222** L0-fast + **48** L1-Z3 (`0 Unknown`, `0` warnings) | Tier-0 `core/` + Tier-1 flat no-MMU profile |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check --warn-redundant-checks kernel/boot.taut` (`rv64` & `a64`) | **2,964–2,966** L0-fast + **153** L1-Z3 (`0 Unknown`, `0` warnings) | Exact 64-bit `QF_BV` bitvector + LIA across `core/` + 70/30 `arch/` + `kernel/` |
| **Tier 1 (User Shell L0 + L1)** | `taut check --warn-redundant-checks user/ksh.taut` (`rv64` & `a64`) | **350** L0-fast + **13** L1-Z3 (`0 Unknown`, `0` warnings) | Independent `@mem.no_heap` freestanding U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --min-pins 108 --self-test` (`verify/pins.txt`) | **108/108** strict-wired pinned fns (`0` drifted, `0` unwired, 100% inventory) | Canonical lexer-token SHA-256; `--strict-wired` reachability + 1-token tamper & `/proc/proofs` drift fail closed |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3,_m4}.taut` | **17** safety + **17** fault-injected negative controls (**34/34 PASS**) | Exhaustive BFS sharing production `core/` + `arch/` + `kernel/` (CSpace, Frame, IPC, MMU W^X, Syscall Cap-Gate, RamFS CWE-22, Shell/Power Isolation, CSpace Owner Scoping, MCS `SchedContext`, Zero-Copy `SharedRing` 32-bit rollover/MPSC, Torn-Snapshot Stability, `@linear` Reservation Retry, R4 Atomic CAS Linearizability, Full 72-Byte `@embed` XIP ROMFS Bounds/Checksum, Flash XIP Zero-SRAM-Write Isolation, and Formal `arch/` CSR/Sysreg/MPU/PMP Privilege & W^X Safety) |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`TautSpecDefs{,A64}.olean` + `proofs/lean4/KeelMetatheory.lean`) | **224/224** manifest obls/target (**97** auto + **127** exact-type discharges/target, **0 stripped**); **635/635** unique audited theorems (**97** RV64 + **97** A64 + **441** `KeelMetatheory`) | Live Lean 4 `v4.36.0` + `lake build`/`lake setup-file` + `build/lean4_receipt.json`; `0 sorryAx`, `0 admit`, `0 native_decide`, `0 trustCompiler`, exact unique `#print axioms` allowlist `{propext, Classical.choice, Quot.sound}` only |
| **Dynamic Tests & Coverage** | `taut test tests/{kernel,tiered_os,mcu32}_test.taut` (Kova + LLVM) | **27/27** tests (`live=0`, Kova 27/27 `allocs=0`), **0** Unknown | Real production `core/`, `arch/`, `kernel/`, `profiles/bare/`, and `profiles/mcu32/` executed on host & **10/10** live QEMU images |

---

## Quickstart (One-Command Boot — Zero Python!)

Prerequisites:
- **64-bit profiles (`keel-bare` / `keel-micro` via Zero-LLVM Kova — zero `clang` required!)**: `taut`, `kova` (incl. built-in `kova as`), `ld.lld`, `qemu-system-riscv64` / `qemu-system-aarch64`.
- **32-bit MCU profile (`keel-mcu32`)**: `clang`, `ld.lld` (LLVM cross-assembler & linker for `riscv32-unknown-none-elf` and `thumbv7em-none-eabi`), `qemu-system-riscv32`, `qemu-system-arm`.
- **Tier-3 Lean 4 verification**: `lean` & `lake` (`v4.36.0`).

### One-Command Build + Live QEMU Boot (From a Fresh Checkout)
`tools/boot_qemu/main.taut` automatically builds missing ELF64 kernel + shell images on first run (pass `KEEL_BUILD=1` or `--build` to force a rebuild):

```bash
# Auto-build & boot BOTH RISC-V 64 (Sv39 U-mode) + AArch64 (EL1-Stage1 EL0) via Zero-LLVM Kova (`kova as`, 0 clang!)
# Runs all 11 boot self-tests + 15 interactive `ksh` commands + 8/8 live exploit-rejection `audit`!
taut run tools/boot_qemu/main.taut

# Single architecture (RISC-V 64 or AArch64):
KEEL_ARCH=riscv64 taut run tools/boot_qemu/main.taut

# Live interactive TTY shell — type `help`, `ls`, `cat /proc/proofs`, `audit`, `halt` at `keel> `:
KEEL_ARCH=riscv64 KEEL_INTERACTIVE=1 taut run tools/boot_qemu/main.taut
KEEL_ARCH=aarch64 KEEL_INTERACTIVE=1 taut run tools/boot_qemu/main.taut
```

### Full 3-Tier Formal Verification & Prebuilt Native Tools
```bash
# 1. Compile all 5 Pure-Taut CLI tools (Zero-LLVM Kova, 0 Python)
mkdir -p build/tools \
  && taut build tools/build_kernel/main.taut --opt O2 -o build/tools/build_kernel \
  && taut build tools/boot_qemu/main.taut    --opt O2 -o build/tools/boot_qemu \
  && taut build tools/verify_lean4/main.taut --opt O2 -o build/tools/verify_lean4 \
  && taut build tools/check_pins/main.taut   --opt O2 -o build/tools/check_pins \
  && taut build tools/lint_hygiene/main.taut --opt O2 -o build/tools/lint_hygiene

# 2. Verify hygiene, formatting & all 3 formal tiers (L0/L1, 34/34 modelcheck, 635/635 Lean 4 [224/224 obls/target, 0 stripped], 108/108 pins)
./build/tools/lint_hygiene \
  && taut fmt --check . \
  && taut check --warn-redundant-checks profiles/mcu32/boot.taut --target riscv32-unknown-none-elf \
  && taut check --warn-redundant-checks profiles/mcu32/boot.taut --target thumbv7em-none-eabi \
  && taut check --warn-redundant-checks kernel/boot.taut --target riscv64-freestanding \
  && taut check --warn-redundant-checks user/ksh.taut --target riscv64-freestanding \
  && taut modelcheck verify/model_check_m4.taut \
  && ./build/tools/verify_lean4 \
  && ./build/tools/check_pins --min-pins 108 --self-test \
  && ./build/tools/build_kernel --self-test \
  && ./build/tools/boot_qemu --self-test

# 3. Direct CLI flags on prebuilt binaries (including `keel-mcu32`, `--build`, and `--interactive`):
./build/tools/boot_qemu --profile mcu32 --arch all --build
./build/tools/boot_qemu --arch riscv64 --backend kova --build
./build/tools/boot_qemu --arch riscv64 --backend kova --interactive
```

---

## Roadmap
- **M0 (Done)**: Zero-heap capability microkernel core (MMU Sv39/AArch64 W^X, 256-frame bitmap allocator, 64-slot CSpace, 4-register IPC + priority/RR scheduler, MMIO UART `trait Console`), live QEMU boot, `43/43` Lean 4, `6/6` modelcheck, `19/19` pins.
- **M1 (Done)**: Zero-LLVM Kova primary on BOTH RISC-V 64 & AArch64, live 3-level Sv39 & EL1 Stage-1 4 KiB W^X/PXN/UXN MMU activation, real `M->S->U` & `EL1->EL0` ring drop, real `ecall`/`svc #0` syscalls, `67/67` Lean 4, `10/10` modelcheck, `28/28` pins.
- **M2 (Done)**: **0 Python files / 0 Clang dependency** (100% Pure-Taut tooling under `tools/` + `kova as` HAL assembler), one-command `taut run` auto-build + QEMU boot, UART Rx (NS16550A + PL011), verified `.rodata` RamFS with Lean 4 CWE-22 path-traversal proofs, interactive U-mode/EL0 shell (`user/ksh.taut`) with live 8-probe `audit`, `docs/WHY_FORMAL_OS.md`.
- **M3 Minimal Slice (Done)**: 3-tier static OS architecture ([`docs/OS_TIERS.md`](docs/OS_TIERS.md)) factoring Tier-0 `@mem.no_heap` `keel-core` (`core/`), Tier-1 no-MMU flat-physical `keel-bare` (`profiles/bare/` + `arch/*/hal_bare.S`), and Tier-2 `keel-micro` extended with MCS `SchedContext` time-budget capability attenuation and zero-copy `SharedRing` SQ/CQ 32-bit rollover channels.
- **M4 Low-End 32-Bit MCU Profile & Ecosystem Convergence `v0.4.0` (Done)**:
  - **Upgrade #1 — True Target-Width `USize`/`ISize`**: All pointer-width addresses & byte sizes in `core/types.taut` (`PhysAddr`, `VirtAddr`, `MmioAddr`, `Mcu32Addr`, `ByteLen`, `AddrOffset`, `Ppn`, `Mcu32Ppn`, `BootInfoPtr`, `TrapFramePtr`, `MmioUart`) use target-width `USize`/`ISize` (`32-bit` on RV32/Cortex-M4, `64-bit` on RV64/AArch64), keeping `UInt64` strictly for genuinely 64-bit architectural registers/PTEs/CSRs/timers/IPC words.
  - **Upgrade #2 — Real `@embed(...)` XIP ROMFS**: `core/romfs.taut` embeds `core/assets/mcu32_romfs.bin` (`72 B`) directly into static `.rodata` via real `@embed("assets/mcu32_romfs.bin")` with `0 B` SRAM, `0 B` RamFS, `3,976 B` Flash on ARM Cortex-M4, `4,348 B` Flash on RISC-V RV32IMAC, `2,560 B` total SRAM, and byte-for-byte Lean 4 correspondence enforced by `tools/lint_hygiene`.
  - **Upgrade #3 — 70/30 Formal `arch/` Architecture**: Lifted ABI layout `comptime size_of`/`offset_of` proofs, Sv39/AArch64 PTE builders, RV64/AArch64 CSR/sysreg bitfields, Cortex-M4 MPU & RV32 PMP bitfields, and trap decoding into formally verified Pure-Taut `arch/{layout,riscv64,aarch64,mcu32,hal}.taut` (`70%` Pure-Taut LOC), shrinking `arch/*/*.S` strictly to minimal hardware-mandatory stubs (`30%` LOC) assembled via Zero-Clang `kova as` (64-bit) / `clang` (32-bit).
  - **Full `D-54`/`D-76` & OOP Convergence + Phase 3D Concrete-Memory & Sealed `@linear` Refinement**: Nominal `type`/`alias`, chained `.as(T)`/`.wrapping_as(T)`, D-76 `impl Trait for Type {}`, OOP `impl Type` constructors/methods, Pure-Taut `tools/lint_hygiene` CI gate, `FrameAllocator` & `SharedRing` R1–R4 concrete-memory Lean 4 refinement + 0-byte sealed `@linear` MPSC reservation typestate (`E0821` + `E0440` + `pub(pkg)` anti-forgery), **10/10** live QEMU boots, **27/27** unit tests, **108/108** strict-wired pins, **34/34** model checks, and **635/635** audited direct-production Lean 4 theorems (`224/224` obls/target, `0` stripped).

## License
Apache-2.0 — see [LICENSE](LICENSE).
