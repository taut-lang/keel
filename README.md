# Keel

**A formally verified, zero-kernel-heap (`@mem.no_heap`) tiered capability OS (`keel-core` + `keel-mcu32` + `keel-bare` + `keel-micro`) written in Pure Taut — scaling from ultra-tiny 32-bit MCUs (`keel-mcu32` on RISC-V RV32IMAC & ARM Cortex-M4: 4.57–5.35 KB Flash, 2,560 B SRAM, 0 B RamFS) and 64-bit bare-metal flat images (`keel-bare`) up to a full hardware-MMU microkernel (`keel-micro`, interactive `ksh` in `U-mode` / `EL0`, MCS `SchedContext`, zero-copy `SharedRing` SQ/CQ, verified RamFS, and 8/8 exploit-rejection proofs) on live QEMU (`10/10` images, `0` Python/Shell/C files!).**

Keel is the flagship systems-programming proof point of the [Taut](https://github.com/taut-lang/taut) language and [Kova](https://github.com/taut-lang/kova) compiler backend: **Tier-0 shared `core/`** (including bounded `@distinct ... where` types, static `.rodata` XIP `core/romfs.taut`, optional `core/ramfs.taut`, MCS `SchedContext`, and `SharedRing`) + **Tier-0.5 32-bit MCU `profiles/mcu32/` (`keel-mcu32`)** + **Tier-1 64-bit no-MMU `profiles/bare/` (`keel-bare`)** + **Tier-2 MMU microkernel `kernel/` (`keel-micro`)** + **Pure-Taut interactive userspace shell (`user/ksh.taut`)** + **Pure-Taut build/QEMU/proof tooling (`tools/`, `0 .py/.sh/.c` files!)**, compiled to freestanding ELF32/ELF64 objects with **zero undefined runtime symbols**, **zero kernel heap allocations**, and **three orthogonal formal verification tiers** (L0/L1-SMT + `77/77` wired pins + `28/28` exhaustive `@verify.model_check` + `343/343` audited direct-production Lean 4 theorems covering `107/107` manifest obligations per target with `0` stripped).

> See **[`docs/OS_TIERS.md`](docs/OS_TIERS.md)** for the full tiered static OS architecture (`keel-mcu32` / `keel-bare` / `keel-micro` / future `keel-server`), privilege-level mapping, and exact measured footprint comparison (`4.57–5.35 KB` Flash & `2.50 KiB` SRAM on `keel-mcu32`, `-99.8%` static RAM vs `keel-micro`), and **[`docs/WHY_FORMAL_OS.md`](docs/WHY_FORMAL_OS.md)** for the CVE-elimination matrix and empirical bug ledger.

---

## Architecture Overview (M2)

```
                     ┌──────────────────────────────────────────────────────────┐
                     │        Unprivileged Userspace (`U-mode` / `EL0`)         │
                     │    user/ksh.taut (763 LOC • @mem.no_heap • 0 allocs)     │
                     │  Interactive shell: help, uname, echo, ps, mem, caps,    │
                     │  ls, cat, ipc, audit (8 live hostile probes!), halt/exit │
                     │  `.user.text` (U+R+X, PXN=1) • `.user.bss` (U+R+W, XN)   │
                     └───────────────────────────┬──────────────────────────────┘
                                                 │ Hardware `ecall` (RV64) / `svc #0` (A64)
                     ┌───────────────────────────▼──────────────────────────────┐
                     │          Keel Microkernel (`S-mode` / `EL1`)             │
                     │       4,777 LOC • @mem.no_heap • 0 heap allocs           │
                     ├──────────────────┬───────────────────────────────────────┤
                     │ kernel/types.taut│ @distinct PhysAddr/Ppn/VirtAddr/Asid/ │
                     │   (286 LOC)      │ CapId, native D-60 `@ffi.repr` enums, │
                     │                  │ BootInfo (24w) + TrapFrame (10w)      │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/mmu.taut  │ 3-level 4 KiB Sv39 & EL1 Stage-1 PTEs,│
                     │   (747 LOC)      │ `: N` bitfields, W^X + PXN/UXN SMEP,  │
                     │                  │ static `.bss` boot page-table builders│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/frame.taut│ 256-frame static bitmap allocator +   │
                     │   (395 LOC)      │ free + used == total conservation     │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/cap.taut  │ 64-slot CSpace monotonic attenuation, │
                     │   (358 LOC)      │ owner scoping + transitive revocation │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/ipc.taut  │ 16-task + 16-EP 4-register zero-copy  │
                     │   (694 LOC)      │ IPC + priority/round-robin scheduler  │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/ramfs.taut│ Static `.rodata` RamFS (/etc/motd,    │
                     │   (315 LOC)      │ /etc/version, /proc/proofs, cve_shield│
                     │                  │ + Lean 4 CWE-22 traversal rejection)  │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/trap.taut │ @ffi.export `keel_trap_dispatch`: 13  │
                     │   (994 LOC)      │ capability-gated syscalls + bounds    │
                     │                  │ validation (`PermDenied`/`BadUserPtr`)│
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/uart.taut │ Wave-3 `trait Console` Tx + Rx over   │
                     │   (408 LOC)      │ NS16550A (RV64) & PL011 (AArch64)     │
                     ├──────────────────┼───────────────────────────────────────┤
                     │ kernel/boot.taut │ @codegen.link_section(".text.boot")   │
                     │   (580 LOC)      │ `keel_main`: boot self-tests + `ksh`  │
                     └─────────┬────────┴──────────────┬────────────────────────┘
                               │ ELF64 0-undef `.o`    │
             ┌─────────────────┴───────────┐ ┌─────────┴───────────────────┐
             │ arch/riscv64/hal.S (325 LOC)│ │ arch/aarch64/hal.S (384 LOC)│
             │ `kova as` -> `riscv64-elf`  │ │ `kova as` -> `aarch64-elf`  │
             │ linker.ld @ 0x8000_0000     │ │ linker.ld @ 0x4008_0000     │
             │ M->S (PMP+medeleg) -> Sv39  │ │ EL1 Stage-1 TTBR0 (T0SZ=25) │
             │ -> U-mode (`sret`/`ecall`)  │ │ -> EL0 (`eret`/`svc #0`)    │
             │ NS16550A + sifive_test      │ │ PL011 + PSCI SYSTEM_OFF     │
             └─────────────────────────────┘ └─────────────────────────────┘
```

### Pure-Taut Tooling (`tools/`, **0 `.py` Files!**)
Every build, ELF64 symbol-gate, QEMU harness, Lean 4 axiom auditor, and pin verifier script is implemented in **100% Pure Taut** (compiled natively with Zero-LLVM Kova, enforced in CI by a fail-closed `0 .py` policy gate):
- `tools/build_kernel/main.taut` — compiles `profiles/mcu32/boot.taut` (ELF32), `profiles/bare/boot.taut` (ELF64), `kernel/boot.taut` + `user/ksh.taut` (ELF64), parses ELF32/ELF64 `SHT_SYMTAB`, `SHT_RELA`, and `PT_LOAD` segments natively in Pure Taut (`0` forbidden undefined symbols, `0 R_RISCV_HI20`, fail-closed `0 B` RamFS + `Flash <= 6,144 B` + `SRAM <= 4,096 B` + atomic temp-file publish), assembles 64-bit HALs via Zero-LLVM `kova as` and 32-bit MCU HALs via `clang`, links with `ld.lld`, and includes a fail-closed `--self-test` regression suite.
- `tools/boot_qemu/main.taut` — launches QEMU across all 10 ELF32/ELF64 images with exact ordered line-by-line MCU32 transcript validation (`--self-test`), automated interactive UART shell verification (`help`, `uname`, `echo`, `ps`, `mem`, `caps`, `ls`, `cat`, `ipc`, `sched`, `ring`, `audit`, `halt`), OR `--interactive` live TTY pass-through so you can type commands directly at `keel> `!
- `tools/verify_lean4/main.taut` — runs `--export-lean4` for BOTH `riscv64-freestanding` and `aarch64-freestanding`, reconciles 1-to-1 against `lean4_manifest.json` (`107/107` obligations per target, `0` stripped!), preserves every deferred obligation verbatim as `taut_obl_prop_*`, machine-checks BOTH RV64 and AArch64 exact-type discharges (`46` RV64 + `46` AArch64) in `AxiomAudit.lean`, verifies zero drift against committed `proofs/lean4/TautSpecDefs{,A64}.lean` and `/proc/proofs`, runs `lake build` + `lake setup-file`, rejects `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`/`Lean.trustCompiler`/`Lean.ofReduceBool`, writes `build/lean4_receipt.json`, and enforces exact unique `#print axioms` bijection across all **343** audited theorems (`61` RV64 + `61` AArch64 + `221` `KeelMetatheory` = `343`).
- `tools/check_pins/main.taut` — wraps `taut verify-proofs --pins verify/pins.txt` (`77/77` wired pins) + `28/28` exact `@verify.model_check` bijection & execution + strict `D-53` receipt check + fail-closed `--self-test` tamper verification.

---

## Live Bare-Metal QEMU Boot & ELF32/ELF64 Metrics (`keel-mcu32` vs `keel-bare` vs `keel-micro`)

All freestanding objects and final linked ELF32/ELF64 images are gated by `tools/build_kernel` (`0` undefined symbols, `0 R_RISCV_HI20` on RV64, `0 B` RamFS + `Flash <= 6 KB` + `SRAM <= 4 KiB` on `keel-mcu32`):

| Target Architecture | Backend | Profile | Final ELF Undef | `.text` | `.rodata` | `.user.text` | `.user.rodata` | `.bss` (+ `.user.bss`) | Live QEMU Verification |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| **ARM Cortex-M4 (`thumbv7em`)** | LLVM `-Oz` | **`keel-mcu32`** | **0** | **4,076 B** | **604 B** | **0 B** | **0 B** | **2,560 B (2.50 KiB)** | **PASS 4/4** (`mps2-an386`, Flash `4.57 KB`, `ramfs=0B`, `[KEEL-MCU32] ALL_PASS`) |
| **RISC-V 32 (`rv32imac`)** | LLVM `-Oz` | **`keel-mcu32`** | **0** | **4,802 B** | **672 B** | **0 B** | **0 B** | **2,560 B (2.50 KiB)** | **PASS 4/4** (`virt`, Flash `5.35 KB`, `ramfs=0B`, `[KEEL-MCU32] ALL_PASS`) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **0** | **30,758 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`mmu=off`, `hal_imports=0`, `[KEEL-BARE] ALL_PASS`) |
| **AArch64** | **Kova (Zero-LLVM)** | **`keel-bare`** | **0** | **24,964 B** | **928 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`mmu=off`, `hal_imports=0`, `[KEEL-BARE] ALL_PASS`) |
| **RISC-V 64** | **Kova (Zero-LLVM)** | `keel-micro` | **0** | 84,726 B | 2,638 B | 12,628 B | 3,200 B | 126,976 B (+24,576 B) | **PASS 10/10 + HAL ABI + 15 cmds + 8/8 audit** (`satp=0x800000000008001a`) |
| **AArch64** | **Kova (Zero-LLVM)** | `keel-micro` | **0** | 64,388 B | 2,638 B | 11,264 B | 3,200 B | 126,976 B (+24,576 B) | **PASS 10/10 + AAPCS64 d8-d15 ABI + 15 cmds + 8/8 audit** (`SCTLR_EL1=0xcd183d`) |
| **RISC-V 64** | LLVM (`-O2`, `kova as`) | **`keel-bare`** | **0** | **16,382 B** | **830 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`0 R_RISCV_HI20`, `[KEEL-BARE] ALL_PASS`) |
| **AArch64** | LLVM (`-O2`, `kova as`) | **`keel-bare`** | **0** | **14,452 B** | **816 B** | **0 B** | **0 B** | **24,576 B** | **PASS 5/5** (`[KEEL-BARE] ALL_PASS`) |
| **RISC-V 64** | LLVM (`-O2`, `kova as`) | `keel-micro` | **0** | 55,158 B | 3,092 B | 12,818 B | 2,872 B | 126,976 B (+24,576 B) | **PASS 10/10 + HAL ABI + 15 cmds + 8/8 audit** (`0 R_RISCV_HI20`) |
| **AArch64** | LLVM (`-O2`, `kova as`) | `keel-micro` | **0** | 30,124 B | 2,490 B | 14,476 B | 2,925 B | 126,976 B (+24,576 B) | **PASS 10/10 + AAPCS64 d8-d15 ABI + 15 cmds + 8/8 audit** |

### Actual Captured Live `keel-mcu32` 32-Bit MCU QEMU Transcripts

**ARM Cortex-M4 (`qemu-system-arm -machine mps2-an386 -nographic -semihosting-config enable=on,target=native`, Flash `4,680 B`, SRAM `2,560 B`)**:
```text
[KEEL-MCU32] BOOT profile=mcu32 arch=armv7em sram=2560B ramfs=0B arena=0x20000000
[KEEL-MCU32] PASS romfs xip=Keel MCU32 XIP cfg=sram=2560B;ramfs=0B crc=0x258abad9
[KEEL-MCU32] PASS sched_ctx (32b compact MCS)
[KEEL-MCU32] PASS ring (32b wrap 0xFFFFFFFC->0x0000000C)
[KEEL-MCU32] PASS cap (32b mono attenuate)
[KEEL-MCU32] ALL_PASS tests=4/4 arch_id=0x00000002
```

**RISC-V 32-bit RV32IMAC (`qemu-system-riscv32 -machine virt -bios none -nographic -m 4M`, Flash `5,476 B`, SRAM `2,560 B`)**:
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
[KEEL] BOOT arch=riscv64 cpu=0x0000000000000000 dtb=0x0000000087e00000 info=0x0000000080019000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
[KEEL] PASS frame_alloc (256-frame bitmap conservation + double-free reject)
[KEEL] PASS cspace_mono (monotonic attenuation + transitive revoke)
[KEEL] PASS ipc_pingpong (zero-copy 4-reg cap-checked IPC)
[KEEL] PASS scheduler (priority + round-robin deterministic dispatch)
[KEEL] PASS zero_heap (0 allocs, .rodata c/b literals, 8 KiB static .bss)
[KEEL] PASS m1_mmu_live ctrl=0x8000000000080014
[KEEL] PASS hal_callee_saved_abi (AAPCS64 d8-d15 / RV64 s2-s11 preserved across EL0/U-mode)
[KEEL] PASS sys_exit_no_halt (tid=3 Dead via SYS_EXIT, machine UP)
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
Tier-1 L0/L1-SMT: 0 Unknown (--strict-overflow) | Native Pins: 77/77
Tier-2 ModelCheck: 28/28 exhaustive BFS (14 safety + 14 fault-injected)
Tier-3 Direct Lean 4 v4.36.0: 107/107 obls/target (0 stripped), 61 RV64 + 61 A64 + 221 metatheory = 343 clean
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
[KEEL] ALL_PASS tests=10/10 arch_id=0x00000000000000f3
```

**AArch64 Kova — Zero LLVM (`qemu-system-aarch64 -machine virt -cpu cortex-a72 -nographic -m 128M`)**:
```text
[KEEL] BOOT arch=aarch64 cpu=0x0000000000000000 dtb=0x0000000000000000 info=0x0000000040097000
[KEEL] PASS mmu_wx (Sv39 + AArch64 W^X bitfields)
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
[KEEL] ALL_PASS tests=10/10 arch_id=0x00000000000000b7
```

---

## 3-Tier Formal Verification Stack (Strict `D-53` Per-Layer Reporting)

Per Taut `D-53`, Keel reports each verification tier and trust boundary independently and **never sums heterogeneous proof layers**:

| Tier | Engine / Artifact | Verified Results | Trust Boundary / Audit |
|---|---|---:|---|
| **Tier 1 (`keel-mcu32` L0 + L1)** | `taut check profiles/mcu32/boot.taut --strict-overflow` (`rv32` & `thumbv7em`) | **1,293–1,297** L0-fast + **174** L1-Z3 (`0 Unknown`) | Zero-RamFS Flash XIP ROMFS + compact 32b MCS/Ring/Cap |
| **Tier 1 (`keel-bare` L0 + L1)** | `taut check profiles/bare/boot.taut --strict-overflow` (`rv64` & `a64`) | **1,061** L0-fast + **121** L1-Z3 (`0 Unknown`) | Tier-0 `core/` + Tier-1 flat no-MMU profile |
| **Tier 1 (`keel-micro` L0 + L1)** | `taut check kernel/boot.taut --strict-overflow` (`rv64` & `a64`) | **2,782** L0-fast + **204** L1-Z3 (`0 Unknown`) | Exact 64-bit `QF_BV` bitvector + LIA across `core/` + `kernel/` |
| **Tier 1 (User Shell L0 + L1)** | `taut check user/ksh.taut --strict-overflow` (`rv64` & `a64`) | **336** L0-fast + **25** L1-Z3 (`0 Unknown`) | Independent `@mem.no_heap` freestanding U-mode/EL0 shell |
| **Tier 1 (Native Source Pins)** | `./build/tools/check_pins --min-pins 77 --self-test` (`verify/pins.txt`) | **77/77** pinned fns (`0` drifted, `0` unwired, 100% inventory) | Canonical lexer-token SHA-256; 1-token tamper & `/proc/proofs` drift fail closed |
| **Tier 2 (Model Checking)** | `taut modelcheck verify/model_check{,_m2,_m3,_m4}.taut` | **14** safety + **14** fault-injected negative controls (**28/28 PASS**) | Exhaustive BFS sharing production `core/` + `kernel/` (CSpace, Frame, IPC, MMU W^X, Syscall Cap-Gate, RamFS CWE-22, Shell/Power Isolation, CSpace Owner Scoping, MCS `SchedContext`, Zero-Copy `SharedRing` 32-bit rollover/MPSC, Torn-Snapshot Stability, Full 57-Byte XIP ROMFS Bounds/Checksum, Flash XIP Zero-SRAM-Write Isolation) |
| **Tier 3 (Direct Lean 4)** | `./build/tools/verify_lean4` (`TautSpecDefs{,A64}.olean` + `proofs/lean4/KeelMetatheory.lean`) | **107/107** manifest obls/target (**61** auto + **46** exact-type discharges/target, **0 stripped**); **343/343** unique audited theorems (**61** RV64 + **61** A64 + **221** `KeelMetatheory`) | Live Lean 4 `v4.36.0` + `lake build`/`lake setup-file` + `build/lean4_receipt.json`; `0 sorryAx`, `0 admit`, `0 native_decide`, `0 trustCompiler`, exact unique `#print axioms` allowlist `{propext, Classical.choice, Quot.sound}` only |
| **Dynamic Tests & Coverage** | `taut test tests/{kernel,tiered_os,mcu32}_test.taut` (Kova + LLVM) | **23/23** tests (`live=0`, kernel/ROMFS/MCU32 `allocs=0`), **0** Unknown | Real production `core/`, `kernel/`, `profiles/bare/`, and `profiles/mcu32/` executed on host & **10/10** live QEMU images |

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
# Runs all 10 boot self-tests + 15 interactive `ksh` commands + 8/8 live exploit-rejection `audit`!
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

# 2. Verify all 3 formal tiers (L0/L1 strict-overflow, 28/28 modelcheck, 343/343 Lean 4 [107/107 obls/target, 0 stripped], 77/77 pins)
taut check profiles/mcu32/boot.taut --strict-overflow --target riscv32-unknown-none-elf \
  && taut check profiles/mcu32/boot.taut --strict-overflow --target thumbv7em-none-eabi \
  && taut check kernel/boot.taut --strict-overflow --target riscv64-freestanding \
  && taut check user/ksh.taut --strict-overflow --target riscv64-freestanding \
  && taut modelcheck verify/model_check_m4.taut \
  && ./build/tools/verify_lean4 \
  && ./build/tools/check_pins --min-pins 77 --self-test \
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
- **M3 Minimal Slice (Done)**: 3-tier static OS architecture ([`docs/OS_TIERS.md`](docs/OS_TIERS.md)) factoring Tier-0 `@mem.no_heap` `keel-core` (`core/`), Tier-1 no-MMU flat-physical `keel-bare` (`profiles/bare/` + `arch/*/hal_bare.S`, `-68%` to `-75%` code size, `-98%` static RAM, live RV64+AArch64 QEMU `5/5`), and Tier-2 `keel-micro` extended with MCS `SchedContext` time-budget capability attenuation and zero-copy `SharedRing` SQ/CQ 32-bit rollover channels.
- **M4 Low-End 32-Bit MCU Profile (Done)**: Ultra-tiny `keel-mcu32` (`profiles/mcu32/` + `arch/{riscv32,armv7em}/`) targeting 8–20 KiB SRAM / 32–64 KB Flash 32-bit MCUs (`4,680 B` Flash on ARM Cortex-M4, `5,476 B` Flash on RISC-V RV32IMAC, `2,560 B` total SRAM enforced by linker `ASSERT`s + ELF32 `PT_LOAD`/`SHT_SYMTAB` audit, **0 B RamFS**), zero-SRAM static `.rodata` XIP asset table (`core/romfs.taut` with 1-line `@embed` swap seam & Lean 4 32-bit modular checksum + exact 4-asset digest proofs), bounded `@distinct ... where` + auto `T.try_from` upgrades across `core/types.taut`, live QEMU boot on both `qemu-system-riscv32 -M virt` & `qemu-system-arm -M mps2-an386` (**10/10** QEMU images), `77/77` wired pins, `28/28` model checks, and `343/343` unique audited Lean 4 theorems (`107/107` obls/target, `0` stripped).

## License
Apache-2.0 — see [LICENSE](LICENSE).
