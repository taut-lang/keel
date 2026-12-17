# Why a Formally Verified Microkernel OS? (`Keel` Empirical Evidence)

Traditional C/C++ kernels rely on code review, fuzzing, and post-mortem CVE patching to defend against memory corruption, integer wraparound, privilege escalation, and path traversal. Even memory-safe systems languages eliminate spatial/temporal UB in safe subsets, yet still leave **logical privilege escalation, W^X page-table/MPU/PMP misconfiguration, CSR/sysreg return-privilege leaks, double-free in physical frame allocators, integer overflow in user-pointer bounds checks, and CWE-22 path traversal** as silent runtime bugs.

**Keel** demonstrates that a real, interactive, multi-architecture tiered OS — scaling from 32-bit MCUs (`keel-mcu32`, `3.88–4.25 KB` Flash / `2,560 B` SRAM) and 64-bit bare-metal controllers (`keel-bare`) up to a live hardware-MMU microkernel (`keel-micro`, `Sv39` / `EL1 Stage-1`, `U-mode` / `EL0`, interactive `ksh`, verified RamFS) — can eliminate entire CVE classes **by mathematical construction** with **zero kernel heap (`@mem.no_heap`)**, **zero Python/Shell/C build glue**, **70/30 formally verified architecture kernels (`arch/*.taut`)**, and **zero proof-to-code split-brain**.

---

## 1. CVE Classes Eliminated by Construction

Every row below connects a real-world OS vulnerability class directly to **production Keel source code**, a **machine-checked Lean 4 theorem (`0 sorry`)**, an **exhaustive `@verify.model_check` protocol model (with fault-injected negative control)**, and a **live hostile exploit probe executed from U-mode/EL0 via `ksh`'s `audit` command**:

| Vulnerability Class (CWE) | Classic Kernel Failure Mode | Keel Production Guard | Tier-1 (`L0/L1-SMT`) | Tier-2 (`modelcheck`) | Tier-3 (`Lean 4 v4.36.0`, `0 sorry`) | Live `ksh` `audit` / Boot Probe |
|---|---|---|---|---|---|---|
| **CWE-119 / CWE-787** Buffer & User-Pointer OOB | Syscall copies to/from kernel `.text`/MMIO or overflows user slice | `user_buf_in_range`, `copy_user_bounds_ok`, `shell_slice_in_bounds`, `romfs_slice_in_bounds` | `100%` bounds elided & default checked overflow (`0 Unknown`) | `keel_syscall_cap_gate_safe`, `keel_shell_isolation_safe`, `keel_romfs_xip_safe` | `keel_user_buf_disjoint_from_kernel`, `keel_copy_user_bounds_disjoint_from_kernel`, `keel_shell_slice_in_bounds`, `keel_romfs_slice_in_bounds_sound` | Probe #2 (`0x0010_0000` -> `BadUserPtr`) & Probe #4 (`len=0x100000` -> `BadUserPtr`) |
| **CWE-190** Integer Wraparound in Bounds Checks | `ptr + len` wraps address space to bypass `ptr + len <= hi` | Target-width `USize`/`ISize` nominal types + 48-bit VA ceiling (`0x0000FFFFFFFFFFFF`) + default checked overflow + explicit `wrapping{}` | Every non-wrapping op proved overflow-free statically | `RejectOobUserBuf`, `keel_shared_ring_safe` | `keel_user_buf_in_range_sound`, `keel_copy_user_bounds_sound`, `keel_ring_wrap_sound` | Probe #4 (`0x100000` oversized slice rejected) + 32-bit `0xFFFFFFFC->0x0000000C` MCU32 wrap test |
| **CWE-415 / CWE-416** Double-Free & Use-After-Free | Kernel heap UAF or physical page frame double-free corrupting page tables | `@mem.no_heap` (`0` kernel heap allocs!) + 256-frame bitmap conservation | `@mem.no_heap` enforced across every kernel fn; Kova `allocs=0, live=0` | `keel_frame_alloc_safe` + `keel_frame_fault_double_free` | `keel_frame_trace_conservation` (inductive over arbitrary `alloc`/`free` traces!) | Boot self-test `frame_alloc` double-free reject (`KernelErr.DoubleFree`) |
| **CWE-269** Capability & Privilege Escalation | Derived capability gains rights, unprivileged task invokes `SYS_HALT`/IPC, or `sret`/`eret` leaks supervisor privilege | `cap_attenuate_rights`, `syscall_cap_allowed`, `syscall_halt_allowed`, `rv64_sstatus_sanitize_return`, `a64_spsr_sanitize_el0` | 64-bit `QF_BV` bitmask proofs on every CSpace & CSR/SPSR op | `keel_cspace_monotonic_safe`, `keel_syscall_cap_gate_safe`, `keel_shell_isolation_safe`, `keel_arch_csr_mpu_safe` | `keel_cap_derive_chain_monotonic`, `keel_syscall_resource_requires_valid_cap`, `keel_syscall_halt_gate_sound`, `keel_rv64_sstatus_sanitize_safe`, `keel_a64_spsr_sanitize_el0_safe` | Probe #1 (`IPC_SEND` w/ RO cap -> `PermDenied`), Probe #5 (`SYS_HALT` w/ RO cap -> `PermDenied`), Boot `arch_formal` |
| **CWE-22** Path Traversal | `cat /etc/../kernel` or `//` / `\0` / `\` escapes virtual filesystem root | `ramfs_path_len_ok`, `ramfs_byte_allowed`, `ramfs_path_step_safe` | `ramfs.taut` `@verify.checkfree` + checked overflow | `keel_ramfs_path_safety_safe` + `keel_ramfs_fault_traversal_bypass` | `keel_ramfs_no_dotdot_in_safe_path` (inductive over `List Int`!), `keel_ramfs_safe_path_starts_with_slash`, `keel_ramfs_byte_rejects_nul_and_backslash` | Probe #3 (`cat /etc/../kernel` -> `InvalidPath`) |
| **W^X & SMEP / MPU / PMP Bypass** | Mapping writable+executable page/MPU/PMP region or executing U-mode/EL0 code from S-mode/EL1 | `sv39_make_leaf_raw`, `a64_make_leaf_raw`, `armv7m_mpu_make_rasr`, `rv32_pmp_make_cfg`, `rv64_pmp_make_wx_cfg`, `: N` bitfields | Exact `QF_BV` bitfield `.raw()` proofs + `comptime size_of`/`offset_of` ABI layout checks | `keel_mmu_isolation_wx_safe` + `keel_arch_csr_mpu_safe` (+ fault twins) | `keel_sv39_make_leaf_wx`, `keel_a64_user_page_pxn_enforced`, `keel_a64_kernel_page_uxn_enforced`, `keel_armv7m_mpu_rasr_wx_safe`, `keel_rv32_pmp_cfg_wx_safe`, `keel_rv64_pmp_cfg_wx_safe` | Live hardware `satp` Sv39 & `SCTLR_EL1` (`WXN=1`) Stage-1 active during entire shell session + Boot `arch_formal` |

---

## 2. Anti-Split-Brain Architecture: Why Keel's Proofs Cannot Drift From Running Code

A classic criticism of formal OS proofs is **"model drift"** — proving theorems about a hand-transcribed mathematical model that silently diverges from the C or Rust code actually compiled onto hardware.

Keel closes this gap with **four interlocking compiler-enforced mechanisms**:

1. **Direct Production Export (`--export-lean4`)**: `tools/verify_lean4/main.taut` invokes `taut check kernel/boot.taut --export-lean4` on every CI run for BOTH `riscv64-freestanding` and `aarch64-freestanding` to generate `TautSpecDefs.olean` + `TautSpecDefsA64.olean` directly from the exact `.taut` files compiled into `keel-{riscv64,aarch64}.elf`. Every manifest obligation (`224/224` per target, reconciled 1-to-1 against `lean4_manifest.json`, `0` stripped!) is preserved verbatim as `taut_obl_prop_*` and independently type-checked by Lean 4 for BOTH targets (`127` RV64 + `127` AArch64 `keel_discharge_*` proofs in `proofs/lean4/KeelMetatheory.lean`) — **zero duplicated model definitions and zero stripped obligations**.
2. **Strict-Wired Canonical Lexer-Token SHA-256 Pins (`108/108`, `D-58` / `D-67`)**: Every pinned kernel/core/arch function carries `@verify.lean("proofs/lean4/KeelMetatheory.lean#<theorem>")` hashed over its canonical token stream in `verify/pins.txt`. `tools/check_pins/main.taut --min-pins 108 --self-test` verifies on every CI run that:
   - all `108/108` pins are **strict-wired** (`--strict-wired`, `0` unwired dead proofs!),
   - comments/formatting changes remain hash-invariant, while
   - flipping **even a single operator token** (`&` -> `|`) immediately fails CI closed!
3. **Fault-Injected Negative Controls (`17` safety + `17` fault models = `34/34`)**: Every Tier-2 `@verify.model_check` safety proof is paired with an explicit `expect_violation` fault-injected twin (`FaultEscalateC1`, `FaultDoubleFree0`, `FaultLostWakeup`, `FaultExitWithoutDetach`, `FaultMapWxPage`, `FaultBypassCapCheck`, `FaultAllowDotDot`, `FaultAllowUnauthHalt`, `FaultSysExitTriggersHalt`, `FaultDropOnWouldBlock`, `FaultPublishOutOfOrder`, `FaultArchCsrEscalate`, etc.) proving that the model invariants are non-vacuous and actually catch real bugs!
4. **Pure-Taut Hygiene & Binary-to-Proof Synchronization (`tools/lint_hygiene/main.taut`)**: Verifies `0 .py/.sh/.c`, `arch/*.taut >= 65%` (actual `70%`), target-width `USize`/`ISize` types, real `@embed("assets/mcu32_romfs.bin")` byte-for-byte identity against `KeelMetatheory.lean::romfs_embedded_bytes`, and `0` OOP/syntax regressions.

---

## 3. Empirical Track Record: Real Bugs Already Caught & Closed

Building Keel end-to-end with strict formal verification, 0-undefined-symbol ELF32/ELF64 gates, dual-backend cross-checking (`Kova` + `LLVM`), and live QEMU booting was not ceremonial — it immediately caught **14 real defects across the compiler, backends, and our own assembly HAL**:

| Defect ID | Layer | Real Bug Caught by Keel Gates | Status |
|---|---|---|---|
| **`DEF-63`** | `taut-syntax` | Synthesized `@ffi.repr` `.tag()` missing `@mem.no_heap` | **Closed** (`taut#254`) |
| **`DEF-64`** | `taut-{kova,llvm}` | Uncalled synthesized `.from_tag`/`.name` leaked allocators into `--lib obj --no-runtime` | **Closed** (`taut#254`) |
| **`DEF-65`** | `taut-llvm` | User-defined `task_spawn` silently shadowed by runtime intrinsic | **Closed** (`taut#254`) |
| **`DEF-66`** | `taut-prove` | `: N` bitfield `.raw()` missing `QF_BV` encoding in L1 SMT | **Closed** (`taut#254`) |
| **`DEF-67`** | `taut-kova` | Cross-target ELF64 `--lib static --no-runtime` emitted empty 96B `.a` on macOS | **Closed** (`taut#254`) |
| **`DEF-68`** | `taut-llvm` / `targets/` | RV64 freestanding missing `-mcmodel=medany` (`R_RISCV_HI20` overflow at `0x8000_0000`) | **Closed** (`taut#254`) + permanent `R_RISCV_HI20` ban in `tools/build_kernel` |
| **`DEF-69`** | `kova` ELF64 | Custom `.text.boot` section call relocation bug | **Closed** (`kova#24`) |
| **`DEF-70`** | `kova` RV64 | `.rodata` paired `R_RISCV_PCREL_LO12_I` relocation bug | **Closed** (`kova#24`) |
| **`DEF-71`** | `taut-prove` Lean 4 | `: N` bitfield `.raw()` misclassified as nominal `.raw()` in `--export-lean4` | **Closed** (`taut#254`) |
| **`DEF-73`** | `kova` ELF64 | `.L_ro_cstr_*` emitted as `STB_GLOBAL` instead of `STB_LOCAL` (multi-object link clash) | **Closed** (`kova` `STB_LOCAL`; `.strtab` workaround deleted from `tools/build_kernel`) |
| **`DEF-74`** | `taut-llvm` Darwin | `@codegen.link_section(".text.boot")` emitted raw ELF section syntax on Mach-O host | **Tracked**; gated under `@target(os = "freestanding")` |
| **`DEF-75`** | `taut-kova` split test | Multi-unit `taut test --backend kova` code `-3` on cross-module auto-derived `.from_tag`/`.name` | **Tracked** |
| **`DEF-76`** | `taut-llvm` freestanding | `--no-runtime` missing `"no-builtins"` LLVM attr (`-O2` LoopIdiomRecognize synthesized `memset` on `[0u8; 512]`) | **Tracked**; caught fail-closed by `tools/build_kernel` 0-undef gate! |
| **Live M2 HAL Bug** | `arch/aarch64/hal.S` | `adrp x2, _keel_saved_ksp` clobbered 3rd argument `user_scratch` (`x2`), accidentally handing EL0 a kernel `.bss` pointer | **Caught in 56 ms** on first QEMU boot by verified `copy_user_bounds_ok` returning `BadUserPtr` instead of corrupting kernel memory! |

---

## 4. Honest Trust Boundary (`D-53` Transparency)

Formal verification is only credible when its **Trusted Computing Base (TCB)** is explicit and minimized:
- **Verified Pure-Taut Core & 70/30 Formal `arch/`**: `core/*.taut` (100% `@mem.no_heap`), `arch/*.taut` (70% of `arch/` non-blank LOC, 100% `@mem.no_heap`), `kernel/*.taut` (100% `@mem.no_heap`), and `user/ksh.taut` (100% `@mem.no_heap`), verified across Tier 1 (`L0Fast` + `L1-Z3`, `0 Unknown`, `0` warnings, `108/108` strict-wired pins), Tier 2 (`34/34` exhaustive BFS sharing production `core/` + `arch/` + `kernel/`), and Tier 3 (`224/224` manifest obligations/target [`0` stripped] & `635/635` unique audited Lean 4 `v4.36.0` theorems [`97` RV64 + `97` A64 + `441` `KeelMetatheory`], `0 sorryAx`, `0 trustCompiler`, allowlisted axioms `{propext, Classical.choice, Quot.sound}` only).
- **Explicit TCB (Unverified by Lean 4, Audited by Gate/Hardware)**:
  1. Minimal assembly HAL stubs (**30%** of `arch/` LOC: `arch/riscv64/hal.S` 316 LOC, `arch/aarch64/hal.S` 366 LOC, `arch/{riscv64,aarch64}/hal_bare.S` 68/77 LOC assembled natively via Zero-LLVM `kova as`; `arch/{riscv32,armv7em}/hal_mcu32.S` 80/107 LOC) restricted strictly to boot BSS zeroing, CSR/sysreg instruction execution (`satp`/`TTBR0_EL1`/`MAIR`/`TCR`/`SCTLR`), 32-register trap save/restore + AAPCS64 `d8–d15`/`fpcr`/`fpsr` preservation, `sret`/`eret`, and `keel_ecall`.
  2. Linker scripts (`arch/{riscv64,aarch64,riscv32,armv7em}/linker*.ld`) enforcing 4 KiB page separation (64-bit) and `Flash <= 6,144 B` / `SRAM <= 4,096 B` `ASSERT`s (32-bit MCU).
  3. Compilers & linkers (`taut`, `kova` + `kova as`, `ld.lld`), QEMU hardware emulation, and the Lean 4 kernel checker.

Every layer's metrics are reported independently per Taut **`D-53`** — we never sum heterogeneous proof layers into an inflated headline number.
