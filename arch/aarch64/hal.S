/* Keel Microkernel — AArch64 Minimal Assembly HAL (250 LOC; EL1->EL0 + Stage-1 MMU + svc #0)
 * Target: QEMU `virt` (`-machine virt -cpu cortex-a72 -nographic -kernel build/keel-aarch64.elf`)
 */

.macro A64_STORE_BOOT off, sym
    adrp    x1, \sym
    add     x1, x1, :lo12:\sym
    str     x1, [x0, #\off]
.endm

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    mrs     x1, mpidr_el1
    and     x20, x1, #0xFF
    cbnz    x20, _keel_park
    mov     x19, x0

    /* KEEL-07: Enable FP/SIMD at EL1/EL0 (required for AArch64 LLVM NEON ops) while strictly
     * scrubbing v0..v31/fpcr/fpsr on every ring entry/exit & context-saving them across EL0 traps! */
    mov     x1, #(3 << 20)
    msr     cpacr_el1, x1
    isb

    /* Select SP_EL1 for kernel execution & install 2048B-aligned vector table */
    msr     spsel, #1
    adrp    x1, _keel_vectors
    add     x1, x1, :lo12:_keel_vectors
    msr     vbar_el1, x1
    isb

    /* Zero kernel BSS and user BSS separately (preserving any initialized `.user.data`) */
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    adrp    x2, __kbss_end
    add     x2, x2, :lo12:__kbss_end
1:  cmp     x1, x2
    b.hs    2f
    str     xzr, [x1], #8
    b       1b
2:  adrp    x1, __ubss_start
    add     x1, x1, :lo12:__ubss_start
    adrp    x2, __ubss_end
    add     x2, x2, :lo12:__ubss_end
20: cmp     x1, x2
    b.hs    21f
    str     xzr, [x1], #8
    b       20b
21: adrp    x1, __stack_top
    add     x1, x1, :lo12:__stack_top
    mov     sp, x1

    /* Populate 24-word `BootInfo` in `.bss` for Pure-Taut `keel_main` */
    adrp    x0, __keel_boot_info
    add     x0, x0, :lo12:__keel_boot_info
    A64_STORE_BOOT   0, __keel_state_start
    adrp    x2, __keel_state_end
    add     x2, x2, :lo12:__keel_state_end
    sub     x2, x2, x1
    str     x2, [x0, #8]
    A64_STORE_BOOT  16, __pt_pool_start
    A64_STORE_BOOT  24, __kernel_text_start
    A64_STORE_BOOT  32, __kernel_text_end
    A64_STORE_BOOT  40, __kernel_rodata_start
    A64_STORE_BOOT  48, __kernel_rodata_end
    A64_STORE_BOOT  56, __kernel_data_start
    A64_STORE_BOOT  64, __kernel_data_end
    A64_STORE_BOOT  72, __user_text_start
    A64_STORE_BOOT  80, __user_text_end
    A64_STORE_BOOT  88, __user_rodata_start
    A64_STORE_BOOT  96, __user_rodata_end
    A64_STORE_BOOT 104, __user_data_start
    A64_STORE_BOOT 112, __user_data_end
    A64_STORE_BOOT 120, user_main
    A64_STORE_BOOT 128, __user_stack_top
    A64_STORE_BOOT 144, __kstack_guard_start
    A64_STORE_BOOT 152, __ustack_guard_start
    A64_STORE_BOOT 160, __user_scratch_start
    A64_STORE_BOOT 168, __frame_pool_start
    A64_STORE_BOOT 176, __frame_pool_end
    A64_STORE_BOOT 184, __user_scratch_end

    mov     x2, x0
    mov     x0, x20
    mov     x1, x19
    bl      keel_main

    /* KEEL-01: If kernel returned KEEL_RET_PARK (`0x5041524B`), park CPU — NEVER power off! */
    movz    x1, #0x524B
    movk    x1, #0x5041, lsl #16
    cmp     x0, x1
    b.eq    _keel_park

    /* Clean QEMU `virt` shutdown via PSCI 0.2 SYSTEM_OFF (ONLY on authorized SYS_HALT!) */
_keel_poweroff:
    movz    x0, #0x0008
    movk    x0, #0x8400, lsl #16
    hvc     #0

_keel_park:
    wfe
    b       _keel_park

    /* Activate 39-bit VA (T0SZ=25) EL1 Stage-1 TTBR0 MMU (Attr0=Normal WB, Attr1=Device-nGnRnE) */
    .global keel_arch_enable_mmu
keel_arch_enable_mmu:
    mov     x1, #0xFF
    msr     mair_el1, x1
    movz    x1, #0x3519
    movk    x1, #0x0080, lsl #16
    mrs     x2, id_aa64mmfr0_el1
    and     x2, x2, #7
    orr     x1, x1, x2, lsl #32
    msr     tcr_el1, x1
    msr     ttbr0_el1, x0
    dsb     ish
    tlbi    vmalle1
    dsb     sy
    isb
    mrs     x1, sctlr_el1
    orr     x1, x1, #(1 << 0)
    orr     x1, x1, #(1 << 2)
    orr     x1, x1, #(1 << 12)
    /* KEEL-07: Enable hardware SCTLR_EL1.WXN (Write-implies-eXecute-Never) */
    orr     x1, x1, #(1 << 19)
    msr     sctlr_el1, x1
    isb
    mrs     x0, sctlr_el1
    ret

    /* KEEL-07: Unprivileged EL0-permission user memory accessors (`ldtrb`/`sttr`/`sttrb`) */
    .global keel_arch_read_user_u8
keel_arch_read_user_u8:
    ldtrb   w0, [x0]
    ret

    .global keel_arch_write_user_u64
keel_arch_write_user_u64:
    sttr    x1, [x0]
    ret

    .global keel_arch_write_user_u8
keel_arch_write_user_u8:
    sttrb   w1, [x0]
    ret

    .global keel_arch_enter_user
keel_arch_enter_user:
    /* P0-01 (AAPCS64): 176B 16-byte-aligned save frame preserving x19-x30, d8-d15, fpcr, fpsr */
    sub     sp, sp, #176
    stp     x19, x20, [sp, #0]
    stp     x21, x22, [sp, #16]
    stp     x23, x24, [sp, #32]
    stp     x25, x26, [sp, #48]
    stp     x27, x28, [sp, #64]
    stp     x29, x30, [sp, #80]
    stp     d8, d9, [sp, #96]
    stp     d10, d11, [sp, #112]
    stp     d12, d13, [sp, #128]
    stp     d14, d15, [sp, #144]
    mrs     x3, fpcr
    mrs     x4, fpsr
    stp     x3, x4, [sp, #160]
    adrp    x4, _keel_saved_ksp
    add     x4, x4, :lo12:_keel_saved_ksp
    mov     x3, sp
    str     x3, [x4]
    msr     elr_el1, x0
    msr     sp_el0, x1
    mov     x0, x2
    mov     x2, #0x3C0
    msr     spsr_el1, x2
    /* KEEL-07: Scrub ALL FP/SIMD registers + fpcr/fpsr before EL0 entry (zero kernel->user leak!) */
    msr     fpcr, xzr
    msr     fpsr, xzr
    .irp v, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31
    movi    \v\().16b, #0
    .endr
    .irp r, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30
    mov     \r, xzr
    .endr
    eret

    /* P0-01 Live Boot Self-Test: seeds distinct 64-bit canaries in d8..d15 across `keel_arch_enter_user`
     * and writes 1 to `[x3]` iff all 8 callee-saved FP/SIMD registers return bit-for-bit intact! */
    .global keel_arch_enter_user_check_abi
keel_arch_enter_user_check_abi:
    sub     sp, sp, #160
    stp     x19, x20, [sp, #0]
    stp     x29, x30, [sp, #16]
    stp     d8, d9, [sp, #32]
    stp     d10, d11, [sp, #48]
    stp     d12, d13, [sp, #64]
    stp     d14, d15, [sp, #80]
    mov     x19, x3
    movz    x9, #0x4408
    movk    x9, #0x3333, lsl #16
    movk    x9, #0x2222, lsl #32
    movk    x9, #0x1111, lsl #48
    .set _co, 96
    .rept 8
    str     x9, [sp, #_co]
    add     x9, x9, #1
    .set _co, _co + 8
    .endr
    ldp     d8, d9, [sp, #96]
    ldp     d10, d11, [sp, #112]
    ldp     d12, d13, [sp, #128]
    ldp     d14, d15, [sp, #144]
    bl      keel_arch_enter_user
    stp     d8, d9, [sp, #96]
    stp     d10, d11, [sp, #112]
    stp     d12, d13, [sp, #128]
    stp     d14, d15, [sp, #144]
    movz    x9, #0x4408
    movk    x9, #0x3333, lsl #16
    movk    x9, #0x2222, lsl #32
    movk    x9, #0x1111, lsl #48
    mov     x20, #0
    .set _co, 96
    .rept 8
    ldr     x10, [sp, #_co]
    eor     x10, x10, x9
    orr     x20, x20, x10
    add     x9, x9, #1
    .set _co, _co + 8
    .endr
    cbnz    x20, _keel_abi_fail
    mov     x20, #1
    b       _keel_abi_done
_keel_abi_fail:
    mov     x20, #0
_keel_abi_done:
    str     x20, [x19]
    ldp     d8, d9, [sp, #32]
    ldp     d10, d11, [sp, #48]
    ldp     d12, d13, [sp, #64]
    ldp     d14, d15, [sp, #80]
    ldp     x19, x20, [sp, #0]
    ldp     x29, x30, [sp, #16]
    add     sp, sp, #160
    ret

    /* Lower-EL AArch64 synchronous trap entry (`svc #0` from EL0) */
_keel_el0_sync_entry:
    sub     sp, sp, #832
    .set _ao, 0
    .irp r, x8, x0, x1, x2, x3, x4
    str     \r, [sp, #_ao]
    .set _ao, _ao + 8
    .endr
    .set _ao, 80
    .irp r, x5, x6, x7, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30
    str     \r, [sp, #_ao]
    .set _ao, _ao + 8
    .endr
    mrs     x9, elr_el1
    str     x9, [sp, #48]
    mrs     x9, esr_el1
    str     x9, [sp, #56]
    mrs     x9, far_el1
    str     x9, [sp, #64]
    mrs     x9, sp_el0
    str     x9, [sp, #72]
    /* KEEL-07: Save spsr_el1 + full FP/SIMD state (fpcr, fpsr, q0..q31) across trap dispatch */
    mrs     x9, spsr_el1
    str     x9, [sp, #288]
    mrs     x9, fpcr
    str     x9, [sp, #296]
    mrs     x9, fpsr
    str     x9, [sp, #304]
    .set _qo, 320
    .irp q, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31
    str     \q, [sp, #_qo]
    .set _qo, _qo + 16
    .endr

    mov     x0, sp
    adrp    x1, __keel_boot_info
    add     x1, x1, :lo12:__keel_boot_info
    bl      keel_trap_dispatch
    cbnz    x0, _keel_user_exit_to_kernel

    .set _qo, 320
    .irp q, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31
    ldr     \q, [sp, #_qo]
    .set _qo, _qo + 16
    .endr
    ldr     x9, [sp, #296]
    msr     fpcr, x9
    ldr     x9, [sp, #304]
    msr     fpsr, x9
    ldr     x9, [sp, #288]
    msr     spsr_el1, x9
    ldr     x9, [sp, #48]
    msr     elr_el1, x9
    ldr     x9, [sp, #72]
    msr     sp_el0, x9
    .set _ao, 80
    .irp r, x5, x6, x7, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30
    ldr     \r, [sp, #_ao]
    .set _ao, _ao + 8
    .endr
    .set _ao, 0
    .irp r, x8, x0, x1, x2, x3, x4
    ldr     \r, [sp, #_ao]
    .set _ao, _ao + 8
    .endr
    add     sp, sp, #832
    eret

_keel_user_exit_to_kernel:
    /* Step 1 (KEEL-07): Scrub ALL user FP/SIMD registers independently before kernel restoration */
    msr     fpcr, xzr
    msr     fpsr, xzr
    .irp v, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31
    movi    \v\().16b, #0
    .endr
    /* Step 2 (P0-01): Restore kernel SP and AAPCS64 callee-saved fpcr/fpsr, d8-d15, x19-x30 */
    adrp    x1, _keel_saved_ksp
    add     x1, x1, :lo12:_keel_saved_ksp
    ldr     x2, [x1]
    mov     sp, x2
    ldp     x2, x3, [sp, #160]
    msr     fpcr, x2
    msr     fpsr, x3
    ldp     d8, d9, [sp, #96]
    ldp     d10, d11, [sp, #112]
    ldp     d12, d13, [sp, #128]
    ldp     d14, d15, [sp, #144]
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x24, [sp, #32]
    ldp     x25, x26, [sp, #48]
    ldp     x27, x28, [sp, #64]
    ldp     x29, x30, [sp, #80]
    add     sp, sp, #176
    ret

_keel_trap_fatal:
    movz    x1, #0x0900, lsl #16
    adrp    x2, _keel_trap_msg
    add     x2, x2, :lo12:_keel_trap_msg
3:  ldrb    w3, [x2], #1
    cbz     w3, _keel_poweroff
    str     w3, [x1]
    b       3b

    .balign 2048
_keel_vectors:
    .rept 8
    b       _keel_trap_fatal
    .balign 128
    .endr
    b       _keel_el0_sync_entry
    .balign 128
    .rept 7
    b       _keel_trap_fatal
    .balign 128
    .endr

    /* Userspace hardware `svc #0` trampoline (placed in EL0 `.user.text` page!) */
    .section .user.text, "ax"
    .global keel_ecall
    .type keel_ecall, @function
keel_ecall:
    mov     x8, x0
    mov     x0, x1
    mov     x1, x2
    mov     x2, x3
    mov     x3, x4
    mov     x4, x5
    svc     #0
    ret

    .section .bss
    .balign 8
_keel_saved_ksp:
    .quad 0

    .section .rodata
_keel_trap_msg:
    .asciz "[KEEL] TRAP aarch64\n"
