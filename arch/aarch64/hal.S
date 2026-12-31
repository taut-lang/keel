/* Keel Microkernel — AArch64 Minimal Hardware-Mandatory Assembly Stubs (70/30 Formal Arch)
 * All sysreg encodings (`MAIR_EL1`, `TCR_EL1`, `SCTLR_EL1`, `SPSR_EL1`, `ESR_EL1`) & frame layouts
 * (`A64KernelSaveAbi=176B`, `A64TrapFrameAbi=832B`) are formally verified in Pure Taut
 * (`arch/aarch64.taut`, `arch/layout.taut`). Assembled natively by `kova as` (zero Clang!) for QEMU `virt`.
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

    mov     x1, #(3 << 20)
    msr     cpacr_el1, x1
    isb
    msr     spsel, #1
    adrp    x1, _keel_vectors
    add     x1, x1, :lo12:_keel_vectors
    msr     vbar_el1, x1
    isb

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

    /* Populate `BootInfoAbi` (192B, verified by `arch/layout.taut`) */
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

    movz    x1, #0x524B
    movk    x1, #0x5041, lsl #16
    cmp     x0, x1
    b.eq    _keel_park

_keel_poweroff:
    movz    x0, #0x0008
    movk    x0, #0x8400, lsl #16
    hvc     #0

_keel_park:
    wfe
    b       _keel_park

    .global keel_arch_read_mmfr0
keel_arch_read_mmfr0:
    mrs     x0, id_aa64mmfr0_el1
    ret

    /* `keel_arch_enable_mmu(ttbr0=x0, mair=x1, tcr=x2, sctlr_mask=x3)` — all sysregs verified in Pure Taut! */
    .global keel_arch_enable_mmu
keel_arch_enable_mmu:
    adrp    x5, _keel_a64_smp_mmu
    add     x5, x5, :lo12:_keel_a64_smp_mmu
    stp     x0, x1, [x5, #0]
    stp     x2, x3, [x5, #16]
    dsb     ish
    msr     mair_el1, x1
    msr     tcr_el1, x2
    msr     ttbr0_el1, x0
    dsb     ish
    tlbi    vmalle1
    dsb     sy
    isb
    mrs     x4, sctlr_el1
    orr     x4, x4, x3
    msr     sctlr_el1, x4
    isb
    mrs     x0, sctlr_el1
    ret

    .balign 4
_keel_a64_secondary_entry:
    cbz     x0, _keel_park
    cmp     x0, #4
    b.hs    _keel_park
    mov     x20, x0
    mov     x1, #(3 << 20)
    msr     cpacr_el1, x1
    isb
    msr     spsel, #1
    adrp    x1, _keel_vectors
    add     x1, x1, :lo12:_keel_vectors
    msr     vbar_el1, x1
    isb
    /* Disjoint per-CPU kernel stack top: guard0 + 32768 + cpu_id * 12288 */
    adrp    x1, __kstack_guard_start
    add     x1, x1, :lo12:__kstack_guard_start
    movz    x2, #32768
    add     x1, x1, x2
    lsl     x2, x20, #13
    add     x1, x1, x2
    lsl     x2, x20, #12
    add     x1, x1, x2
    mov     sp, x1
    adrp    x5, _keel_a64_smp_mmu
    add     x5, x5, :lo12:_keel_a64_smp_mmu
    ldp     x0, x1, [x5, #0]
    ldp     x2, x3, [x5, #16]
    msr     mair_el1, x1
    msr     tcr_el1, x2
    msr     ttbr0_el1, x0
    dsb     ish
    tlbi    vmalle1
    dsb     sy
    isb
    mrs     x4, sctlr_el1
    orr     x4, x4, x3
    msr     sctlr_el1, x4
    isb
    /* Enable banked SGIs (GICD_ISENABLER0 @ 0x0800_0100) + GICv2 CPU interface (GICC @ 0x0801_0000) */
    movz    x1, #0x0800, lsl #16
    movz    x2, #0xFFFF
    str     w2, [x1, #256]
    movz    x1, #0x0801, lsl #16
    movz    x2, #0x00FF
    str     w2, [x1, #4]
    movz    x2, #1
    str     w2, [x1, #0]
    dsb     sy
    isb
    mov     x0, x20
    mov     x1, sp
    adrp    x2, __keel_boot_info
    add     x2, x2, :lo12:__keel_boot_info
    bl      keel_secondary_main
    b       _keel_park

    .global keel_arch_smp_start_cpu
keel_arch_smp_start_cpu:
    cbz     x0, 1f
    cmp     x0, #4
    b.hs    1f
    /* Enable GICv2 Distributor (0x0800_0000) & BSP GICC (0x0801_0000) before starting APs */
    movz    x4, #0x0800, lsl #16
    movz    x5, #1
    str     w5, [x4, #0]
    movz    x4, #0x0801, lsl #16
    movz    x5, #0x00FF
    str     w5, [x4, #4]
    movz    x5, #1
    str     w5, [x4, #0]
    dsb     ish
    mov     x1, x0
    mov     x3, x0
    adrp    x2, _keel_a64_secondary_entry
    add     x2, x2, :lo12:_keel_a64_secondary_entry
    movz    x0, #0x0003
    movk    x0, #0xC400, lsl #16
    hvc     #0
    ret
1:  movz    x0, #1
    ret

    .global keel_arch_smp_send_ipi
keel_arch_smp_send_ipi:
    dsb     ish
    movz    x1, #0x0800, lsl #16
    movz    x2, #0x0F00
    add     x1, x1, x2
    str     w0, [x1, #0]
    dsb     sy
    movz    x0, #0
    ret

    .global keel_arch_smp_poll_ipi
keel_arch_smp_poll_ipi:
    movz    x1, #0x0801, lsl #16
    ldr     w2, [x1, #12]
    and     w3, w2, #0x3FF
    cmp     w3, #1020
    b.hs    1f
    str     w2, [x1, #16]
    dsb     sy
    movz    x0, #1
    ret
1:  movz    x0, #0
    ret

    .global keel_arch_smp_wait_ipi
keel_arch_smp_wait_ipi:
    movz    x1, #0x0801, lsl #16
    ldr     w2, [x1, #12]
    and     w3, w2, #0x3FF
    cmp     w3, #1020
    b.lo    1f
    wfi
    ldr     w2, [x1, #12]
    and     w3, w2, #0x3FF
    cmp     w3, #1020
    b.hs    2f
1:  str     w2, [x1, #16]
    dsb     sy
    movz    x0, #1
    ret
2:  movz    x0, #0
    ret

    .global keel_arch_smp_tlb_flush_local
keel_arch_smp_tlb_flush_local:
    dsb     ish
    tlbi    vmalle1is
    dsb     ish
    isb
    mrs     x0, sctlr_el1
    ret

    .global keel_arch_smp_read_sp
keel_arch_smp_read_sp:
    mov     x0, sp
    ret

    .global keel_arch_smp_pause
keel_arch_smp_pause:
    nop
    nop
    nop
    nop
    ret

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

    /* `keel_arch_enter_user(entry=x0, usp=x1, arg0=x2, verified_spsr=x3)` (`A64KernelSaveAbi=176B`) */
    .global keel_arch_enter_user
keel_arch_enter_user:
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
    mrs     x5, fpcr
    mrs     x6, fpsr
    stp     x5, x6, [sp, #160]
    adrp    x6, _keel_saved_ksp
    add     x6, x6, :lo12:_keel_saved_ksp
    mov     x5, sp
    str     x5, [x6]
    msr     elr_el1, x0
    msr     sp_el0, x1
    mov     x0, x2
    msr     spsr_el1, x3
    msr     fpcr, xzr
    msr     fpsr, xzr
    .irp v, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31
    movi    \v\().16b, #0
    .endr
    .irp r, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30
    mov     \r, #0
    .endr
    eret

    /* `keel_arch_enter_user_check_abi(entry=x0, usp=x1, arg0=x2, verified_spsr=x3, ok_out=x4)` */
    .global keel_arch_enter_user_check_abi
keel_arch_enter_user_check_abi:
    sub     sp, sp, #160
    stp     x19, x20, [sp, #0]
    stp     x29, x30, [sp, #16]
    stp     d8, d9, [sp, #32]
    stp     d10, d11, [sp, #48]
    stp     d12, d13, [sp, #64]
    stp     d14, d15, [sp, #80]
    mov     x19, x4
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

    /* `A64TrapFrameAbi` (832B): `spsr_el1` @ 288 is sanitized in Pure Taut before `eret` */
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
    msr     fpcr, xzr
    msr     fpsr, xzr
    .irp v, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31
    movi    \v\().16b, #0
    .endr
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

    .section .data
    .balign 8
_keel_a64_smp_mmu:
    .quad 0
    .quad 0
    .quad 0
    .quad 0

    .section .bss
    .balign 8
_keel_saved_ksp:
    .quad 0

    .section .rodata
_keel_trap_msg:
    .asciz "[KEEL] TRAP aarch64\n"
