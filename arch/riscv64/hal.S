/* Keel Microkernel — RISC-V 64 Minimal Assembly HAL (255 LOC; M->S->U + Sv39 + ecall)
 * Target: QEMU `virt` (`-machine virt -bios none -nographic -kernel build/keel-riscv64.elf`)
 */

.macro RV_STORE_BOOT off, sym
    la      t1, \sym
    sd      t1, \off(t0)
.endm

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    csrr    t0, mhartid
    bnez    t0, _keel_park
    mv      s0, t0
    mv      s1, a1
    la      t0, _keel_m_trap
    csrw    mtvec, t0

    /* Zero kernel BSS and user BSS separately (preserving any initialized `.user.data`) */
    la      t0, __bss_start
    la      t1, __kbss_end
1:  bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:  la      t0, __ubss_start
    la      t1, __ubss_end
20: bgeu    t0, t1, 21f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       20b
21: la      sp, __stack_top

    /* PMP0 NAPOT all-RAM so Sv39 MMU enforces 4 KiB W^X + U/K isolation */
    li      t0, -1
    srli    t0, t0, 10
    csrw    pmpaddr0, t0
    li      t0, 0x1F
    csrw    pmpcfg0, t0

    /* Delegate synchronous exceptions (incl. U-mode ecall=8, page faults) to S-mode */
    li      t0, 0xFFFF
    csrw    medeleg, t0
    csrw    mideleg, zero
    csrw    mie, zero
    csrw    sie, zero
    csrw    satp, zero

    /* Drop M-mode -> S-mode via `mret` (MPP=01, FS=00 FP disabled [KEEL-07], MIE=0) */
    csrr    t0, mstatus
    li      t1, ~((3 << 11) | (3 << 13) | (1 << 3))
    and     t0, t0, t1
    li      t1, (1 << 11)
    or      t0, t0, t1
    csrw    mstatus, t0
    la      t0, _keel_smode_entry
    csrw    mepc, t0
    mret

_keel_smode_entry:
    la      t0, _keel_s_trap_entry
    csrw    stvec, t0
    csrw    sscratch, zero

    /* Populate 24-word `BootInfo` in `.bss` for Pure-Taut `keel_main` */
    la      t0, __keel_boot_info
    RV_STORE_BOOT   0, __keel_state_start
    la      t2, __keel_state_end
    sub     t2, t2, t1
    sd      t2, 8(t0)
    RV_STORE_BOOT  16, __pt_pool_start
    RV_STORE_BOOT  24, __kernel_text_start
    RV_STORE_BOOT  32, __kernel_text_end
    RV_STORE_BOOT  40, __kernel_rodata_start
    RV_STORE_BOOT  48, __kernel_rodata_end
    RV_STORE_BOOT  56, __kernel_data_start
    RV_STORE_BOOT  64, __kernel_data_end
    RV_STORE_BOOT  72, __user_text_start
    RV_STORE_BOOT  80, __user_text_end
    RV_STORE_BOOT  88, __user_rodata_start
    RV_STORE_BOOT  96, __user_rodata_end
    RV_STORE_BOOT 104, __user_data_start
    RV_STORE_BOOT 112, __user_data_end
    RV_STORE_BOOT 120, user_main
    RV_STORE_BOOT 128, __user_stack_top
    RV_STORE_BOOT 144, __kstack_guard_start
    RV_STORE_BOOT 152, __ustack_guard_start
    RV_STORE_BOOT 160, __user_scratch_start
    RV_STORE_BOOT 168, __frame_pool_start
    RV_STORE_BOOT 176, __frame_pool_end
    RV_STORE_BOOT 184, __user_scratch_end

    mv      a0, s0
    mv      a1, s1
    mv      a2, t0
    call    keel_main

    /* KEEL-01: If kernel returned KEEL_RET_PARK (`0x5041524B`), park CPU — NEVER power off! */
    li      t2, 0x5041524B
    beq     a0, t2, _keel_park

    /* Power off QEMU `virt` via SiFive finisher @ 0x100000 (ONLY on authorized SYS_HALT!) */
    li      t1, 0x100000
    bnez    a0, _keel_fail_exit
    li      t0, 0x5555
    sw      t0, 0(t1)
    j       _keel_park

_keel_fail_exit:
    slli    t0, a0, 16
    li      t2, 0x3333
    or      t0, t0, t2
    sw      t0, 0(t1)
    j       _keel_park

    .global keel_arch_enable_mmu
keel_arch_enable_mmu:
    srli    t0, a0, 12
    li      t1, 8
    slli    t1, t1, 60
    or      t0, t0, t1
    sfence.vma zero, zero
    csrw    satp, t0
    sfence.vma zero, zero
    csrr    a0, satp
    ret

    .global keel_arch_read_user_u8
keel_arch_read_user_u8:
    li      t0, (1 << 18)
    csrs    sstatus, t0
    lbu     a0, 0(a0)
    csrc    sstatus, t0
    ret

    .global keel_arch_write_user_u64
keel_arch_write_user_u64:
    li      t0, (1 << 18)
    csrs    sstatus, t0
    sd      a1, 0(a0)
    csrc    sstatus, t0
    ret

    .global keel_arch_write_user_u8
keel_arch_write_user_u8:
    li      t0, (1 << 18)
    csrs    sstatus, t0
    sb      a1, 0(a0)
    csrc    sstatus, t0
    ret

    .global keel_arch_enter_user
keel_arch_enter_user:
    addi    sp, sp, -112
    .set _ko, 0
    .irp r, ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    sd      \r, _ko(sp)
    .set _ko, _ko + 8
    .endr
    la      t0, _keel_saved_ksp
    sd      sp, 0(t0)
    csrw    sscratch, sp
    csrw    sepc, a0
    csrr    t0, sstatus
    /* KEEL-07: clear SPP (U-mode), SUM, SPIE, SIE, and FS=00 (disable FP in U-mode) */
    li      t1, ~((1 << 8) | (1 << 18) | (3 << 13) | (1 << 5) | (1 << 1))
    and     t0, t0, t1
    csrw    sstatus, t0
    mv      sp, a1
    mv      a0, a2
    .irp r, ra, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, t5, t6, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    li      \r, 0
    .endr
    sret

    .global keel_arch_enter_user_check_abi
keel_arch_enter_user_check_abi:
    /* RV64 Live Boot ABI Self-Test: verifies callee-saved s2..s11 preservation across `keel_arch_enter_user` */
    addi    sp, sp, -112
    .set _co, 0
    .irp r, ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    sd      \r, _co(sp)
    .set _co, _co + 8
    .endr
    mv      s0, a3
    li      s2, 0x11223344
    addi    s3, s2, 1
    addi    s4, s2, 2
    addi    s5, s2, 3
    addi    s6, s2, 4
    addi    s7, s2, 5
    addi    s8, s2, 6
    addi    s9, s2, 7
    addi    s10, s2, 8
    addi    s11, s2, 9
    call    keel_arch_enter_user
    li      t0, 0x11223344
    li      t1, 0
    .irp r, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    xor     t2, \r, t0
    or      t1, t1, t2
    addi    t0, t0, 1
    .endr
    bnez    t1, _keel_rv_abi_fail
    li      t1, 1
    j       _keel_rv_abi_done
_keel_rv_abi_fail:
    li      t1, 0
_keel_rv_abi_done:
    sd      t1, 0(s0)
    .set _co, 0
    .irp r, ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    ld      \r, _co(sp)
    .set _co, _co + 8
    .endr
    addi    sp, sp, 112
    ret

    .balign 4
_keel_s_trap_entry:
    csrrw   sp, sscratch, sp
    beqz    sp, _keel_s_fatal
    addi    sp, sp, -288
    .set _to, 0
    .irp r, a7, a0, a1, a2, a3, a4
    sd      \r, _to(sp)
    .set _to, _to + 8
    .endr
    .set _to, 80
    .irp r, ra, gp, tp, t0, t1, t2, s0, s1, a5, a6, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6
    sd      \r, _to(sp)
    .set _to, _to + 8
    .endr
    csrr    t0, sepc
    sd      t0, 48(sp)
    csrr    t0, scause
    sd      t0, 56(sp)
    csrr    t0, stval
    sd      t0, 64(sp)
    csrrw   t0, sscratch, zero
    sd      t0, 72(sp)
    /* KEEL-07: save sstatus across trap dispatch */
    csrr    t0, sstatus
    sd      t0, 280(sp)

    mv      a0, sp
    la      a1, __keel_boot_info
    call    keel_trap_dispatch
    bnez    a0, _keel_user_exit_to_kernel

    /* Restore sstatus (keeping SUM=0 and FS=00 enforced for U-mode) */
    ld      t0, 280(sp)
    li      t1, ~((1 << 18) | (3 << 13))
    and     t0, t0, t1
    csrw    sstatus, t0
    ld      t0, 48(sp)
    csrw    sepc, t0
    ld      t0, 72(sp)
    csrw    sscratch, t0
    .set _to, 0
    .irp r, a7, a0, a1, a2, a3, a4
    ld      \r, _to(sp)
    .set _to, _to + 8
    .endr
    .set _to, 80
    .irp r, ra, gp, tp, t0, t1, t2, s0, s1, a5, a6, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6
    ld      \r, _to(sp)
    .set _to, _to + 8
    .endr
    addi    sp, sp, 288
    csrrw   sp, sscratch, sp
    sret

_keel_user_exit_to_kernel:
    la      t0, _keel_saved_ksp
    ld      sp, 0(t0)
    .set _ko, 0
    .irp r, ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    ld      \r, _ko(sp)
    .set _ko, _ko + 8
    .endr
    addi    sp, sp, 112
    ret

    .balign 4
_keel_m_trap:
_keel_s_fatal:
    li      t1, 0x10000000
    la      t2, _keel_trap_msg
3:  lbu     t3, 0(t2)
    beqz    t3, 4f
    sb      t3, 0(t1)
    addi    t2, t2, 1
    j       3b
4:  li      a0, 0xEE
    j       _keel_fail_exit

_keel_park:
    wfi
    j       _keel_park

    /* Userspace hardware `ecall` trampoline (placed in U=1 `.user.text` page!) */
    .section .user.text, "ax"
    .global keel_ecall
    .type keel_ecall, @function
keel_ecall:
    mv      a7, a0
    mv      a0, a1
    mv      a1, a2
    mv      a2, a3
    mv      a3, a4
    mv      a4, a5
    ecall
    ret

    .section .bss
    .balign 8
_keel_saved_ksp:
    .quad 0

    .section .rodata
_keel_trap_msg:
    .asciz "[KEEL] TRAP riscv64\n"
