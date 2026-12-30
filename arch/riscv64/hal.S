/* Keel Microkernel — RISC-V 64 Minimal Hardware-Mandatory Assembly Stubs (70/30 Formal Arch)
 * All CSR encodings (`satp`, `sstatus`, `scause`) & frame layouts (`Rv64KernelSaveAbi=112B`,
 * `Rv64TrapFrameAbi=288B`) are formally verified in Pure Taut (`arch/riscv64.taut`, `arch/layout.taut`).
 * Assembled natively by `kova as` (zero Clang!) for QEMU `virt`.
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
    beqz    t0, _keel_bsp_start
    li      t1, 4
    bgeu    t0, t1, _keel_park
    j       _keel_rv64_secondary_wait

_keel_bsp_start:
    mv      s0, t0
    mv      s1, a1
    la      t0, _keel_mscratch
    csrw    mscratch, t0
    la      t0, _keel_m_trap
    csrw    mtvec, t0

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

    /* PMP0 open for S-mode Sv39 4 KiB W^X + U/K isolation; delegate sync traps to S-mode */
    li      t0, -1
    srli    t0, t0, 10
    csrw    pmpaddr0, t0
    li      t0, 0x1F
    csrw    pmpcfg0, t0
    li      t0, 0xFFFF
    csrw    medeleg, t0
    li      t0, 2
    csrw    mideleg, t0
    li      t0, 8
    csrw    mie, t0
    li      t0, 2
    csrw    sie, t0
    csrw    satp, zero

    /* M-mode -> S-mode drop via `mret` (matches `rv64_mstatus_drop_to_smode` in `arch/riscv64.taut`) */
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
    li      t0, 2
    csrw    sie, t0
    csrc    sip, t0

    /* Populate `BootInfoAbi` (192B, verified by `arch/layout.taut`) */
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

    li      t2, 0x5041524B
    beq     a0, t2, _keel_park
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

    /* Write Pure-Taut verified `satp` (`Rv64Satp.sv39`) and flush TLB */
    .global keel_arch_enable_mmu
keel_arch_enable_mmu:
    sfence.vma zero, zero
    csrw    satp, a0
    sfence.vma zero, zero
    csrr    a0, satp
    ret

    .global keel_arch_read_sstatus
keel_arch_read_sstatus:
    csrr    a0, sstatus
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

    /* `keel_arch_enter_user(entry=a0, usp=a1, arg0=a2, verified_sstatus=a3)` */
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
    csrw    sstatus, a3
    mv      sp, a1
    mv      a0, a2
    .irp r, ra, a1, a2, a3, a4, a5, a6, a7, t0, t1, t2, t3, t4, t5, t6, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    li      \r, 0
    .endr
    sret

    /* `keel_arch_enter_user_check_abi(entry=a0, usp=a1, arg0=a2, verified_sstatus=a3, ok_out=a4)` */
    .global keel_arch_enter_user_check_abi
keel_arch_enter_user_check_abi:
    addi    sp, sp, -112
    .set _co, 0
    .irp r, ra, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11
    sd      \r, _co(sp)
    .set _co, _co + 8
    .endr
    mv      s0, a4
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

    /* `Rv64TrapFrameAbi` (288B): `sstatus` @ 280 is sanitized in Pure Taut before `sret` */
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
    csrr    t0, sstatus
    sd      t0, 280(sp)

    mv      a0, sp
    la      a1, __keel_boot_info
    call    keel_trap_dispatch
    bnez    a0, _keel_user_exit_to_kernel

    ld      t0, 280(sp)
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
    csrrw   t0, mscratch, t0
    beqz    t0, _keel_s_fatal
    sd      t1, 0(t0)
    sd      t2, 8(t0)
    sd      t3, 16(t0)
    csrr    t1, mcause
    li      t2, 1
    slli    t2, t2, 63
    ori     t2, t2, 3
    bne     t1, t2, _keel_s_fatal
    /* Hardware CLINT MSIP -> clear MSIP(hart) and inject S-mode SSIP */
    csrr    t2, mhartid
    li      t3, 0x02000000
    slli    t2, t2, 2
    add     t3, t3, t2
    sw      zero, 0(t3)
    li      t2, 2
    csrs    mip, t2
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    ld      t3, 16(t0)
    csrrw   t0, mscratch, t0
    mret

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

_keel_rv64_secondary_wait:
    mv      s0, t0
    la      t1, _keel_mscratch
    slli    t2, s0, 6
    add     t1, t1, t2
    csrw    mscratch, t1
    la      t1, _keel_m_trap
    csrw    mtvec, t1
    li      t1, 8
    csrw    mie, t1
_keel_rv64_sec_poll:
    la      t1, _keel_smp_release_slots
    slli    t2, s0, 3
    add     t1, t1, t2
    ld      t3, 0(t1)
    fence   r, rw
    bnez    t3, _keel_rv64_sec_go
    wfi
    j       _keel_rv64_sec_poll
_keel_rv64_sec_go:
    li      t1, 0x02000000
    slli    t2, s0, 2
    add     t1, t1, t2
    sw      zero, 0(t1)
    li      t0, -1
    srli    t0, t0, 10
    csrw    pmpaddr0, t0
    li      t0, 0x1F
    csrw    pmpcfg0, t0
    li      t0, 0xFFFF
    csrw    medeleg, t0
    li      t0, 2
    csrw    mideleg, t0
    li      t0, 8
    csrw    mie, t0
    li      t0, 2
    csrw    sie, t0
    csrw    satp, zero
    /* Disjoint per-CPU kernel stack top: guard0 + 32768 + cpu_id * 12288 */
    la      sp, __kstack_guard_start
    li      t1, 32768
    add     sp, sp, t1
    slli    t1, s0, 13
    add     sp, sp, t1
    slli    t1, s0, 12
    add     sp, sp, t1
    csrr    t0, mstatus
    li      t1, ~((3 << 11) | (3 << 13) | (1 << 3))
    and     t0, t0, t1
    li      t1, (1 << 11)
    or      t0, t0, t1
    csrw    mstatus, t0
    la      t0, _keel_rv64_sec_smode
    csrw    mepc, t0
    mret

_keel_rv64_sec_smode:
    la      t0, _keel_s_trap_entry
    csrw    stvec, t0
    csrw    sscratch, zero
    li      t0, 2
    csrw    sie, t0
    csrc    sip, t0
    la      t0, _keel_smp_satp
    ld      t1, 0(t0)
    sfence.vma zero, zero
    csrw    satp, t1
    sfence.vma zero, zero
    mv      a0, s0
    mv      a1, sp
    la      a2, __keel_boot_info
    call    keel_secondary_main
    j       _keel_park

    .global keel_arch_smp_start_cpu
keel_arch_smp_start_cpu:
    beqz    a0, 1f
    li      t0, 4
    bgeu    a0, t0, 1f
    la      t1, _keel_smp_satp
    sd      a1, 0(t1)
    fence   rw, rw
    la      t1, _keel_smp_release_slots
    slli    t2, a0, 3
    add     t1, t1, t2
    li      t3, 1
    sd      t3, 0(t1)
    fence   rw, rw
    li      t1, 0x02000000
    slli    t2, a0, 2
    add     t1, t1, t2
    sw      t3, 0(t1)
    fence   rw, rw
    li      a0, 0
    ret
1:  li      a0, 1
    ret

    .global keel_arch_smp_send_ipi
keel_arch_smp_send_ipi:
    li      t0, 4
    bgeu    a0, t0, 1f
    fence   rw, rw
    li      t1, 0x02000000
    slli    t2, a0, 2
    add     t1, t1, t2
    li      t3, 1
    sw      t3, 0(t1)
    fence   rw, rw
    li      a0, 0
    ret
1:  li      a0, 1
    ret

    .global keel_arch_smp_poll_ipi
keel_arch_smp_poll_ipi:
    csrr    t1, sip
    andi    t1, t1, 2
    beqz    t1, 1f
    li      t0, 2
    csrc    sip, t0
    li      a0, 1
    ret
1:  li      a0, 0
    ret

    .global keel_arch_smp_wait_ipi
keel_arch_smp_wait_ipi:
    csrr    t1, sip
    andi    t1, t1, 2
    bnez    t1, 1f
    wfi
    csrr    t1, sip
    andi    t1, t1, 2
1:  beqz    t1, 2f
    li      t0, 2
    csrc    sip, t0
    li      a0, 1
    ret
2:  li      a0, 0
    ret

    .global keel_arch_smp_tlb_flush_local
keel_arch_smp_tlb_flush_local:
    beqz    a0, 1f
    sfence.vma a0, zero
    j       2f
1:  sfence.vma zero, zero
2:  fence   rw, rw
    csrr    a0, satp
    ret

    .global keel_arch_smp_read_sp
keel_arch_smp_read_sp:
    mv      a0, sp
    ret

    .global keel_arch_smp_pause
keel_arch_smp_pause:
    nop
    nop
    nop
    nop
    ret

_keel_park:
    wfi
    j       _keel_park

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

    .section .data
    .balign 64
_keel_mscratch:
    .space 256
_keel_smp_satp:
    .quad 0
_keel_smp_release_slots:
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
    .asciz "[KEEL] TRAP riscv64\n"
