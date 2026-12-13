/* Keel Microkernel — RISC-V 64 Minimal Assembly HAL (< 85 LOC)
 * Target: QEMU `virt` (`-machine virt -bios none -nographic -kernel build/keel-riscv64.elf`)
 * Entry:  0x8000_0000 (M-mode with `-bios none`)
 * UART:   NS16550A @ 0x1000_0000
 * Exit:   SiFive test finisher @ 0x100000 (0x5555 = PASS exit 0, (code<<16)|0x3333 = FAIL)
 */

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    /* Park secondary harts if SMP > 1 */
    csrr    t0, mhartid
    bnez    t0, _keel_park

    /* Save boot arguments (hart_id in s0, dtb_addr in s1) */
    mv      s0, t0
    mv      s1, a1

    /* Install fail-closed trap handler */
    la      t0, _keel_trap_vector
    csrw    mtvec, t0

    /* Zero .bss (including __keel_state and stack) */
    la      t0, __bss_start
    la      t1, __bss_end
1:
    bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:
    /* Set 16-byte-aligned 64 KiB kernel boot stack */
    la      sp, __stack_top

    /* Call Pure-Taut `@mem.no_heap` kernel:
     *   keel_main(cpu_id, dtb_addr, kmem_base, kmem_bytes) -> UInt64 */
    mv      a0, s0
    mv      a1, s1
    la      a2, __keel_state_start
    la      t0, __keel_state_end
    sub     a3, t0, a2
    call    keel_main

    /* Power off QEMU `virt` via SiFive test finisher @ 0x100000 */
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

    .balign 4
_keel_trap_vector:
    /* Emit '[KEEL] TRAP\n' to NS16550A @ 0x1000_0000 and exit with FAIL status */
    li      t1, 0x10000000
    la      t2, _keel_trap_msg
3:
    lbu     t3, 0(t2)
    beqz    t3, 4f
    sb      t3, 0(t1)
    addi    t2, t2, 1
    j       3b
4:
    li      a0, 0xEE
    j       _keel_fail_exit

_keel_park:
    wfi
    j       _keel_park

    .section .rodata
_keel_trap_msg:
    .asciz "[KEEL] TRAP riscv64\n"
