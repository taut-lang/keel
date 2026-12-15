/* Keel Bare Profile (Tier 1: `keel-bare`) — RISC-V 64 Minimal Flat-Physical Assembly HAL
 * Zero MMU, zero page tables, zero privilege-ring drop, zero user sections!
 * Target: QEMU `virt` (`-machine virt -bios none -nographic -kernel build/keel-bare-riscv64.elf`)
 */

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    csrr    t0, mhartid
    bnez    t0, _keel_bare_park
    mv      s0, t0
    mv      s1, a1
    la      t0, _keel_bare_trap
    csrw    mtvec, t0
    csrw    mie, zero

    /* Zero flat static `.bss` (8 KiB arena + 16 KiB stack) */
    la      t0, __bss_start
    la      t1, __bss_end
1:  bgeu    t0, t1, 2f
    sd      zero, 0(t0)
    addi    t0, t0, 8
    j       1b
2:  la      sp, __stack_top

    /* Invoke Pure-Taut Tier-1 `keel_bare_main(cpu_id, dtb, arena_addr, arena_bytes)` */
    mv      a0, s0
    mv      a1, s1
    la      a2, __keel_state_start
    la      t2, __keel_state_end
    sub     a3, t2, a2
    call    keel_bare_main

    /* Clean QEMU `virt` poweroff via SiFive finisher @ 0x100000 */
    li      t1, 0x100000
    bnez    a0, _keel_bare_fail_exit
    li      t0, 0x5555
    sw      t0, 0(t1)
    j       _keel_bare_park

_keel_bare_fail_exit:
    li      t1, 0x100000
    slli    t0, a0, 16
    li      t2, 0x3333
    or      t0, t0, t2
    sw      t0, 0(t1)
    j       _keel_bare_park

    .balign 4
_keel_bare_trap:
    li      t1, 0x10000000
    la      t2, _keel_bare_trap_msg
3:  lbu     t3, 0(t2)
    beqz    t3, 4f
    sb      t3, 0(t1)
    addi    t2, t2, 1
    j       3b
4:  li      a0, 0xEE
    j       _keel_bare_fail_exit

_keel_bare_park:
    wfi
    j       _keel_bare_park

    .section .rodata
_keel_bare_trap_msg:
    .asciz "[KEEL-BARE] TRAP riscv64\n"
