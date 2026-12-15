/* Keel MCU32 Profile (`keel-mcu32`) — RISC-V 32-Bit (RV32IMAC) Ultra-Tiny Startup HAL
 * Target: QEMU `virt` (`-machine virt -bios none -nographic -m 4M -kernel build/keel-mcu32-riscv32.elf`)
 * Static SRAM budget: <= 4 KiB (512 B state arena + 2,048 B 16-byte-aligned stack = 2,560 B default; ZERO RamFS, ZERO MMU!).
 */

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    csrr    t0, mhartid
    bnez    t0, _keel_mcu32_park
    la      t0, _keel_mcu32_trap
    csrw    mtvec, t0
    csrw    mie, zero

    /* Relocate initialized `.data`/`.sdata` from Flash LMA to SRAM VMA */
    la      t0, __data_start
    la      t1, __data_end
    la      t2, __data_load
1:  bgeu    t0, t1, 2f
    lw      t3, 0(t2)
    sw      t3, 0(t0)
    addi    t0, t0, 4
    addi    t2, t2, 4
    j       1b

    /* Zero static SRAM `.bss` (512 B arena + 2 KiB stack) */
2:  la      t0, __bss_start
    la      t1, __bss_end
3:  bgeu    t0, t1, 4f
    sw      zero, 0(t0)
    addi    t0, t0, 4
    j       3b
4:  la      sp, __stack_top

    /* Invoke Pure-Taut `keel_mcu32_main(arch_id=1, uart_base=0x10000000, arena_addr, arena_bytes, sram_bytes)` */
    li      a0, 1
    li      a1, 0x10000000
    la      a2, __keel_mcu32_state_start
    la      t2, __keel_mcu32_state_end
    sub     a3, t2, a2
    la      t0, __sram_start
    la      t1, __sram_end
    sub     a4, t1, t0
    call    keel_mcu32_main

    /* Clean QEMU `virt` poweroff via SiFive test finisher @ 0x100000 */
    li      t1, 0x100000
    bnez    a0, _keel_mcu32_fail
    li      t0, 0x5555
    sw      t0, 0(t1)
    j       _keel_mcu32_park

_keel_mcu32_fail:
    slli    t0, a0, 16
    li      t2, 0x3333
    or      t0, t0, t2
    sw      t0, 0(t1)
    j       _keel_mcu32_park

    .balign 4
_keel_mcu32_trap:
    li      t1, 0x10000000
    la      t2, _keel_mcu32_trap_msg
5:  lbu     t3, 0(t2)
    beqz    t3, 6f
    sb      t3, 0(t1)
    addi    t2, t2, 1
    j       5b
6:  li      a0, 0xEE
    li      t1, 0x100000
    j       _keel_mcu32_fail

_keel_mcu32_park:
    wfi
    j       _keel_mcu32_park

    .section .rodata.trap, "a"
_keel_mcu32_trap_msg:
    .asciz "[KEEL-MCU32] TRAP riscv32\n"
