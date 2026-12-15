/* Keel MCU32 Profile (`keel-mcu32`) — ARM Cortex-M4 (Thumb-2 / ARMv7E-M) Ultra-Tiny Startup HAL
 * Target: QEMU `mps2-an386` (`-machine mps2-an386 -nographic -semihosting-config enable=on,target=native`)
 * Genuine Harvard Flash XIP @ 0x0000_0000 + SRAM @ 0x2000_0000 (512 B state + 2,048 B stack = 2,560 B default!).
 * Vector table populates all 16 architectural Cortex-M4 entries + all 32 MPS2-AN386 external IRQ vectors (48 total, 256B aligned).
 */

    .syntax unified
    .cpu cortex-m4
    .thumb

    .section .vectors, "a"
    .balign 256
    .global _vectors
_vectors:
    /* 16 Architectural Cortex-M4 System Exceptions (0x00..0x3C) */
    .word   __stack_top
    .word   Reset_Handler
    .word   Default_Fault_Handler   /* NMI */
    .word   Default_Fault_Handler   /* HardFault */
    .word   Default_Fault_Handler   /* MemManage */
    .word   Default_Fault_Handler   /* BusFault */
    .word   Default_Fault_Handler   /* UsageFault */
    .word   0
    .word   0
    .word   0
    .word   0
    .word   Default_Fault_Handler   /* SVCall */
    .word   Default_Fault_Handler   /* DebugMon */
    .word   0
    .word   Default_Fault_Handler   /* PendSV */
    .word   Default_Fault_Handler   /* SysTick */
    /* 32 MPS2-AN386 CMSDK External Interrupts (IRQ0..IRQ31, 0x40..0xBC) */
    .rept   32
    .word   Default_Fault_Handler
    .endr

    .section .text.entry, "ax"
    .global Reset_Handler
    .thumb_func
Reset_Handler:
    /* Relocate initialized `.data` from Flash LMA to SRAM VMA */
    ldr     r0, =__data_start
    ldr     r1, =__data_end
    ldr     r2, =__data_load
1:  cmp     r0, r1
    bhs     2f
    ldr     r3, [r2], #4
    str     r3, [r0], #4
    b       1b

    /* Zero static SRAM `.bss` (512 B arena + 2 KiB stack) */
2:  ldr     r0, =__bss_start
    ldr     r1, =__bss_end
    movs    r2, #0
3:  cmp     r0, r1
    bhs     4f
    str     r2, [r0], #4
    b       3b

    /* Enable CMSDK APB UART0 TX (CTRL @ 0x4000_4008 |= 1) */
4:  ldr     r1, =0x40004000
    movs    r0, #1
    str     r0, [r1, #8]

    /* Invoke Pure-Taut `keel_mcu32_main(arch_id=2, uart_base=0x40004000, arena_addr, arena_bytes, sram_bytes)`
     * AAPCS32: 5th arg (`sram_bytes`) passed at `[sp, #0]` with 8-byte stack alignment preserved! */
    ldr     r0, =__sram_start
    ldr     r1, =__sram_end
    subs    r4, r1, r0
    sub     sp, sp, #8
    str     r4, [sp, #0]
    movs    r0, #2
    ldr     r1, =0x40004000
    ldr     r2, =__keel_mcu32_state_start
    ldr     r3, =__keel_mcu32_state_end
    subs    r3, r3, r2
    bl      keel_mcu32_main
    add     sp, sp, #8

    /* Clean QEMU exit via ARM Semihosting SYS_EXIT_EXTENDED (0x20): {0x20026, rc} */
_keel_mcu32_semi_exit:
    sub     sp, sp, #8
    ldr     r2, =0x20026
    str     r2, [sp, #0]
    str     r0, [sp, #4]
    movs    r0, #0x20
    mov     r1, sp
    bkpt    #0xAB
5:  wfi
    b       5b

    .thumb_func
Default_Fault_Handler:
    ldr     r1, =0x40004000
    movs    r0, #1
    str     r0, [r1, #8]
    ldr     r2, =_keel_mcu32_trap_msg
6:  ldrb    r3, [r2], #1
    cbz     r3, 7f
    str     r3, [r1, #0]
    b       6b
7:  movs    r0, #0xEE
    b       _keel_mcu32_semi_exit

    .section .rodata.trap, "a"
_keel_mcu32_trap_msg:
    .asciz "[KEEL-MCU32] TRAP armv7em\n"
