/* Keel Microkernel — AArch64 Minimal Assembly HAL (< 100 LOC)
 * Target: QEMU `virt` (`-machine virt -cpu cortex-a72 -nographic -kernel build/keel-aarch64.elf`)
 * Entry:  0x4008_0000 (EL1)
 * UART:   ARM PL011 @ 0x0900_0000
 * Exit:   PSCI 0.2 SYSTEM_OFF (`hvc #0`, x0 = 0x8400_0008)
 */

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    /* Park secondary CPUs if SMP > 1 */
    mrs     x1, mpidr_el1
    and     x20, x1, #0xFF
    cbnz    x20, _keel_park

    /* Preserve DTB address (x0) in x19 */
    mov     x19, x0

    /* Enable FP/SIMD access at EL1 (CPACR_EL1.FPEN = 0b11) */
    mrs     x1, cpacr_el1
    orr     x1, x1, #(3 << 20)
    msr     cpacr_el1, x1
    isb

    /* Install 2048-byte-aligned fail-closed EL1 vector table */
    adrp    x1, _keel_vectors
    add     x1, x1, :lo12:_keel_vectors
    msr     vbar_el1, x1
    isb

    /* Zero .bss (including __keel_state and boot stack) */
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    adrp    x2, __bss_end
    add     x2, x2, :lo12:__bss_end
1:
    cmp     x1, x2
    b.hs    2f
    str     xzr, [x1], #8
    b       1b
2:
    /* Set 16-byte-aligned 64 KiB kernel boot stack */
    adrp    x1, __stack_top
    add     x1, x1, :lo12:__stack_top
    mov     sp, x1

    /* Call Pure-Taut `@mem.no_heap` kernel:
     *   keel_main(cpu_id, dtb_addr, kmem_base, kmem_bytes) -> UInt64 */
    mov     x0, x20
    mov     x1, x19
    adrp    x2, __keel_state_start
    add     x2, x2, :lo12:__keel_state_start
    adrp    x3, __keel_state_end
    add     x3, x3, :lo12:__keel_state_end
    sub     x3, x3, x2
    bl      keel_main

    /* Clean QEMU `virt` shutdown via PSCI 0.2 SYSTEM_OFF (0x8400_0008) */
_keel_poweroff:
    movz    x0, #0x0008
    movk    x0, #0x8400, lsl #16
    hvc     #0

_keel_park:
    wfe
    b       _keel_park

_keel_trap_common:
    /* Emit '[KEEL] TRAP aarch64\n' to PL011 @ 0x0900_0000 and power off */
    movz    x1, #0x0900, lsl #16
    adrp    x2, _keel_trap_msg
    add     x2, x2, :lo12:_keel_trap_msg
3:
    ldrb    w3, [x2], #1
    cbz     w3, _keel_poweroff
    str     w3, [x1]
    b       3b

    .balign 2048
_keel_vectors:
    .rept 16
    b       _keel_trap_common
    .balign 128
    .endr

    .section .rodata
_keel_trap_msg:
    .asciz "[KEEL] TRAP aarch64\n"
