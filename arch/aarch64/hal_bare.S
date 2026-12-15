/* Keel Bare Profile (Tier 1: `keel-bare`) — AArch64 Minimal Flat-Physical Assembly HAL
 * Zero MMU (`SCTLR_EL1.M == 0`), zero page tables, zero EL0 drop, zero user sections!
 * Target: QEMU `virt` (`-machine virt -cpu cortex-a72 -nographic -kernel build/keel-bare-aarch64.elf`)
 */

    .section .text.entry, "ax"
    .global _start
    .type _start, @function
_start:
    mrs     x1, mpidr_el1
    and     x20, x1, #0xFF
    cbnz    x20, _keel_bare_park
    mov     x19, x0

    /* Enable FP/SIMD for standard AArch64 ABI codegen; select SP_EL1 */
    mov     x1, #(3 << 20)
    msr     cpacr_el1, x1
    isb
    msr     spsel, #1

    adrp    x1, _keel_bare_vectors
    add     x1, x1, :lo12:_keel_bare_vectors
    msr     vbar_el1, x1
    isb

    /* Zero flat static `.bss` (8 KiB arena + 16 KiB stack) */
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    adrp    x2, __bss_end
    add     x2, x2, :lo12:__bss_end
1:  cmp     x1, x2
    b.hs    2f
    str     xzr, [x1], #8
    b       1b
2:  adrp    x1, __stack_top
    add     x1, x1, :lo12:__stack_top
    mov     sp, x1

    /* Invoke Pure-Taut Tier-1 `keel_bare_main(cpu_id, dtb, arena_addr, arena_bytes)` */
    mov     x0, x20
    mov     x1, x19
    adrp    x2, __keel_state_start
    add     x2, x2, :lo12:__keel_state_start
    adrp    x3, __keel_state_end
    add     x3, x3, :lo12:__keel_state_end
    sub     x3, x3, x2
    bl      keel_bare_main

    /* Clean QEMU `virt` shutdown via PSCI 0.2 SYSTEM_OFF */
_keel_bare_poweroff:
    movz    x0, #0x0008
    movk    x0, #0x8400, lsl #16
    hvc     #0

_keel_bare_park:
    wfe
    b       _keel_bare_park

_keel_bare_trap_fatal:
    movz    x1, #0x0900, lsl #16
    adrp    x2, _keel_bare_trap_msg
    add     x2, x2, :lo12:_keel_bare_trap_msg
3:  ldrb    w3, [x2], #1
    cbz     w3, _keel_bare_poweroff
    str     w3, [x1]
    b       3b

    .balign 2048
_keel_bare_vectors:
    .rept 16
    b       _keel_bare_trap_fatal
    .balign 128
    .endr

    .section .rodata
_keel_bare_trap_msg:
    .asciz "[KEEL-BARE] TRAP aarch64\n"
