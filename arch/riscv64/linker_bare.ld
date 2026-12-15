/* Keel Bare Profile (Tier 1: `keel-bare`) — RISC-V 64 Minimal Flat-Physical Linker Script
 * Zero MMU page tables, zero `.user.*`, zero 1 MiB `.frame.pool`, compact flat image @ 0x8000_0000.
 */
OUTPUT_ARCH(riscv)
ENTRY(_start)

SECTIONS
{
    . = 0x80000000;

    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    }

    .rodata : ALIGN(16) {
        *(.rodata .rodata.* .srodata .srodata.*)
    }

    .data : ALIGN(16) {
        *(.data .data.* .sdata .sdata.*)
    }

    .bss (NOLOAD) : ALIGN(16) {
        . = ALIGN(8);
        __bss_start = .;
        *(.bss .bss.* .sbss .sbss.* COMMON)
        . = ALIGN(16);
        __keel_state_start = .;
        . += 8192;
        __keel_state_end = .;
        . = ALIGN(16);
        __stack_bottom = .;
        . += 16384;
        __stack_top = .;
        . = ALIGN(8);
        __bss_end = .;
    }

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
    }
}
