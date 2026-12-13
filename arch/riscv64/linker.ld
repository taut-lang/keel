/* Keel Microkernel — RISC-V 64 QEMU `virt` Linker Script (entry 0x8000_0000) */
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

    .rodata : ALIGN(4096) {
        *(.rodata .rodata.* .srodata .srodata.*)
    }

    .data : ALIGN(4096) {
        *(.data .data.* .sdata .sdata.*)
    }

    .bss : ALIGN(4096) {
        . = ALIGN(8);
        __bss_start = .;
        *(.bss .bss.* .sbss .sbss.* COMMON)
        . = ALIGN(4096);
        __keel_state_start = .;
        . += 16384;
        __keel_state_end = .;
        . = ALIGN(16);
        __stack_bottom = .;
        . += 65536;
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
