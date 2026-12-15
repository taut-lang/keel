/* Keel MCU32 Profile (`keel-mcu32`) — RISC-V 32-Bit (RV32IMAC) Ultra-Tiny Flash/SRAM Linker Script
 * Hard Footprint Budget: Flash (.text + .rodata) <= 6 KB, SRAM (.data + .bss + stack) <= 4 KiB (2,560 B).
 */
OUTPUT_ARCH(riscv)
ENTRY(_start)

MEMORY
{
    FLASH (rx)  : ORIGIN = 0x80000000, LENGTH = 64K
    SRAM  (rwx) : ORIGIN = 0x80010000, LENGTH = 16K
}

SECTIONS
{
    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > FLASH

    .rodata : ALIGN(4) {
        *(.rodata .rodata.* .srodata .srodata.*)
    } > FLASH

    .data : ALIGN(4) {
        *(.data .data.* .sdata .sdata.*)
    } > SRAM AT > FLASH

    .bss (NOLOAD) : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.* .sbss .sbss.* COMMON)
        . = ALIGN(8);
        __keel_mcu32_state_start = .;
        . += 512;
        __keel_mcu32_state_end = .;
        . = ALIGN(8);
        __stack_bottom = .;
        . += 2048;
        __stack_top = .;
        __bss_end = .;
    } > SRAM

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
        *(.riscv.attributes)
    }
}
