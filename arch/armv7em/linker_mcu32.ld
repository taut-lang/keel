/* Keel MCU32 Profile (`keel-mcu32`) — ARM Cortex-M4 (Thumb-2 / ARMv7E-M) Harvard Flash/SRAM Linker Script
 * Genuine Flash XIP @ 0x0000_0000 (64 KB) + SRAM @ 0x2000_0000 (16 KB).
 * Hard Footprint Budget: Flash (.text + .rodata) <= 6 KB, SRAM (.data + .bss + stack) <= 4 KiB (2,560 B).
 */
ENTRY(Reset_Handler)

MEMORY
{
    FLASH (rx)  : ORIGIN = 0x00000000, LENGTH = 64K
    SRAM  (rwx) : ORIGIN = 0x20000000, LENGTH = 16K
}

SECTIONS
{
    .text : {
        KEEP(*(.vectors))
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > FLASH

    .rodata : ALIGN(4) {
        *(.rodata .rodata.*)
    } > FLASH

    __data_load = LOADADDR(.data);
    .data : ALIGN(4) {
        __data_start = .;
        *(.data .data.*)
        . = ALIGN(4);
        __data_end = .;
    } > SRAM AT > FLASH

    .bss (NOLOAD) : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.* COMMON)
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
        *(.ARM.exidx*)
        *(.ARM.extab*)
        *(.comment)
        *(.eh_frame*)
        *(.note*)
        *(.ARM.attributes)
    }
}
