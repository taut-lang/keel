/* Keel MCU32 Profile (`keel-mcu32`) — ARM Cortex-M4 (Thumb-2 / ARMv7E-M) Harvard Flash/SRAM Linker Script
 * Genuine Flash XIP @ 0x0000_0000 (64 KB) + SRAM @ 0x2000_0000 (16 KB).
 * Hard Footprint Budgets Enforced by Linker ASSERTs:
 *   - Complete Flash load image (.vectors + .text + .rodata + .data LMA + alignment): <= 6,144 bytes (6 KB)
 *   - Complete SRAM extent (.data + .bss + alignment + 512 B arena + 2 KiB stack): <= 4,096 bytes (4 KiB)
 *   - ARMv7-M VTOR 256-byte vector alignment & AAPCS32 8-byte stack alignment enforced!
 */
ENTRY(Reset_Handler)

MEMORY
{
    FLASH (rx)  : ORIGIN = 0x00000000, LENGTH = 64K
    SRAM  (rwx) : ORIGIN = 0x20000000, LENGTH = 16K
}

SECTIONS
{
    __flash_start = ORIGIN(FLASH);

    .text : {
        KEEP(*(.vectors))
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > FLASH

    .rodata : ALIGN(4) {
        *(.rodata .rodata.*)
    } > FLASH

    __sram_start = ORIGIN(SRAM);
    __data_load = LOADADDR(.data);

    .data : ALIGN(4) {
        __data_start = .;
        *(.data .data.*)
        . = ALIGN(4);
        __data_end = .;
    } > SRAM AT > FLASH

    __flash_end = LOADADDR(.data) + SIZEOF(.data);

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
        . = ALIGN(4);
        __bss_end = .;
    } > SRAM

    __sram_end = __stack_top;
    __sram_used = __sram_end - __sram_start;

    /DISCARD/ : {
        *(.ARM.exidx*)
        *(.ARM.extab*)
        *(.comment)
        *(.eh_frame*)
        *(.note*)
        *(.ARM.attributes)
    }
}

ASSERT((_vectors & 255) == 0, "ARMv7-M VTOR violation: _vectors must be 256-byte aligned")
ASSERT((__stack_top & 7) == 0, "AAPCS32 ABI violation: __stack_top must be 8-byte aligned")
ASSERT((__data_start & 3) == 0 && (__data_end & 3) == 0, "ARMv7E-M .data bounds must be 4-byte aligned")
ASSERT((__bss_start & 3) == 0 && (__bss_end & 3) == 0, "ARMv7E-M .bss bounds must be 4-byte aligned")
ASSERT((__flash_end - __flash_start) <= 6144, "MCU32 hard Flash budget exceeded (> 6144 bytes)")
ASSERT((__sram_end - __sram_start) <= 4096, "MCU32 hard SRAM budget exceeded (> 4096 bytes)")
