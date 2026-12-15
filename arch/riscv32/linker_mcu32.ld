/* Keel MCU32 Profile (`keel-mcu32`) — RISC-V 32-Bit (RV32IMAC) Ultra-Tiny Flash/SRAM Linker Script
 * Hard Footprint Budgets Enforced by BOTH MEMORY Region Ceilings AND Linker ASSERTs:
 *   - FLASH MEMORY region capped at 6,144 bytes (6 KB): even orphan sections cannot exceed 6 KB!
 *   - SRAM  MEMORY region capped at 4,096 bytes (4 KiB): even orphan `.noinit` sections cannot exceed 4 KiB!
 *   - RISC-V ILP32 psABI §2.1: 16-byte stack alignment guaranteed regardless of extra static storage!
 */
OUTPUT_ARCH(riscv)
ENTRY(_start)

MEMORY
{
    FLASH (rx)  : ORIGIN = 0x80000000, LENGTH = 6144
    SRAM  (rwx) : ORIGIN = 0x80010000, LENGTH = 4096
}

SECTIONS
{
    __flash_start = ORIGIN(FLASH);

    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    } > FLASH

    .rodata : ALIGN(4) {
        *(.rodata .rodata.* .srodata .srodata.*)
    } > FLASH

    __sram_start = ORIGIN(SRAM);
    __data_load = LOADADDR(.data);

    .data : ALIGN(4) {
        __data_start = .;
        *(.data .data.* .sdata .sdata.*)
        . = ALIGN(4);
        __data_end = .;
    } > SRAM AT > FLASH

    __flash_end = LOADADDR(.data) + SIZEOF(.data);

    .bss (NOLOAD) : ALIGN(4) {
        __bss_start = .;
        *(.bss .bss.* .sbss .sbss.* COMMON)
        . = ALIGN(8);
        __keel_mcu32_state_start = .;
        . += 512;
        __keel_mcu32_state_end = .;
        . = ALIGN(16);
        __stack_bottom = .;
        . += 2048;
        __stack_top = .;
        . = ALIGN(4);
        __bss_end = .;
    } > SRAM

    __sram_end = __stack_top;
    __sram_used = __sram_end - __sram_start;

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
        *(.riscv.attributes)
    }
}

ASSERT((__stack_top & 15) == 0, "RV32ILP32 ABI violation: __stack_top must be 16-byte aligned")
ASSERT((__data_start & 3) == 0 && (__data_end & 3) == 0, "RV32 .data bounds must be 4-byte aligned")
ASSERT((__bss_start & 3) == 0 && (__bss_end & 3) == 0, "RV32 .bss bounds must be 4-byte aligned")
ASSERT((__flash_end - __flash_start) <= 6144, "MCU32 hard Flash budget exceeded (> 6144 bytes)")
ASSERT((__sram_end - __sram_start) <= 4096, "MCU32 hard SRAM budget exceeded (> 4096 bytes)")
