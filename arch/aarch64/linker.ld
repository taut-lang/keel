/* Keel Microkernel — AArch64 QEMU `virt` Linker Script (M1: 4 KiB W^X + EL1/EL0 Isolation)
 * Entry: 0x4008_0000 (EL1, enables Stage-1 TTBR0 MMU + drops to EL0)
 */
OUTPUT_ARCH(aarch64)
ENTRY(_start)

SECTIONS
{
    . = 0x40080000;

    /* Kernel executable text (EL1 RO, PXN=0, UXN=1) */
    __kernel_text_start = .;
    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(EXCLUDE_FILE(*user-*.o) .text .text.*)
    }
    . = ALIGN(4096);
    __kernel_text_end = .;

    /* Kernel read-only data (EL1 RO, PXN=1, UXN=1) */
    __kernel_rodata_start = .;
    .rodata : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .rodata .rodata.*)
    }
    . = ALIGN(4096);
    __kernel_rodata_end = .;

    /* Userspace executable text (EL0/EL1 RO, PXN=1, UXN=0) */
    __user_text_start = .;
    .user.text : ALIGN(4096) {
        KEEP(*(.user.text))
        *user-*.o(.text .text.*)
    }
    . = ALIGN(4096);
    __user_text_end = .;

    /* Userspace read-only data (EL0/EL1 RO, PXN=1, UXN=1) */
    __user_rodata_start = .;
    .user.rodata : ALIGN(4096) {
        KEEP(*(.user.rodata))
        *user-*.o(.rodata .rodata.*)
    }
    . = ALIGN(4096);
    __user_rodata_end = .;

    /* Kernel writable data + BSS + page tables + arena + kernel stack (EL1 RW, PXN=1, UXN=1) */
    __kernel_data_start = .;
    .data : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .data .data.*)
    }

    .bss : ALIGN(4096) {
        . = ALIGN(8);
        __bss_start = .;
        *(EXCLUDE_FILE(*user-*.o) .bss .bss.* COMMON)
        . = ALIGN(4096);
        __pt_pool_start = .;
        . += 32768;
        __pt_pool_end = .;
        __keel_boot_info = .;
        . += 4096;
        __keel_state_start = .;
        . += 16384;
        __keel_state_end = .;
        . = ALIGN(16);
        __stack_bottom = .;
        . += 65536;
        __stack_top = .;
        . = ALIGN(4096);
    }
    __kernel_data_end = .;

    /* Userspace writable data + stack (EL0/EL1 RW, PXN=1, UXN=1) */
    __user_data_start = .;
    .user.bss (NOLOAD) : ALIGN(4096) {
        *user-*.o(.data .data.* .bss .bss.*)
        . = ALIGN(16);
        __user_stack_bottom = .;
        . += 16384;
        __user_stack_top = .;
        . = ALIGN(4096);
        __bss_end = .;
    }
    __user_data_end = .;

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
    }
}
