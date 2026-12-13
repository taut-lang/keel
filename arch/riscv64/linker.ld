/* Keel Microkernel — RISC-V 64 QEMU `virt` Linker Script (M1: 4 KiB W^X + U/K Isolation)
 * Entry: 0x8000_0000 (M-mode with `-bios none`, drops to S-mode + Sv39 + U-mode)
 */
OUTPUT_ARCH(riscv)
ENTRY(_start)

SECTIONS
{
    . = 0x80000000;

    /* Kernel executable text (Sv39: U=0, R=1, W=0, X=1) */
    __kernel_text_start = .;
    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(EXCLUDE_FILE(*user-*.o) .text .text.*)
    }
    . = ALIGN(4096);
    __kernel_text_end = .;

    /* Kernel read-only data (Sv39: U=0, R=1, W=0, X=0) */
    __kernel_rodata_start = .;
    .rodata : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .rodata .rodata.* .srodata .srodata.*)
    }
    . = ALIGN(4096);
    __kernel_rodata_end = .;

    /* Userspace executable text (Sv39: U=1, R=1, W=0, X=1) */
    __user_text_start = .;
    .user.text : ALIGN(4096) {
        KEEP(*(.user.text))
        *user-*.o(.text .text.*)
    }
    . = ALIGN(4096);
    __user_text_end = .;

    /* Userspace read-only data (Sv39: U=1, R=1, W=0, X=0) */
    __user_rodata_start = .;
    .user.rodata : ALIGN(4096) {
        KEEP(*(.user.rodata))
        *user-*.o(.rodata .rodata.* .srodata .srodata.*)
    }
    . = ALIGN(4096);
    __user_rodata_end = .;

    /* Kernel writable data + BSS + page tables + arena + kernel stack (Sv39: U=0, R=1, W=1, X=0) */
    __kernel_data_start = .;
    .data : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .data .data.* .sdata .sdata.*)
    }

    .bss : ALIGN(4096) {
        . = ALIGN(8);
        __bss_start = .;
        *(EXCLUDE_FILE(*user-*.o) .bss .bss.* .sbss .sbss.* COMMON)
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

    /* Userspace writable data + stack (Sv39: U=1, R=1, W=1, X=0) */
    __user_data_start = .;
    .user.bss (NOLOAD) : ALIGN(4096) {
        *user-*.o(.data .data.* .sdata .sdata.* .bss .bss.* .sbss .sbss.*)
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
