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
        . = ALIGN(4096);
        /* KEEL-07 + SMP: 4 disjoint per-CPU stacks, each above its own 4 KiB unmapped guard page (68 KiB exact, +0 B .bss!) */
        __kstack_guard_start = .;
        . += 4096;
        __kstack_guard_end = .;
        __stack_bottom = .;
        . += 28672;
        __stack_top = .;
        __kstack_guard_cpu1 = .;
        . += 4096;
        __stack_bottom_cpu1 = .;
        . += 8192;
        __stack_top_cpu1 = .;
        __kstack_guard_cpu2 = .;
        . += 4096;
        __stack_bottom_cpu2 = .;
        . += 8192;
        __stack_top_cpu2 = .;
        __kstack_guard_cpu3 = .;
        . += 4096;
        __stack_bottom_cpu3 = .;
        . += 8192;
        __stack_top_cpu3 = .;
        . = ALIGN(4096);
        __kbss_end = .;
    }
    __kernel_data_end = .;

    /* Userspace writable data + scratch + unmapped stack guard + stack (Sv39: U=1, R=1, W=1, X=0) */
    __user_data_start = .;
    .user.data : ALIGN(4096) {
        *user-*.o(.data .data.* .sdata .sdata.*)
    }
    .user.bss (NOLOAD) : ALIGN(4096) {
        __ubss_start = .;
        __user_scratch_start = .;
        . += 4096;
        __user_scratch_end = .;
        *user-*.o(.bss .bss.* .sbss .sbss.*)
        . = ALIGN(4096);
        /* KEEL-07: 4 KiB unmapped user stack guard page below __user_stack_bottom */
        __ustack_guard_start = .;
        . += 4096;
        __ustack_guard_end = .;
        __user_stack_bottom = .;
        . += 16384;
        __user_stack_top = .;
        . = ALIGN(4096);
        __ubss_end = .;
    }
    __user_data_end = .;

    /* P1-04: Linker-reserved 1 MiB (256 x 4 KiB) physical frame pool inside RV64 QEMU `virt` RAM
     * [0x8000_0000, 0x8800_0000) and strictly inside the boot L0 2 MiB window [0x8000_0000, 0x8020_0000). */
    . = 0x80100000;
    .frame.pool (NOLOAD) : ALIGN(4096) {
        __frame_pool_start = .;
        . += 1048576;
        __frame_pool_end = .;
    }

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note*)
    }
}

ASSERT(__user_data_end <= 0x80100000, "Keel RV64 image exceeds frame pool base 0x80100000");
ASSERT((__kernel_text_start & 4095) == 0, "RV64 __kernel_text_start not 4 KiB aligned");
ASSERT((__user_text_start & 4095) == 0, "RV64 __user_text_start not 4 KiB aligned");
ASSERT((__user_scratch_start & 4095) == 0, "RV64 __user_scratch_start not 4 KiB aligned");
ASSERT((__user_scratch_end - __user_scratch_start) >= 4096, "RV64 user scratch < 4 KiB");
ASSERT((__frame_pool_start & 4095) == 0, "RV64 __frame_pool_start not 4 KiB aligned");
ASSERT(__frame_pool_start == 0x80100000, "RV64 frame pool base mismatch");
ASSERT(__frame_pool_end == 0x80200000, "RV64 frame pool end exceeds 2 MiB L0 window");
