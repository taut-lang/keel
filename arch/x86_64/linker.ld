/* Keel Microkernel — x86_64 QEMU `pc` PVH ELF64 Linker Script (4 KiB W^X + Ring-0/Ring-3 Isolation)
 * Entry: 0x2008_0000 (PVH 32->64 Long Mode, enables 4-level CR3 W^X+NX paging + drops to Ring 3)
 */
OUTPUT_ARCH(i386:x86-64)
ENTRY(_start32)

PHDRS
{
    note_seg  PT_LOAD FLAGS(4); /* R   */
    ktext_seg PT_LOAD FLAGS(5); /* R-X */
    kro_seg   PT_LOAD FLAGS(4); /* R   */
    utext_seg PT_LOAD FLAGS(5); /* R-X */
    uro_seg   PT_LOAD FLAGS(4); /* R   */
    kdata_seg PT_LOAD FLAGS(6); /* RW- */
    udata_seg PT_LOAD FLAGS(6); /* RW- */
    note      PT_NOTE FLAGS(4);
}

SECTIONS
{
    . = 0x2007F000;
    .note.Xen : ALIGN(4) {
        LONG(4);
        LONG(4);
        LONG(18);
        BYTE(0x58); BYTE(0x65); BYTE(0x6e); BYTE(0x00);
        LONG(_start32);
    } :note_seg :note

    /* Kernel executable text (Ring-0 RO, NX=0) */
    . = 0x20080000;
    __kernel_text_start = .;
    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(EXCLUDE_FILE(*user-*.o) .text .text.*)
    } :ktext_seg
    . = ALIGN(4096);
    __kernel_text_end = .;

    /* Kernel read-only data (Ring-0 RO, NX=1) */
    __kernel_rodata_start = .;
    .rodata : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .rodata .rodata.*)
    } :kro_seg
    . = ALIGN(4096);
    __kernel_rodata_end = .;

    /* Userspace executable text (Ring-3 RO, NX=0) */
    __user_text_start = .;
    .user.text : ALIGN(4096) {
        KEEP(*(.user.text))
        *user-*.o(.text .text.*)
    } :utext_seg
    . = ALIGN(4096);
    __user_text_end = .;

    /* Userspace read-only data (Ring-3 RO, NX=1) */
    __user_rodata_start = .;
    .user.rodata : ALIGN(4096) {
        KEEP(*(.user.rodata))
        *user-*.o(.rodata .rodata.*)
    } :uro_seg
    . = ALIGN(4096);
    __user_rodata_end = .;

    /* Kernel writable data + BSS + page tables + GDT/TSS/IDT + arena + kernel stack (Ring-0 RW, NX=1) */
    __kernel_data_start = .;
    .data : ALIGN(4096) {
        *(EXCLUDE_FILE(*user-*.o) .data .data.*)
    } :kdata_seg

    .bss (NOLOAD) : ALIGN(4096) {
        . = ALIGN(8);
        __bss_start = .;
        *(EXCLUDE_FILE(*user-*.o) .bss .bss.* COMMON)
        . = ALIGN(4096);
        __pt_pool_start = .;
        . += 32768;
        __pt_pool_end = .;
        __x64_tables_start = .;
        . += 8192;
        __x64_tables_end = .;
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
    } :kdata_seg
    __kernel_data_end = .;

    /* Userspace writable data + scratch + unmapped stack guard + stack (Ring-3 RW, NX=1) */
    __user_data_start = .;
    .user.data : ALIGN(4096) {
        *user-*.o(.data .data.*)
    } :udata_seg
    .user.bss (NOLOAD) : ALIGN(4096) {
        __ubss_start = .;
        __user_scratch_start = .;
        . += 4096;
        __user_scratch_end = .;
        *user-*.o(.bss .bss.*)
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
    } :udata_seg
    __user_data_end = .;

    /* P1-04: Linker-reserved 1 MiB (256 x 4 KiB) physical frame pool inside QEMU `-m 640M` RAM
     * [0x2000_0000, 0x2200_0000) and strictly inside the boot PT 2 MiB window [0x2000_0000, 0x2020_0000). */
    . = 0x20100000;
    .frame.pool (NOLOAD) : ALIGN(4096) {
        __frame_pool_start = .;
        . += 1048576;
        __frame_pool_end = .;
    } :kdata_seg

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note.gnu.*)
    }
}

ASSERT(_start32 == 0x20080000, "x86_64 _start32 must be at 0x20080000");
ASSERT(_start64 == 0x20080100, "x86_64 _start64 must be at 0x20080100");
ASSERT(__user_data_end <= 0x20100000, "Keel x86_64 image exceeds frame pool base 0x20100000");
ASSERT((__kernel_text_start & 4095) == 0, "x86_64 __kernel_text_start not 4 KiB aligned");
ASSERT((__user_text_start & 4095) == 0, "x86_64 __user_text_start not 4 KiB aligned");
ASSERT((__user_scratch_start & 4095) == 0, "x86_64 __user_scratch_start not 4 KiB aligned");
ASSERT((__user_scratch_end - __user_scratch_start) >= 4096, "x86_64 user scratch < 4 KiB");
ASSERT((__frame_pool_start & 4095) == 0, "x86_64 __frame_pool_start not 4 KiB aligned");
ASSERT(__frame_pool_start == 0x20100000, "x86_64 frame pool base mismatch");
ASSERT(__frame_pool_end == 0x20200000, "x86_64 frame pool end exceeds 2 MiB PT window");
