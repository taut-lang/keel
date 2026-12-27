/* Keel Bare Profile (Tier 1: `keel-bare`) — x86_64 PVH ELF64 Flat Linker Script
 * Zero MMU policy, zero `.user.*`, strict W^X PT_LOAD segments, compact image @ 0x2008_0000.
 */
OUTPUT_ARCH(i386:x86-64)
ENTRY(_start32)

PHDRS
{
    note_seg   PT_LOAD FLAGS(4); /* R   */
    text_seg   PT_LOAD FLAGS(5); /* R-X */
    rodata_seg PT_LOAD FLAGS(4); /* R   */
    data_seg   PT_LOAD FLAGS(6); /* RW- */
    note       PT_NOTE FLAGS(4);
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

    . = 0x20080000;
    .text : {
        KEEP(*(.text.entry))
        KEEP(*(.text.boot))
        *(.text .text.*)
    } :text_seg

    . = ALIGN(4096);
    .rodata : {
        *(.rodata .rodata.*)
    } :rodata_seg

    . = ALIGN(4096);
    .data : {
        *(.data .data.*)
    } :data_seg

    .bss (NOLOAD) : ALIGN(16) {
        . = ALIGN(8);
        __bss_start = .;
        *(.bss .bss.* COMMON)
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
    } :data_seg

    /DISCARD/ : {
        *(.comment)
        *(.eh_frame*)
        *(.note.gnu.*)
    }
}

ASSERT(_start32 == 0x20080000, "x86_64 bare _start32 must be at 0x20080000");
ASSERT(_start64 == 0x20080100, "x86_64 bare _start64 must be at 0x20080100");
ASSERT((__stack_top & 15) == 0, "x86_64 bare __stack_top must be 16-byte aligned");
