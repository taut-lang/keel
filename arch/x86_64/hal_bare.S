/* Keel Bare Profile (Tier 1: `keel-bare`) — x86_64 PVH Direct-Boot Minimal Assembly HAL
 * Boots directly via QEMU PVH ELF64 Note (`XEN_ELFNOTE_PHYS32_ENTRY`), transitions 32->64-bit
 * Long Mode with temporary identity paging, initializes COM1 (0x3F8), zeroes static `.bss`,
 * invokes Pure-Taut `keel_bare_main`, and powers off cleanly via ACPI (0x604) / isa-debug-exit (0xF4).
 * Assembled natively by `kova as` (v1.4.0, Zero-LLVM, Zero-Clang!).
 */

    .section .text.entry, "ax"
    .global _start32
    .type _start32, @function
_start32:
    cli
    /* Preserve PVH hvm_start_info physical address (EBX -> EDI) */
    movl    %ebx, %edi

    /* Enable PAE (CR4.PAE=5) | OSFXSR (9) | OSXMMEXCPT (10) */
    movq    %cr4, %rax
    orl     $0x620, %eax
    movq    %rax, %cr4

    /* Zero 3 temporary boot page-table pages at low RAM 0x080000..0x082FFF */
    movl    $0x080000, %eax
    movl    $0x083000, %edx
1:  cmpl    %edx, %eax
    jae     2f
    movl    $0, (%rax)
    addl    $4, %eax
    jmp     1b

2:  /* PML4[0] -> PDPT (0x081003), PDPT[0] -> PD (0x082003), PD[0..511] = 1 GiB 2MiB identity */
    movl    $0x080000, %eax
    movl    $0x081003, (%rax)
    movl    $0x081000, %eax
    movl    $0x082003, (%rax)
    movl    $0x082000, %eax
    movl    $0x00000083, %edx
    movl    $512, %ecx
3:  movl    %edx, (%rax)
    addl    $0x200000, %edx
    addl    $8, %eax
    subl    $1, %ecx
    jnz     3b

    /* Load CR3 = 0x080000, enable IA32_EFER.LME (8) | NXE (11) */
    movl    $0x080000, %eax
    movq    %rax, %cr3
    movl    $0xC0000080, %ecx
    rdmsr
    orl     $0x900, %eax
    wrmsr

    /* Enable CR0.PG (31) | WP (16) | NE (5) | MP (1) | PE (0), clear EM/TS */
    movq    %cr0, %rax
    andl    $0xFFFFFFF3, %eax
    orl     $0x80010023, %eax
    movq    %rax, %cr0

    /* Build temporary 64-bit GDT + GDTR at 0x083000 and far-jump to 64-bit CS 0x08 : _start64 */
    movl    $0x083000, %eax
    movl    $0x00000000, 0(%rax)
    movl    $0x00000000, 4(%rax)
    movl    $0x0000FFFF, 8(%rax)
    movl    $0x00AF9A00, 12(%rax)
    movl    $0x0000FFFF, 16(%rax)
    movl    $0x00CF9200, 20(%rax)
    movl    $0x083020, %eax
    movl    $0x30000017, 0(%rax)
    movl    $0x00000008, 4(%rax)
    movl    $0x00000000, 8(%rax)
    lgdt    (%rax)
    .byte   0xEA
    .long   0x20080100
    .short  0x0008

    .balign 256
    .global _start64
    .type _start64, @function
_start64:
    /* Load flat 64-bit data/stack selectors (0x10) into ds, es, ss, fs, gs */
    movl    $0x10, %eax
    .byte   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0, 0x8E, 0xE0, 0x8E, 0xE8

    /* Save PVH hvm_start_info pointer in callee-saved r12 */
    movl    %edi, %r12d

    /* Zero static `.bss` (8 KiB arena + 16 KiB stack) */
    leaq    __bss_start(%rip), %rdi
    leaq    __bss_end(%rip), %rcx
4:  cmpq    %rcx, %rdi
    jae     5f
    movq    $0, (%rdi)
    addq    $8, %rdi
    jmp     4b

5:  leaq    __stack_top(%rip), %rsp

    /* Configure 16550A COM1 (0x3F8): IRQs off, 8N1 (preserves Rx state) */
    movl    $0x3F9, %edx
    xorl    %eax, %eax
    outb    %al, %dx
    movl    $0x3FB, %edx
    movl    $0x03, %eax
    outb    %al, %dx
    movl    $0x3FC, %edx
    movl    $0x0B, %eax
    outb    %al, %dx

    /* Invoke Pure-Taut Tier-1 `keel_bare_main(cpu_id=0, hvm_info, arena_addr, arena_bytes)` */
    xorl    %edi, %edi
    movq    %r12, %rsi
    leaq    __keel_state_start(%rip), %rdx
    leaq    __keel_state_end(%rip), %rcx
    subq    %rdx, %rcx
    call    keel_bare_main

    /* Clean QEMU shutdown: ACPI PM1a_CNT 0x604 = 0x2000 on pass (exit 0), isa-debug-exit 0xF4 on fail */
    testq   %rax, %rax
    jnz     _keel_bare_fail_exit
    movl    $0x604, %edx
    movl    $0x2000, %eax
    outw    %ax, %dx
    jmp     _keel_bare_park

_keel_bare_fail_exit:
    movl    $0xF4, %edx
    outb    %al, %dx

_keel_bare_park:
    cli
    hlt
    jmp     _keel_bare_park

    /* Typed x86_64 Port-I/O primitives called by `core/uart.taut` */
    .global keel_x86_inb
    .type keel_x86_inb, @function
keel_x86_inb:
    movl    %edi, %edx
    xorl    %eax, %eax
    inb     %dx, %al
    ret

    .global keel_x86_outb
    .type keel_x86_outb, @function
keel_x86_outb:
    movl    %edi, %edx
    movl    %esi, %eax
    outb    %al, %dx
    ret

    .global keel_x86_outw
    .type keel_x86_outw, @function
keel_x86_outw:
    movl    %edi, %edx
    movl    %esi, %eax
    outw    %ax, %dx
    ret
