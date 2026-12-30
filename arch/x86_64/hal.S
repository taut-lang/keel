/* Keel Microkernel — x86_64 Minimal Hardware-Mandatory Assembly Stubs (70/30 Formal Arch)
 * All 4-level PTEs, GDT/IDT/TSS64 descriptors, CR0/CR3/CR4/EFER masks, RFLAGS sanitization,
 * and ABI layouts (`X64KernelSaveAbi=64B`, `X64TrapFrameAbi=208B`, `X64Tss64Abi=104B`) are
 * formally verified in Pure Taut (`arch/x86_64.taut`, `arch/layout.taut`).
 * Assembled natively by `kova as` (v1.4.0, Zero-LLVM, Zero-Clang!) for QEMU `pc` PVH ELF64.
 */

.macro X64_STORE_BOOT off, sym
    leaq    \sym(%rip), %rax
    movq    %rax, \off(%rdi)
.endm

    .section .text.entry, "ax"
    .global _start32
    .type _start32, @function
_start32:
    cli
    movl    %ebx, %edi

    /* Enable CR4.PAE (5) | OSFXSR (9) | OSXMMEXCPT (10) */
    movq    %cr4, %rax
    orl     $0x620, %eax
    movq    %rax, %cr4

    /* Zero temporary 3-page boot identity paging pool at 0x080000..0x082FFF */
    movl    $0x080000, %eax
    movl    $0x083000, %edx
1:  cmpl    %edx, %eax
    jae     2f
    movl    $0, (%rax)
    addl    $4, %eax
    jmp     1b

2:  /* 1 GiB temporary 2 MiB identity map (replaced by 4 KiB W^X+NX tables in `arch_build_and_enable_mmu`) */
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

    movl    $0x080000, %eax
    movq    %rax, %cr3
    movl    $0xC0000080, %ecx
    rdmsr
    orl     $0x900, %eax
    wrmsr
    movq    %cr0, %rax
    andl    $0xFFFFFFF3, %eax
    orl     $0x80010023, %eax
    movq    %rax, %cr0

    /* Temporary 64-bit GDT at 0x083000 + far jump to 64-bit CS 0x08 : _start64 */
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
    movl    $0x10, %eax
    .byte   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0, 0x8E, 0xE0, 0x8E, 0xE8
    movl    %edi, %r12d

    /* Zero kernel `.bss` and user `.user.bss` */
    leaq    __bss_start(%rip), %rdi
    leaq    __kbss_end(%rip), %rcx
4:  cmpq    %rcx, %rdi
    jae     5f
    movq    $0, (%rdi)
    addq    $8, %rdi
    jmp     4b

5:  leaq    __ubss_start(%rip), %rdi
    leaq    __ubss_end(%rip), %rcx
6:  cmpq    %rcx, %rdi
    jae     7f
    movq    $0, (%rdi)
    addq    $8, %rdi
    jmp     6b

7:  leaq    __stack_top(%rip), %rsp

    /* Mask legacy 8259 PIC IRQs (0x21, 0xA1 = 0xFF) & configure COM1 (0x3F8) 8N1 without flushing Rx */
    movl    $0xFF, %eax
    movl    $0x21, %edx
    outb    %al, %dx
    movl    $0xA1, %edx
    outb    %al, %dx
    movl    $0x3F9, %edx
    xorl    %eax, %eax
    outb    %al, %dx
    movl    $0x3FB, %edx
    movl    $0x03, %eax
    outb    %al, %dx
    movl    $0x3FC, %edx
    movl    $0x0B, %eax
    outb    %al, %dx

    /* Populate `BootInfoAbi` (192B, verified by `arch/layout.taut`) */
    leaq    __keel_boot_info(%rip), %rdi
    X64_STORE_BOOT   0, __keel_state_start
    leaq    __keel_state_end(%rip), %rcx
    subq    %rax, %rcx
    movq    %rcx, 8(%rdi)
    X64_STORE_BOOT  16, __pt_pool_start
    X64_STORE_BOOT  24, __kernel_text_start
    X64_STORE_BOOT  32, __kernel_text_end
    X64_STORE_BOOT  40, __kernel_rodata_start
    X64_STORE_BOOT  48, __kernel_rodata_end
    X64_STORE_BOOT  56, __kernel_data_start
    X64_STORE_BOOT  64, __kernel_data_end
    X64_STORE_BOOT  72, __user_text_start
    X64_STORE_BOOT  80, __user_text_end
    X64_STORE_BOOT  88, __user_rodata_start
    X64_STORE_BOOT  96, __user_rodata_end
    X64_STORE_BOOT 104, __user_data_start
    X64_STORE_BOOT 112, __user_data_end
    X64_STORE_BOOT 120, user_main
    X64_STORE_BOOT 128, __user_stack_top
    X64_STORE_BOOT 144, __kstack_guard_start
    X64_STORE_BOOT 152, __ustack_guard_start
    X64_STORE_BOOT 160, __user_scratch_start
    X64_STORE_BOOT 168, __frame_pool_start
    X64_STORE_BOOT 176, __frame_pool_end
    X64_STORE_BOOT 184, __user_scratch_end

    /* Call Pure-Taut `keel_main(cpu_id=0, hvm_info, boot_info_ptr)` */
    movq    %rdi, %rdx
    xorl    %edi, %edi
    movq    %r12, %rsi
    call    keel_main

    cmpq    $0x5041524B, %rax
    je      _keel_park
    testq   %rax, %rax
    jnz     _keel_fail_exit

_keel_poweroff:
    movl    $0x604, %edx
    movl    $0x2000, %eax
    outw    %ax, %dx
    jmp     _keel_park

_keel_fail_exit:
    movl    $0xF4, %edx
    outb    %al, %dx

_keel_park:
    cli
    hlt
    jmp     _keel_park

    /* `keel_arch_enable_mmu(cr3=rdi, cr0_mask=rsi, kcode=rdx, kdata=rcx, udata=r8, ucode=r9)` */
    .global keel_arch_enable_mmu
    .type keel_arch_enable_mmu, @function
keel_arch_enable_mmu:
    pushq   %rbx
    /* Build permanent Ring-0/Ring-3 GDT + 64-bit TSS inside kernel-mapped `__x64_tables_start` */
    leaq    __x64_tables_start(%rip), %r10
    movq    $0, 0(%r10)
    movq    %rdx, 8(%r10)
    movq    %rcx, 16(%r10)
    movq    %r8, 24(%r10)
    movq    %r9, 32(%r10)

    /* 64-bit TSS @ `__x64_tables_start + 64` (104B; iomap_base @ +102 = 104 denies Ring-3 port I/O!) */
    leaq    64(%r10), %r11
    movl    $104, %eax
    movw    %ax, 102(%r11)
    /* Encode 16-byte Available 64-bit TSS descriptor into GDT[5..6] (offset 40..55, selector 0x28) */
    movq    %r11, %rax
    andq    $0xFFFFFF, %rax
    shlq    $16, %rax
    orq     $103, %rax
    movq    $0x89, %rbx
    shlq    $40, %rbx
    orq     %rbx, %rax
    movq    %r11, %rbx
    shrq    $24, %rbx
    andq    $0xFF, %rbx
    shlq    $56, %rbx
    orq     %rbx, %rax
    movq    %rax, 40(%r10)
    movq    %r11, %rax
    shrq    $32, %rax
    movq    %rax, 48(%r10)

    /* GDTR @ +192: limit=55 (7 entries * 8 - 1), base=__x64_tables_start */
    movw    $55, 192(%r10)
    movq    %r10, 194(%r10)
    lgdt    192(%r10)
    /* Reload CS = 0x08 via 64-bit far return (`retfq`), then reload DS/ES/SS/FS/GS = 0x10 and TR = 0x28 */
    pushq   $0x08
    leaq    _keel_cs_reloaded(%rip), %rax
    pushq   %rax
    .byte   0x48, 0xCB
_keel_cs_reloaded:
    movl    $0x10, %eax
    .byte   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0, 0x8E, 0xE0, 0x8E, 0xE8
    movl    $0x28, %eax
    ltr     %ax

    /* Populate 256-entry 64-bit IDT @ `__x64_tables_start + 4096` */
    leaq    4096(%r10), %r11
    leaq    _keel_trap_fatal(%rip), %rax
    /* Build 16-byte Ring-0 Interrupt Gate (CS=0x08, type_attr=0x8E) in rdx:rcx */
    movq    %rax, %rdx
    andq    $0xFFFF, %rdx
    orq     $0x00080000, %rdx
    movq    $0x8E, %rbx
    shlq    $40, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rbx
    shrq    $16, %rbx
    andq    $0xFFFF, %rbx
    shlq    $48, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rcx
    shrq    $32, %rcx
    xorl    %eax, %eax
11: cmpl    $256, %eax
    jae     12f
    movq    %rdx, (%r11)
    movq    %rcx, 8(%r11)
    addq    $16, %r11
    addl    $1, %eax
    jmp     11b

12: /* Install Ring-3 callable `int $0x80` gate (vector 128 -> offset 2048, type_attr=0xEE DPL=3) */
    leaq    4096(%r10), %r11
    addq    $2048, %r11
    leaq    _keel_x64_int80_entry(%rip), %rax
    movq    %rax, %rdx
    andq    $0xFFFF, %rdx
    orq     $0x00080000, %rdx
    movq    $0xEE, %rbx
    shlq    $40, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rbx
    shrq    $16, %rbx
    andq    $0xFFFF, %rbx
    shlq    $48, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rcx
    shrq    $32, %rcx
    movq    %rdx, (%r11)
    movq    %rcx, 8(%r11)

    /* Install Ring-0 SMP IPI gate (vector 240 = 0xF0 -> offset 3840, type_attr=0x8E DPL=0) */
    leaq    4096(%r10), %r11
    addq    $3840, %r11
    leaq    _keel_x64_ipi_entry(%rip), %rax
    movq    %rax, %rdx
    andq    $0xFFFF, %rdx
    orq     $0x00080000, %rdx
    movq    $0x8E, %rbx
    shlq    $40, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rbx
    shrq    $16, %rbx
    andq    $0xFFFF, %rbx
    shlq    $48, %rbx
    orq     %rbx, %rdx
    movq    %rax, %rcx
    shrq    $32, %rcx
    movq    %rdx, (%r11)
    movq    %rcx, 8(%r11)

    /* IDTR @ +208: limit=4095, base=__x64_tables_start + 4096 */
    leaq    4096(%r10), %r11
    movw    $4095, 208(%r10)
    movq    %r11, 210(%r10)
    lidt    208(%r10)

    /* Stage W^X 16->64-bit AP trampoline at 0x8000 (RX after CR3 switch) & params at 0x9000 (RW NX) */
    leaq    _keel_x64_ap_trampoline(%rip), %r11
    movl    $0x8000, %eax
    xorl    %ebx, %ebx
13: cmpl    $105, %ebx
    jae     14f
    movzbq  (%r11), %rcx
    movb    %cl, (%rax)
    addq    $1, %r11
    addq    $1, %rax
    addl    $1, %ebx
    jmp     13b
14: movl    $0x9000, %r11d
    movw    $23, 0(%r11)
    movl    $0x9010, 2(%r11)
    movq    $0, 16(%r11)
    movq    8(%r10), %rax
    movq    %rax, 24(%r11)
    movq    16(%r10), %rax
    movq    %rax, 32(%r11)
    movq    %rdi, 40(%r11)
    leaq    _keel_x64_ap_entry64(%rip), %rax
    movq    %rax, 48(%r11)

    /* Switch CR3 to verified 4 KiB W^X+NX+U/S PML4 and enforce CR0.PG | WP */
    movq    %rdi, %cr3
    movq    %cr0, %rax
    orq     %rsi, %rax
    movq    %rax, %cr0
    /* Enable BSP Local APIC (SVR @ 0xFEE0_00F0 |= 0x1FF) */
    movl    $0xFEE000F0, %edx
    movl    (%rdx), %eax
    orl     $0x1FF, %eax
    movl    %eax, (%rdx)
    movq    %cr3, %rax
    popq    %rbx
    ret

    .balign 16
_keel_x64_ap_entry64:
    /* Read APIC ID & set disjoint per-CPU kernel stack BEFORE any stack push! */
    movl    $0xFEE00020, %edx
    movl    (%rdx), %edi
    shrl    $24, %edi
    testl   %edi, %edi
    jz      _keel_park
    cmpl    $4, %edi
    jae     _keel_park
    leaq    __kstack_guard_start(%rip), %rsp
    addq    $32768, %rsp
    movq    %rdi, %rax
    shlq    $13, %rax
    addq    %rax, %rsp
    movq    %rdi, %rax
    shlq    $12, %rax
    addq    %rax, %rsp
    /* Switch to permanent GDT & IDT */
    leaq    __x64_tables_start(%rip), %r10
    lgdt    192(%r10)
    pushq   $0x08
    leaq    _keel_x64_ap_cs_ok(%rip), %rax
    pushq   %rax
    .byte   0x48, 0xCB
_keel_x64_ap_cs_ok:
    movl    $0x10, %eax
    .byte   0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0, 0x8E, 0xE0, 0x8E, 0xE8
    lidt    208(%r10)
    /* Enable AP Local APIC (SVR @ 0xFEE0_00F0 |= 0x1FF) */
    movl    $0xFEE000F0, %edx
    movl    (%rdx), %eax
    orl     $0x1FF, %eax
    movl    %eax, (%rdx)
    movq    %rsp, %rsi
    leaq    __keel_boot_info(%rip), %rdx
    call    keel_secondary_main
    jmp     _keel_park

    .balign 16
_keel_x64_ipi_entry:
    pushq   %rax
    pushq   %rcx
    pushq   %rdx
    movl    $0xFEE00020, %edx
    movl    (%rdx), %eax
    shrl    $24, %eax
    andl    $3, %eax
    leaq    _keel_x64_ipi_pending(%rip), %rcx
    shlq    $3, %rax
    addq    %rax, %rcx
    movq    $1, (%rcx)
    movl    $0xFEE000B0, %edx
    movl    $0, (%rdx)
    popq    %rdx
    popq    %rcx
    popq    %rax
    iretq

    /* `keel_arch_enter_user(entry=rdi, usp=rsi, scratch=rdx, rflags=rcx)` (`X64KernelSaveAbi=64B`) */
    .global keel_arch_enter_user
    .type keel_arch_enter_user, @function
keel_arch_enter_user:
    subq    $64, %rsp
    movq    %rbx, 0(%rsp)
    movq    %rbp, 8(%rsp)
    movq    %r12, 16(%rsp)
    movq    %r13, 24(%rsp)
    movq    %r14, 32(%rsp)
    movq    %r15, 40(%rsp)
    leaq    _keel_saved_ksp(%rip), %rax
    movq    %rsp, (%rax)
    /* Set 16-byte-aligned TSS.RSP0 strictly below `X64KernelSaveAbi` */
    movq    %rsp, %rax
    andq    $-16, %rax
    leaq    __x64_tables_start(%rip), %r8
    movq    %rax, 68(%r8)
    /* Push hardware Ring-3 `iretq` frame: SS=0x1B, RSP=usp, RFLAGS=rcx, CS=0x23, RIP=entry */
    pushq   $0x1B
    pushq   %rsi
    pushq   %rcx
    pushq   $0x23
    pushq   %rdi
    /* Pass user_scratch in rdi; zero all other user GPRs so zero kernel state leaks to Ring 3 */
    movq    %rdx, %rdi
    xorl    %eax, %eax
    xorl    %ebx, %ebx
    xorl    %ecx, %ecx
    xorl    %edx, %edx
    xorl    %esi, %esi
    xorl    %ebp, %ebp
    xorq    %r8, %r8
    xorq    %r9, %r9
    xorq    %r10, %r10
    xorq    %r11, %r11
    xorq    %r12, %r12
    xorq    %r13, %r13
    xorq    %r14, %r14
    xorq    %r15, %r15
    iretq

    /* `keel_arch_enter_user_check_abi(entry=rdi, usp=rsi, scratch=rdx, rflags=rcx, out_ok=r8)` */
    .global keel_arch_enter_user_check_abi
    .type keel_arch_enter_user_check_abi, @function
keel_arch_enter_user_check_abi:
    pushq   %rbx
    pushq   %rbp
    pushq   %r12
    pushq   %r13
    pushq   %r14
    pushq   %r15
    pushq   %r8
    /* Load 6 distinct 64-bit canary values into SysV64 callee-saved GPRs */
    movabsq $0x1111222233334401, %rbx
    movabsq $0x1111222233334402, %rbp
    movabsq $0x1111222233334403, %r12
    movabsq $0x1111222233334404, %r13
    movabsq $0x1111222233334405, %r14
    movabsq $0x1111222233334406, %r15
    call    keel_arch_enter_user
    movabsq $0x1111222233334401, %r9
    xorq    %r9, %rbx
    movabsq $0x1111222233334402, %r9
    xorq    %r9, %rbp
    orq     %rbp, %rbx
    movabsq $0x1111222233334403, %r9
    xorq    %r9, %r12
    orq     %r12, %rbx
    movabsq $0x1111222233334404, %r9
    xorq    %r9, %r13
    orq     %r13, %rbx
    movabsq $0x1111222233334405, %r9
    xorq    %r9, %r14
    orq     %r14, %rbx
    movabsq $0x1111222233334406, %r9
    xorq    %r9, %r15
    orq     %r15, %rbx
    popq    %r8
    testq   %rbx, %rbx
    jnz     20f
    movq    $1, (%r8)
    jmp     21f
20: movq    $0, (%r8)
21: popq    %r15
    popq    %r14
    popq    %r13
    popq    %r12
    popq    %rbp
    popq    %rbx
    ret

    /* Ring-3 `int $0x80` trap entry (`X64TrapFrameAbi = 208B`, 16-byte aligned before `call`) */
_keel_x64_int80_entry:
    subq    $168, %rsp
    movq    %rdi, 0(%rsp)
    movq    %rsi, 8(%rsp)
    movq    %rdx, 16(%rsp)
    movq    %rcx, 24(%rsp)
    movq    %r8, 32(%rsp)
    movq    %r9, 40(%rsp)
    movq    %rax, 80(%rsp)
    movq    %rbx, 88(%rsp)
    movq    %rbp, 96(%rsp)
    movq    %r10, 104(%rsp)
    movq    %r11, 112(%rsp)
    movq    %r12, 120(%rsp)
    movq    %r13, 128(%rsp)
    movq    %r14, 136(%rsp)
    movq    %r15, 144(%rsp)
    movq    168(%rsp), %rax
    movq    %rax, 48(%rsp)
    movq    $128, 56(%rsp)
    movq    %cr2, %rax
    movq    %rax, 64(%rsp)
    movq    192(%rsp), %rax
    movq    %rax, 72(%rsp)

    movq    %rsp, %rdi
    leaq    __keel_boot_info(%rip), %rsi
    call    keel_trap_dispatch
    testq   %rax, %rax
    jnz     _keel_user_exit_to_kernel

    /* Resume Ring 3: return value from TF_A0 (offset 8) into RAX, restore callee-saved, scrub caller-saved */
    movq    8(%rsp), %rax
    movq    88(%rsp), %rbx
    movq    96(%rsp), %rbp
    movq    120(%rsp), %r12
    movq    128(%rsp), %r13
    movq    136(%rsp), %r14
    movq    144(%rsp), %r15
    xorl    %ecx, %ecx
    xorl    %edx, %edx
    xorl    %esi, %esi
    xorl    %edi, %edi
    xorq    %r8, %r8
    xorq    %r9, %r9
    xorq    %r10, %r10
    xorq    %r11, %r11
    addq    $168, %rsp
    iretq

_keel_user_exit_to_kernel:
    leaq    _keel_saved_ksp(%rip), %rcx
    movq    (%rcx), %rsp
    movq    0(%rsp), %rbx
    movq    8(%rsp), %rbp
    movq    16(%rsp), %r12
    movq    24(%rsp), %r13
    movq    32(%rsp), %r14
    movq    40(%rsp), %r15
    addq    $64, %rsp
    ret

_keel_trap_fatal:
    leaq    _keel_trap_msg(%rip), %rsi
    movl    $0x3F8, %edx
30: movzbq  (%rsi), %rax
    testq   %rax, %rax
    jz      31f
    outb    %al, %dx
    addq    $1, %rsi
    jmp     30b
31: movl    $0xEE, %eax
    jmp     _keel_fail_exit

    /* User memory access & x86_64 privileged instruction wrappers */
    .global keel_arch_read_user_u8
keel_arch_read_user_u8:
    movzbq  (%rdi), %rax
    ret

    .global keel_arch_write_user_u64
keel_arch_write_user_u64:
    movq    %rsi, (%rdi)
    ret

    .global keel_arch_write_user_u8
keel_arch_write_user_u8:
    movb    %sil, (%rdi)
    ret

    .global keel_x86_inb
keel_x86_inb:
    movl    %edi, %edx
    xorl    %eax, %eax
    inb     %dx, %al
    ret

    .global keel_x86_outb
keel_x86_outb:
    movl    %edi, %edx
    movl    %esi, %eax
    outb    %al, %dx
    ret

    .global keel_x86_outw
keel_x86_outw:
    movl    %edi, %edx
    movl    %esi, %eax
    outw    %ax, %dx
    ret

    .global keel_x86_rdmsr
keel_x86_rdmsr:
    movl    %edi, %ecx
    rdmsr
    shlq    $32, %rdx
    orq     %rdx, %rax
    ret

    .global keel_x86_wrmsr
keel_x86_wrmsr:
    movl    %edi, %ecx
    movl    %esi, %eax
    movq    %rsi, %rdx
    shrq    $32, %rdx
    wrmsr
    ret

    .global keel_x86_read_cr0
keel_x86_read_cr0:
    movq    %cr0, %rax
    ret

    .global keel_x86_read_cr2
keel_x86_read_cr2:
    movq    %cr2, %rax
    ret

    .global keel_x86_read_cr3
keel_x86_read_cr3:
    movq    %cr3, %rax
    ret

    .global keel_x86_read_cr4
keel_x86_read_cr4:
    movq    %cr4, %rax
    ret

    .global keel_x86_invlpg
keel_x86_invlpg:
    invlpg  (%rdi)
    ret

    .global keel_x86_cpuid_eax
keel_x86_cpuid_eax:
    pushq   %rbx
    movl    %edi, %eax
    movl    %esi, %ecx
    cpuid
    popq    %rbx
    ret

    .global keel_x86_cpuid_ebx
keel_x86_cpuid_ebx:
    pushq   %rbx
    movl    %edi, %eax
    movl    %esi, %ecx
    cpuid
    movl    %ebx, %eax
    popq    %rbx
    ret

    .global keel_x86_cpuid_edx
keel_x86_cpuid_edx:
    pushq   %rbx
    movl    %edi, %eax
    movl    %esi, %ecx
    cpuid
    movl    %edx, %eax
    popq    %rbx
    ret

    .global keel_arch_smp_start_cpu
keel_arch_smp_start_cpu:
    testq   %rdi, %rdi
    jz      1f
    cmpq    $4, %rdi
    jae     1f
    mfence
    movl    %edi, %eax
    shll    $24, %eax
    movl    $0xFEE00310, %edx
    movl    %eax, (%rdx)
    movl    $0xFEE00300, %edx
    movl    $0x00004500, (%rdx)
    movl    $4096, %ecx
2:  pause
    subl    $1, %ecx
    jnz     2b
    movl    $0xFEE00310, %edx
    movl    %eax, (%rdx)
    movl    $0xFEE00300, %edx
    movl    $0x00004608, (%rdx)
    movl    $4096, %ecx
3:  pause
    subl    $1, %ecx
    jnz     3b
    xorl    %eax, %eax
    ret
1:  movl    $1, %eax
    ret

    .global keel_arch_smp_send_ipi
keel_arch_smp_send_ipi:
    cmpq    $4, %rdi
    jae     1f
    mfence
    movl    %edi, %eax
    shll    $24, %eax
    movl    $0xFEE00310, %edx
    movl    %eax, (%rdx)
    movl    $0xFEE00300, %edx
    movl    $0x000040F0, (%rdx)
    mfence
    xorl    %eax, %eax
    ret
1:  movl    $1, %eax
    ret

    .global keel_arch_smp_poll_ipi
keel_arch_smp_poll_ipi:
    movl    $0xFEE00020, %edx
    movl    (%rdx), %eax
    shrl    $24, %eax
    andl    $3, %eax
    leaq    _keel_x64_ipi_pending(%rip), %rcx
    shlq    $3, %rax
    addq    %rax, %rcx
    xorl    %eax, %eax
    xchgq   %rax, (%rcx)
    ret

    .global keel_arch_smp_wait_ipi
keel_arch_smp_wait_ipi:
    cli
    movl    $0xFEE00020, %edx
    movl    (%rdx), %eax
    shrl    $24, %eax
    andl    $3, %eax
    leaq    _keel_x64_ipi_pending(%rip), %rcx
    shlq    $3, %rax
    addq    %rax, %rcx
    xorl    %eax, %eax
    xchgq   %rax, (%rcx)
    testq   %rax, %rax
    jnz     1f
    sti
    hlt
    cli
    xorl    %eax, %eax
    xchgq   %rax, (%rcx)
1:  ret

    .global keel_arch_smp_tlb_flush_local
keel_arch_smp_tlb_flush_local:
    testq   %rdi, %rdi
    jz      1f
    invlpg  (%rdi)
    jmp     2f
1:  movq    %cr3, %rax
    movq    %rax, %cr3
2:  mfence
    movq    %cr3, %rax
    ret

    .global keel_arch_smp_read_sp
keel_arch_smp_read_sp:
    leaq    8(%rsp), %rax
    ret

    .global keel_arch_smp_pause
keel_arch_smp_pause:
    pause
    ret

    .global keel_x86_cli
keel_x86_cli:
    cli
    ret

    .global keel_x86_sti
keel_x86_sti:
    sti
    ret

    .global keel_x86_hlt
keel_x86_hlt:
    hlt
    ret

    .section .user.text, "ax"
    .global keel_ecall
    .type keel_ecall, @function
keel_ecall:
    int     $0x80
    ret

    .section .bss
    .balign 8
_keel_saved_ksp:
    .quad   0
_keel_x64_ipi_pending:
    .quad   0
    .quad   0
    .quad   0
    .quad   0

    .section .rodata
_keel_trap_msg:
    .asciz  "[KEEL] TRAP x86_64\n"

    .balign 8
_keel_x64_ap_trampoline:
    .byte   0xFA, 0x31, 0xC0, 0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0
    .byte   0x66, 0x0F, 0x01, 0x16, 0x00, 0x90
    .byte   0x0F, 0x20, 0xE0, 0x66, 0x0D, 0x20, 0x06, 0x00, 0x00, 0x0F, 0x22, 0xE0
    .byte   0x66, 0xA1, 0x28, 0x90, 0x0F, 0x22, 0xD8
    .byte   0x66, 0xB9, 0x80, 0x00, 0x00, 0xC0, 0x0F, 0x32, 0x66, 0x0D, 0x00, 0x09, 0x00, 0x00, 0x0F, 0x30
    .byte   0x0F, 0x20, 0xC0, 0x66, 0x25, 0xF3, 0xFF, 0xFF, 0xFF, 0x66, 0x0D, 0x23, 0x00, 0x01, 0x80, 0x0F, 0x22, 0xC0
    .byte   0x66, 0xEA, 0x50, 0x80, 0x00, 0x00, 0x08, 0x00, 0x90, 0x90, 0x90, 0x90
    .byte   0xB8, 0x10, 0x00, 0x00, 0x00, 0x8E, 0xD8, 0x8E, 0xC0, 0x8E, 0xD0, 0x8E, 0xE0, 0x8E, 0xE8
    .byte   0x48, 0x8B, 0x04, 0x25, 0x30, 0x90, 0x00, 0x00, 0xFF, 0xE0
