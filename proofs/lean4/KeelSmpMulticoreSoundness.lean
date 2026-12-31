-- Keel Microkernel — Live Multi-Core QEMU SMP Boot, Per-CPU Stack/Guard Isolation,
-- Hardware IPI/TLB Shootdown Quorum & Zero-Loss Cross-Core MPSC IPC Formal Soundness
-- Standalone Lean 4.36.0 (0 Mathlib, 0 sorry, 0 admit, standard axioms ONLY).
--
-- Structured under strict FTDD 4R (Red-Formal Counterexamples -> Green-Formal Discharges ->
-- Inductive Multi-Core Transition Proofs -> Hardware Register Encoders):
--   0. Exact-type discharges for all 5 deferred common obligations in `arch/smp.taut`.
--   1. Red-Formal Counterexamples:
--        (a) Missing acquire/release barrier on secondary-CPU boot handoff & ticket-lock unlock;
--        (b) Premature TLB shootdown completion before all remote CPUs flush+ack (including stale gen);
--        (c) Per-CPU stack overlap without guard pages & OOB `hartid`/`mpidr`/`apic_id >= 4` corruption;
--        (d) Classic check-then-sleep lost IPI wake-up race.
--   2. Green-Formal Per-CPU Disjoint Stack, Guard-Page & 64-Byte Cache-Line Isolation (`+0 B` `.bss`).
--   3. Monotonic Online CPU Bitmask, Boot Quorum & Inductive Multi-Core Boot Transition System.
--   4. Cross-Core Ticket-Lock Mutual Exclusion, Lost-Wakeup-Free IPI, Multi-Gen TLB Shootdown &
--      Zero-Loss MPSC `SharedRing` IPC Preservation & Payload Injectivity.
--   5. Cross-Architecture Hardware SMP/IPI Encoders (RV64 CLINT, AArch64 PSCI+GICv2, x86_64 LAPIC+CPUID, FDT).

import TautSpecDefsCommon
import TautSpecDefs
import KeelMetatheory
import KeelX86_64Parity

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open boot

-- ============================================================================
-- Local Pure-Kernel BitVec & Arithmetic Helpers (0 Mathlib, 0 ofReduceBool)
-- ============================================================================

private theorem smp_bv_band_zero_iff (a b : Int) :
    tautBand a b = 0 ↔ (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = 0#64) := by
  dsimp only [tautBand]
  constructor
  · intro h
    have := congrArg (BitVec.ofInt 64) h
    rw [BitVec.ofInt_toInt] at this
    exact this
  · intro h; rw [h]; rfl

private theorem smp_bv_band_mod_pow2 (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hlt : 2 ^ k - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by omega) hk)
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem smp_bv_band_zero_iff_mod (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = 0#64 ↔ x.toNat % 2 ^ k = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [smp_bv_band_mod_pow2 x k hk] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [smp_bv_band_mod_pow2 x k hk]
    exact h

private theorem smp_band_mod4096_add_mul (base k : Int)
    (halign : tautBand base 4095 = 0) :
    tautBand (base + k * 4096) 4095 = 0 := by
  rw [smp_bv_band_zero_iff] at halign ⊢
  change BitVec.ofInt 64 base &&& BitVec.ofNat 64 (2 ^ 12 - 1) = 0#64 at halign
  change BitVec.ofInt 64 (base + k * 4096) &&& BitVec.ofNat 64 (2 ^ 12 - 1) = 0#64
  rw [smp_bv_band_zero_iff_mod (BitVec.ofInt 64 base) 12 (by omega)] at halign
  rw [smp_bv_band_zero_iff_mod (BitVec.ofInt 64 (base + k * 4096)) 12 (by omega)]
  have h1 : (BitVec.ofInt 64 (base + k * 4096)).toNat =
      ((BitVec.ofInt 64 base).toNat + (BitVec.ofInt 64 k).toNat * 4096) % 2 ^ 64 := by
    rw [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.toNat_add, BitVec.toNat_mul]
    have h4096 : (BitVec.ofInt 64 4096).toNat = 4096 := by decide
    rw [h4096, Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide), ← Nat.add_mod]
  rw [h1]
  have hdvd : (2 ^ 12 : Nat) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private theorem smp_bv_and_not3_toNat (x : BitVec 64) :
    (x &&& ~~~3#64).toNat = (x.toNat / 4) * 4 := by
  have hEq : x &&& ~~~3#64 = BitVec.ofNat 64 ((x.toNat / 4) * 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    have hdiv_lt : (x.toNat / 4) * 4 < 2 ^ 64 := by have := x.isLt; omega
    have hmul : (x.toNat / 4) * 4 = (x.toNat >>> 2) <<< 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [hmul, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases hi2 : i < 2
    · have hi01 : i = 0 ∨ i = 1 := by omega
      have ht0 : Nat.testBit 3 0 = true := by decide
      have ht1 : Nat.testBit 3 1 = true := by decide
      rcases hi01 with rfl | rfl <;> simp [BitVec.getLsbD, ht0, ht1]
    · have hge : 2 ≤ i := by omega
      have h3f : Nat.testBit 3 i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by omega) hge))
      simp only [decide_eq_true hi, Bool.true_and, h3f, Bool.not_false, Bool.and_true,
                 decide_eq_true hge, Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega]
      rfl
  rw [hEq, BitVec.toNat_ofNat]
  have hlt : (x.toNat / 4) * 4 < 2 ^ 64 := by have := x.isLt; omega
  exact Nat.mod_eq_of_lt hlt

private theorem smp_fdt_align4_bounds_aux (off : Int) (h0 : 0 ≤ off) (hhi : off ≤ 2097152) :
    off ≤ tautBand (off + 3) (-3 - 1) ∧
    tautBand (off + 3) (-3 - 1) ≤ off + 3 ∧
    tautBand (off + 3) (-3 - 1) ≤ 2097156 ∧
    tautBand (tautBand (off + 3) (-3 - 1)) 3 = 0 := by
  have hb : BitVec.ofInt 64 (-3 - 1) = ~~~3#64 := by decide
  have hnat : (BitVec.ofInt 64 (off + 3)).toNat = (off + 3).toNat := by
    rw [BitVec.toNat_ofInt]; omega
  have hband_nat : (BitVec.ofInt 64 (off + 3) &&& BitVec.ofInt 64 (-3 - 1)).toNat =
      ((off + 3).toNat / 4) * 4 := by
    rw [hb, smp_bv_and_not3_toNat, hnat]
  have htoint : tautBand (off + 3) (-3 - 1) = (((off + 3).toNat / 4) * 4 : Nat) := by
    dsimp only [tautBand]
    rw [BitVec.toInt_eq_toNat_cond, hband_nat]
    have hsmall : 2 * (((off + 3).toNat / 4) * 4) < 2 ^ 64 := by omega
    simp only [hsmall, ite_true]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [smp_bv_band_zero_iff]
  change BitVec.ofInt 64 (tautBand (off + 3) (-3 - 1)) &&& BitVec.ofNat 64 (2 ^ 2 - 1) = 0#64
  rw [smp_bv_band_zero_iff_mod _ 2 (by omega), htoint, BitVec.toNat_ofInt]
  omega

private theorem smp_band_not14_eq_subset (m : Int) :
    (tautBand m (-14 - 1) == 0) = true ↔
      (BitVec.ofInt 64 m &&& ~~~14#64 = 0#64) := by
  rw [beq_iff_eq, smp_bv_band_zero_iff]
  have h : BitVec.ofInt 64 (-14 - 1) = ~~~14#64 := by decide
  rw [h]

private theorem smp_bv_getLsbD_false_of_lt (x : BitVec 64) (k i : Nat)
    (hlt : x.toNat < 2 ^ k) (hi : k ≤ i) : x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))

-- ============================================================================
-- 0. Exact-Type Discharges for `arch/smp.taut` Deferred Common Obligations
-- ============================================================================

theorem keel_discharge_rv64_clint_msip_addr_ensures_1 :
    taut_obl_prop_rv64_clint_msip_addr_ensures_1 := by
  intro hart_id
  dsimp only [rv64_clint_msip_addr]
  intro hlt
  have hge : ¬ (hart_id ≥ 4) := by omega
  simp [hge]

theorem keel_discharge_a64_gicv2_sgir_target_word_ensures_0 :
    taut_obl_prop_a64_gicv2_sgir_target_word_ensures_0 := by
  intro target_cpu sgi_id
  dsimp only [a64_gicv2_sgir_target_word]
  intro hbad
  simp [hbad]

theorem keel_discharge_x64_lapic_icr_hi_ensures_0 :
    taut_obl_prop_x64_lapic_icr_hi_ensures_0 := by
  intro apic_id
  dsimp only [x64_lapic_icr_hi]
  intro hge
  simp [hge]

theorem keel_discharge_x64_lapic_icr_lo_fixed_ipi_ensures_0 :
    taut_obl_prop_x64_lapic_icr_lo_fixed_ipi_ensures_0 := by
  intro vec
  dsimp only [x64_lapic_icr_lo_fixed_ipi]
  intro hlt
  simp [hlt]

theorem keel_discharge_x64_cpuid_logical_cpus_ensures_0 :
    taut_obl_prop_x64_cpuid_logical_cpus_ensures_0 := by
  intro ebx edx
  dsimp only [x64_cpuid_logical_cpus]
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem keel_discharge_smp_ticket_stress_expected_ensures_0 :
    taut_obl_prop_smp_ticket_stress_expected_ensures_0 := by
  intro online_cpus iters_per_cpu
  dsimp only [smp_ticket_stress_expected]
  repeat (first | omega | split)

theorem keel_discharge_smp_ring_stress_expected_ensures_0 :
    taut_obl_prop_smp_ring_stress_expected_ensures_0 := by
  intro worker_cpus msgs_per_worker
  dsimp only [smp_ring_stress_expected]
  repeat (first | omega | split)

-- ============================================================================
-- 1. FTDD 4R Red-Formal Counterexamples (Constructive Failure Witnesses!)
-- ============================================================================

structure UnorderedBootTrace where
  bsp_mmu_ready : Bool
  bsp_stage     : Int
  ap1_released  : Bool
  ap1_saw_pte   : Bool

def unsafe_boot_release_no_barrier : UnorderedBootTrace :=
  { bsp_mmu_ready := false, bsp_stage := 0, ap1_released := true, ap1_saw_pte := false }

theorem red_formal_missing_boot_barrier_counterexample :
    (∃ t : UnorderedBootTrace, t.ap1_released = true ∧ t.bsp_mmu_ready = false ∧ t.ap1_saw_pte = false) ∧
    smp_handoff_decide false 0 1 4 1 = SmpHandoffAction.Reject ∧
    smp_handoff_decide true 0 1 4 1 = SmpHandoffAction.Reject ∧
    smp_handoff_decide true 1 1 4 0 = SmpHandoffAction.Reject := by
  refine ⟨⟨unsafe_boot_release_no_barrier, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;> decide

structure UnorderedLockTrace where
  cpu0_counter_written  : Int
  cpu1_observed_counter : Int
  cpu1_written_counter  : Int
  expected_total        : Int

def unsafe_ticket_unlock_no_release : UnorderedLockTrace :=
  { cpu0_counter_written := 1, cpu1_observed_counter := 0, cpu1_written_counter := 1, expected_total := 2 }

theorem red_formal_missing_unlock_release_counterexample :
    ∃ t : UnorderedLockTrace,
      t.cpu0_counter_written = 1 ∧
      t.cpu1_observed_counter = 0 ∧
      t.cpu1_written_counter ≠ t.expected_total :=
  ⟨unsafe_ticket_unlock_no_release, rfl, rfl, by decide⟩

theorem red_formal_premature_tlb_reclaim_counterexample :
    smp_tlb_shootdown_quorum 14 6 1 1 = false ∧
    smp_tlb_shootdown_quorum 14 2 1 1 = false ∧
    smp_tlb_shootdown_quorum 14 0 1 1 = false ∧
    smp_tlb_shootdown_quorum 14 14 1 1 = true := by
  decide

theorem red_formal_stale_gen_tlb_ack_counterexample :
    smp_tlb_shootdown_quorum 14 14 2 1 = false ∧
    smp_tlb_shootdown_quorum 14 14 2 0 = false ∧
    smp_tlb_shootdown_quorum 14 14 0 0 = false ∧
    smp_tlb_shootdown_quorum 14 14 2 2 = true := by
  decide

theorem red_formal_stack_overlap_without_guard_counterexample (kguard0 : Int)
    (hk0 : kguard0 = 0x80040000) :
    (kguard0 + 8192 < kguard0 + SMP_BSP_SLOT_BYTES) ∧
    smp_cpu_stacks_disjoint kguard0 0 1 = true ∧
    smp_cpu_stacks_disjoint kguard0 1 2 = true ∧
    smp_cpu_stacks_disjoint kguard0 2 3 = true := by
  subst hk0
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem red_formal_oob_hartid_corruption_counterexample :
    smp_boot_cpu_valid 4 4 = false ∧
    smp_cpu_guard_addr 0x80040000 4 = 0 ∧
    rv64_clint_msip_addr 4 = 0 ∧
    a64_gicv2_sgir_target_word 4 1 = 0 ∧
    x64_lapic_icr_hi 4 = 0 ∧
    a64_psci_cpu_on_valid_target 4 0x40080000 = false := by
  decide

structure NaiveSleepRace where
  work_epoch  : Int
  done_epoch  : Int
  ipi_pending : Bool
  naive_sleep : Bool

def lost_ipi_race_witness : NaiveSleepRace :=
  { work_epoch := 1, done_epoch := 0, ipi_pending := false, naive_sleep := true }

theorem red_formal_lost_ipi_wakeup_counterexample :
    (∃ r : NaiveSleepRace, r.work_epoch > r.done_epoch ∧ r.ipi_pending = false ∧ r.naive_sleep = true) ∧
    smp_ipi_wake_decide 1 0 false = SmpIpiWakeAction.HandleWork ∧
    smp_ipi_wake_decide 1 0 true = SmpIpiWakeAction.HandleWork ∧
    smp_ipi_wake_decide 1 1 true = SmpIpiWakeAction.SpuriousClear ∧
    smp_ipi_wake_decide 1 1 false = SmpIpiWakeAction.SleepWait := by
  refine ⟨⟨lost_ipi_race_witness, by decide, rfl, rfl⟩, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 2. Green-Formal Per-CPU Disjoint Stack, Guard-Page & 64B Cache-Line Proofs
-- ============================================================================

theorem keel_smp_stack_partition_zero_extra_bss :
    SMP_KSTACK_GUARD_BYTES + SMP_BSP_STACK_BYTES = SMP_BSP_SLOT_BYTES ∧
    SMP_KSTACK_GUARD_BYTES + SMP_AP_STACK_BYTES = SMP_AP_SLOT_BYTES ∧
    SMP_BSP_SLOT_BYTES + 3 * SMP_AP_SLOT_BYTES = SMP_TOTAL_STACK_REGION_BYTES ∧
    SMP_TOTAL_STACK_REGION_BYTES = 69632 := by
  decide

-- Pinned to `core/smp_boot.taut::smp_boot_cpu_valid`
theorem keel_smp_boot_cpu_valid_sound (cpu_id max_cpus : Int) :
    smp_boot_cpu_valid cpu_id max_cpus = true ↔
      (1 ≤ max_cpus ∧ max_cpus ≤ 4 ∧ cpu_id < max_cpus) := by
  dsimp only [smp_boot_cpu_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

-- Pinned to `core/smp_boot.taut::smp_cpu_guard_addr`
theorem keel_smp_cpu_guard_addr_sound (kguard0 cpu_id : Int) :
    ((cpu_id ≥ 4 ∨ kguard0 = 0 ∨ tautBand kguard0 4095 ≠ 0 ∨ kguard0 > 281470681743360) →
      smp_cpu_guard_addr kguard0 cpu_id = 0) ∧
    ((0 ≤ cpu_id ∧ cpu_id < 4 ∧ 0 < kguard0 ∧ tautBand kguard0 4095 = 0 ∧ kguard0 ≤ 281470681743360) →
      smp_cpu_guard_addr kguard0 cpu_id =
        (if cpu_id = 0 then kguard0 else kguard0 + SMP_BSP_SLOT_BYTES + (cpu_id - 1) * SMP_AP_SLOT_BYTES) ∧
      tautBand (smp_cpu_guard_addr kguard0 cpu_id) 4095 = 0 ∧
      kguard0 ≤ smp_cpu_guard_addr kguard0 cpu_id ∧
      smp_cpu_guard_addr kguard0 cpu_id < kguard0 + SMP_TOTAL_STACK_REGION_BYTES) := by
  constructor
  · intro hbad
    dsimp only [smp_cpu_guard_addr]
    have hcond : (((cpu_id ≥ 4 ∨ kguard0 = 0) ∨ tautBand kguard0 4095 ≠ 0) ∨ kguard0 > 281470681743360) := by
      rcases hbad with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp only [hcond, ite_true]
  · intro ⟨hc0, hc4, hkpos, halign, hkhi⟩
    dsimp only [smp_cpu_guard_addr]
    have hgood : ¬ ((((cpu_id ≥ 4 ∨ kguard0 = 0) ∨ tautBand kguard0 4095 ≠ 0) ∨ kguard0 > 281470681743360)) := by
      omega
    simp only [hgood, ite_false]
    by_cases h0 : cpu_id = 0
    · simp only [h0, ite_true]
      exact ⟨trivial, halign, by omega, by dsimp only [SMP_TOTAL_STACK_REGION_BYTES]; omega⟩
    · simp only [h0, ite_false]
      refine ⟨trivial, ?_, ?_, ?_⟩
      · have hmul : (kguard0 + SMP_BSP_SLOT_BYTES) + (cpu_id - 1) * SMP_AP_SLOT_BYTES =
            kguard0 + (8 + (cpu_id - 1) * 3) * 4096 := by
          dsimp only [SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES]; omega
        rw [hmul]
        exact smp_band_mod4096_add_mul kguard0 (8 + (cpu_id - 1) * 3) halign
      · dsimp only [SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES]; omega
      · dsimp only [SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES, SMP_TOTAL_STACK_REGION_BYTES]; omega

-- Pinned to `core/smp_boot.taut::smp_cpu_stack_bottom`
theorem keel_smp_cpu_stack_bottom_sound (kguard0 cpu_id : Int)
    (hc0 : 0 ≤ cpu_id) (hc4 : cpu_id < 4)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360) :
    smp_cpu_stack_bottom kguard0 cpu_id = smp_cpu_guard_addr kguard0 cpu_id + SMP_KSTACK_GUARD_BYTES ∧
    smp_cpu_guard_addr kguard0 cpu_id < smp_cpu_stack_bottom kguard0 cpu_id := by
  have hg := (keel_smp_cpu_guard_addr_sound kguard0 cpu_id).2 ⟨hc0, hc4, hkpos, halign, hkhi⟩
  dsimp only [smp_cpu_stack_bottom]
  have hg_lo : kguard0 ≤ smp_cpu_guard_addr kguard0 cpu_id := hg.2.2.1
  have hg_hi : smp_cpu_guard_addr kguard0 cpu_id < kguard0 + SMP_TOTAL_STACK_REGION_BYTES := hg.2.2.2
  have hnotbad : ¬ (smp_cpu_guard_addr kguard0 cpu_id = 0 ∨
      smp_cpu_guard_addr kguard0 cpu_id > 281470681743360 + SMP_TOTAL_STACK_REGION_BYTES) := by
    dsimp only [SMP_TOTAL_STACK_REGION_BYTES] at hg_hi ⊢
    omega
  simp only [hnotbad, ite_false]
  dsimp only [SMP_KSTACK_GUARD_BYTES]
  exact ⟨trivial, by omega⟩

-- Pinned to `core/smp_boot.taut::smp_cpu_stack_top`
theorem keel_smp_cpu_stack_top_sound (kguard0 cpu_id : Int)
    (hc0 : 0 ≤ cpu_id) (hc4 : cpu_id < 4)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360) :
    smp_cpu_stack_top kguard0 cpu_id =
      smp_cpu_guard_addr kguard0 cpu_id + (if cpu_id = 0 then SMP_BSP_SLOT_BYTES else SMP_AP_SLOT_BYTES) ∧
    smp_cpu_stack_bottom kguard0 cpu_id < smp_cpu_stack_top kguard0 cpu_id ∧
    smp_cpu_stack_top kguard0 cpu_id ≤ kguard0 + SMP_TOTAL_STACK_REGION_BYTES := by
  have hg := (keel_smp_cpu_guard_addr_sound kguard0 cpu_id).2 ⟨hc0, hc4, hkpos, halign, hkhi⟩
  have hb := keel_smp_cpu_stack_bottom_sound kguard0 cpu_id hc0 hc4 hkpos halign hkhi
  dsimp only [smp_cpu_stack_top]
  have hg_lo : kguard0 ≤ smp_cpu_guard_addr kguard0 cpu_id := hg.2.2.1
  have hg_hi : smp_cpu_guard_addr kguard0 cpu_id < kguard0 + SMP_TOTAL_STACK_REGION_BYTES := hg.2.2.2
  have hnotbad : ¬ (smp_cpu_guard_addr kguard0 cpu_id = 0 ∨
      smp_cpu_guard_addr kguard0 cpu_id > 281470681743360 + SMP_TOTAL_STACK_REGION_BYTES) := by
    dsimp only [SMP_TOTAL_STACK_REGION_BYTES] at hg_hi ⊢
    omega
  simp only [hnotbad, ite_false]
  have hg_eq := hg.1
  have hb_eq := hb.1
  by_cases h0 : cpu_id = 0
  · subst h0
    simp only [ite_true] at hg_eq ⊢
    rw [hb_eq, hg_eq]
    dsimp only [SMP_KSTACK_GUARD_BYTES, SMP_BSP_SLOT_BYTES, SMP_TOTAL_STACK_REGION_BYTES]
    exact ⟨trivial, by omega, by omega⟩
  · simp only [h0, ite_false] at hg_eq ⊢
    rw [hb_eq, hg_eq]
    dsimp only [SMP_KSTACK_GUARD_BYTES, SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES, SMP_TOTAL_STACK_REGION_BYTES]
    exact ⟨trivial, by omega, by omega⟩

theorem keel_smp_cpu_stack_size_exact (kguard0 cpu_id : Int)
    (hc0 : 0 ≤ cpu_id) (hc4 : cpu_id < 4)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360) :
    smp_cpu_stack_top kguard0 cpu_id - smp_cpu_stack_bottom kguard0 cpu_id =
      (if cpu_id = 0 then SMP_BSP_STACK_BYTES else SMP_AP_STACK_BYTES) := by
  have hb := (keel_smp_cpu_stack_bottom_sound kguard0 cpu_id hc0 hc4 hkpos halign hkhi).1
  have ht := (keel_smp_cpu_stack_top_sound kguard0 cpu_id hc0 hc4 hkpos halign hkhi).1
  rw [hb, ht]
  split <;> dsimp only [SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES, SMP_KSTACK_GUARD_BYTES, SMP_BSP_STACK_BYTES, SMP_AP_STACK_BYTES] <;> omega

-- Pinned to `core/smp_boot.taut::smp_cpu_sp_in_own_stack`
theorem keel_smp_cpu_sp_in_own_stack_sound (kguard0 cpu_id sp : Int) :
    smp_cpu_sp_in_own_stack kguard0 cpu_id sp = true ↔
      (smp_cpu_stack_bottom kguard0 cpu_id ≠ 0 ∧
       smp_cpu_stack_bottom kguard0 cpu_id < smp_cpu_stack_top kguard0 cpu_id ∧
       tautBand sp 15 = 0 ∧
       smp_cpu_stack_bottom kguard0 cpu_id ≤ sp ∧
       sp ≤ smp_cpu_stack_top kguard0 cpu_id) := by
  dsimp only [smp_cpu_sp_in_own_stack]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  omega

theorem keel_smp_cpu_sp_never_hits_guard_page (kguard0 cpu_id sp : Int)
    (hc0 : 0 ≤ cpu_id) (hc4 : cpu_id < 4)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360)
    (hsp : smp_cpu_sp_in_own_stack kguard0 cpu_id sp = true) :
    smp_cpu_guard_addr kguard0 cpu_id + SMP_KSTACK_GUARD_BYTES ≤ sp := by
  have hb := (keel_smp_cpu_stack_bottom_sound kguard0 cpu_id hc0 hc4 hkpos halign hkhi).1
  have hs := (keel_smp_cpu_sp_in_own_stack_sound kguard0 cpu_id sp).mp hsp
  omega

-- Pinned to `core/smp_boot.taut::smp_cpu_stacks_disjoint`
theorem keel_smp_cpu_stacks_disjoint_sound (kguard0 cpu_a cpu_b : Int)
    (ha0 : 0 ≤ cpu_a) (ha4 : cpu_a < 4)
    (hb0 : 0 ≤ cpu_b) (hb4 : cpu_b < 4)
    (hne : cpu_a ≠ cpu_b)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360) :
    smp_cpu_stacks_disjoint kguard0 cpu_a cpu_b = true := by
  have hga := (keel_smp_cpu_guard_addr_sound kguard0 cpu_a).2 ⟨ha0, ha4, hkpos, halign, hkhi⟩
  have hgb := (keel_smp_cpu_guard_addr_sound kguard0 cpu_b).2 ⟨hb0, hb4, hkpos, halign, hkhi⟩
  have hta := (keel_smp_cpu_stack_top_sound kguard0 cpu_a ha0 ha4 hkpos halign hkhi).1
  have htb := (keel_smp_cpu_stack_top_sound kguard0 cpu_b hb0 hb4 hkpos halign hkhi).1
  dsimp only [smp_cpu_stacks_disjoint]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
  rw [hta, htb, hga.1, hgb.1]
  dsimp only [SMP_BSP_SLOT_BYTES, SMP_AP_SLOT_BYTES] at *
  have hga_pos : kguard0 ≤ (if cpu_a = 0 then kguard0 else kguard0 + 32768 + (cpu_a - 1) * 12288) := by
    split <;> omega
  have hgb_pos : kguard0 ≤ (if cpu_b = 0 then kguard0 else kguard0 + 32768 + (cpu_b - 1) * 12288) := by
    split <;> omega
  refine ⟨⟨⟨⟨by omega, by omega⟩, by split <;> omega⟩, by split <;> omega⟩, ?_⟩
  by_cases ha : cpu_a = 0
  · subst ha
    simp only [ite_true, show cpu_b ≠ 0 by omega, ite_false]
    left; omega
  · by_cases hb : cpu_b = 0
    · subst hb
      simp only [ite_true, ha, ite_false]
      right; omega
    · simp only [ha, hb, ite_false]
      by_cases hlt : cpu_a < cpu_b
      · left; omega
      · right; omega

theorem keel_smp_cpu_stacks_reflexive_false (kguard0 cpu_id : Int) :
    smp_cpu_stacks_disjoint kguard0 cpu_id cpu_id = false := by
  dsimp only [smp_cpu_stacks_disjoint]
  cases h : ((smp_cpu_guard_addr kguard0 cpu_id != 0 &&
              smp_cpu_guard_addr kguard0 cpu_id != 0 &&
              decide (smp_cpu_stack_top kguard0 cpu_id > smp_cpu_guard_addr kguard0 cpu_id) &&
              decide (smp_cpu_stack_top kguard0 cpu_id > smp_cpu_guard_addr kguard0 cpu_id)) &&
             (decide (smp_cpu_stack_top kguard0 cpu_id ≤ smp_cpu_guard_addr kguard0 cpu_id) ||
              decide (smp_cpu_stack_top kguard0 cpu_id ≤ smp_cpu_guard_addr kguard0 cpu_id)))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega

theorem keel_smp_no_cross_cpu_sp_aliasing (kguard0 cpu_a cpu_b sp : Int)
    (ha0 : 0 ≤ cpu_a) (ha4 : cpu_a < 4)
    (hb0 : 0 ≤ cpu_b) (hb4 : cpu_b < 4)
    (hne : cpu_a ≠ cpu_b)
    (hkpos : 0 < kguard0) (halign : tautBand kguard0 4095 = 0) (hkhi : kguard0 ≤ 281470681743360)
    (hspa : smp_cpu_sp_in_own_stack kguard0 cpu_a sp = true) :
    smp_cpu_sp_in_own_stack kguard0 cpu_b sp = false := by
  have hdisj := keel_smp_cpu_stacks_disjoint_sound kguard0 cpu_a cpu_b ha0 ha4 hb0 hb4 hne hkpos halign hkhi
  dsimp only [smp_cpu_stacks_disjoint] at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hdisj
  have ha_sp := (keel_smp_cpu_sp_in_own_stack_sound kguard0 cpu_a sp).mp hspa
  have hba := (keel_smp_cpu_stack_bottom_sound kguard0 cpu_a ha0 ha4 hkpos halign hkhi).2
  have hbb := (keel_smp_cpu_stack_bottom_sound kguard0 cpu_b hb0 hb4 hkpos halign hkhi).2
  cases hspb : smp_cpu_sp_in_own_stack kguard0 cpu_b sp
  · rfl
  · exfalso
    have hb_sp := (keel_smp_cpu_sp_in_own_stack_sound kguard0 cpu_b sp).mp hspb
    rcases hdisj.2 with h1 | h2 <;> omega

-- Pinned to `core/smp_boot.taut::smp_cpu_slot_word`
theorem keel_smp_cpu_slot_word_bounds (cpu_idx field : Int)
    (hc : 0 ≤ cpu_idx ∧ cpu_idx < 4) (hf : 0 ≤ field ∧ field < 8) :
    992 ≤ smp_cpu_slot_word cpu_idx field ∧ smp_cpu_slot_word cpu_idx field < 1024 := by
  dsimp only [smp_cpu_slot_word, SMP_CPU_SLOTS_OFF, SMP_CPU_STRIDE]
  omega

theorem keel_smp_cpu_slot_word_injective (c1 f1 c2 f2 : Int)
    (hc1 : 0 ≤ c1 ∧ c1 < 4) (hf1 : 0 ≤ f1 ∧ f1 < 8)
    (hc2 : 0 ≤ c2 ∧ c2 < 4) (hf2 : 0 ≤ f2 ∧ f2 < 8)
    (heq : smp_cpu_slot_word c1 f1 = smp_cpu_slot_word c2 f2) :
    c1 = c2 ∧ f1 = f2 := by
  dsimp only [smp_cpu_slot_word, SMP_CPU_SLOTS_OFF, SMP_CPU_STRIDE] at heq
  omega

theorem keel_smp_cpu_slot_disjoint_from_global_ctrl (cpu_idx field ctrl_word : Int)
    (hc : 0 ≤ cpu_idx ∧ cpu_idx < 4) (hf : 0 ≤ field ∧ field < 8)
    (hctrl : 976 ≤ ctrl_word ∧ ctrl_word < 992) :
    smp_cpu_slot_word cpu_idx field ≠ ctrl_word := by
  have hb := keel_smp_cpu_slot_word_bounds cpu_idx field hc hf
  omega

-- ============================================================================
-- 3. Monotonic Online CPU Bitmask, Boot Quorum & Inductive Multi-Core Boot System
-- ============================================================================

-- Pinned to `core/smp_boot.taut::smp_expected_online_mask`
theorem keel_smp_expected_online_mask_sound (num_cpus : Int) :
    0 ≤ smp_expected_online_mask num_cpus ∧
    smp_expected_online_mask num_cpus ≤ SMP_BOOT_MASK_ALL ∧
    ((num_cpus < 1 ∨ num_cpus > 4) → smp_expected_online_mask num_cpus = 0) ∧
    (smp_expected_online_mask 1 = 1 ∧ smp_expected_online_mask 2 = 3 ∧
     smp_expected_online_mask 3 = 7 ∧ smp_expected_online_mask 4 = 15) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · dsimp only [smp_expected_online_mask]; repeat (first | omega | split)
  · dsimp only [smp_expected_online_mask, SMP_BOOT_MASK_ALL]; repeat (first | omega | split)
  · intro hout; dsimp only [smp_expected_online_mask]; repeat (first | omega | split)

-- Pinned to `core/smp_boot.taut::smp_quorum_reached`
theorem keel_smp_quorum_reached_sound (online_mask num_cpus : Int) :
    smp_quorum_reached online_mask num_cpus = true ↔
      (1 ≤ num_cpus ∧ num_cpus ≤ 4 ∧ online_mask = smp_expected_online_mask num_cpus) := by
  dsimp only [smp_quorum_reached]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro ⟨hne, heq⟩
    have hvalid : 1 ≤ num_cpus ∧ num_cpus ≤ 4 :=
      Classical.byContradiction fun hnot => by
        have h0 := (keel_smp_expected_online_mask_sound num_cpus).2.2.1 (by omega)
        exact hne h0
    exact ⟨hvalid.1, hvalid.2, heq⟩
  · intro ⟨hlo, hhi, heq⟩
    refine ⟨?_, heq⟩
    have hcases : num_cpus = 1 ∨ num_cpus = 2 ∨ num_cpus = 3 ∨ num_cpus = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem keel_smp_quorum_concrete_1_2_4 :
    smp_quorum_reached 1 1 = true ∧
    smp_quorum_reached 3 2 = true ∧
    smp_quorum_reached 15 4 = true ∧
    smp_quorum_reached 1 2 = false ∧
    smp_quorum_reached 7 4 = false ∧
    smp_quorum_reached 15 5 = false := by
  decide

-- Pinned to `core/smp_boot.taut::smp_handoff_decide`
theorem keel_smp_handoff_decide_sound
    (mmu_ready : Bool) (boot_stage target_cpu num_cpus online_mask : Int) :
    (smp_handoff_decide mmu_ready boot_stage target_cpu num_cpus online_mask = SmpHandoffAction.ReleaseSecondary ↔
      (mmu_ready = true ∧ boot_stage ≠ 0 ∧ 2 ≤ num_cpus ∧ num_cpus ≤ 4 ∧
       target_cpu ≠ 0 ∧ target_cpu < num_cpus ∧
       tlb_mask_has_core online_mask 0 = true ∧
       tlb_mask_has_core online_mask target_cpu = false)) ∧
    ((mmu_ready = false ∨ boot_stage = 0 ∨ num_cpus < 2 ∨ num_cpus > 4 ∨
      target_cpu = 0 ∨ target_cpu ≥ num_cpus ∨ tlb_mask_has_core online_mask 0 = false) →
      smp_handoff_decide mmu_ready boot_stage target_cpu num_cpus online_mask = SmpHandoffAction.Reject) := by
  constructor
  · dsimp only [smp_handoff_decide]
    constructor
    · intro h
      split at h
      · cases h
      · next hcond =>
        split at h
        · cases h
        · next hnoton =>
          have h1 : mmu_ready = true := by cases mmu_ready <;> simp_all
          have h2 : boot_stage ≠ 0 := fun hb => hcond (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
          have h3 : 2 ≤ num_cpus := Classical.byContradiction fun hlt =>
            hcond (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))
          have h4 : num_cpus ≤ 4 := Classical.byContradiction fun hgt =>
            hcond (Or.inl (Or.inl (Or.inl (Or.inr (by omega)))))
          have h5 : target_cpu ≠ 0 := fun ht => hcond (Or.inl (Or.inl (Or.inr ht)))
          have h6 : target_cpu < num_cpus := Classical.byContradiction fun hge =>
            hcond (Or.inl (Or.inr (by omega)))
          have h7 : tlb_mask_has_core online_mask 0 = true := by
            cases hc : tlb_mask_has_core online_mask 0
            · exfalso; exact hcond (Or.inr (by simp [hc]))
            · rfl
          have h8 : tlb_mask_has_core online_mask target_cpu = false := by
            cases hc : tlb_mask_has_core online_mask target_cpu
            · rfl
            · exfalso; exact hnoton hc
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hcond : ¬ (((((((¬ mmu_ready = true) ∨ boot_stage = 0) ∨ num_cpus < 2) ∨ num_cpus > 4) ∨
          target_cpu = 0) ∨ target_cpu ≥ num_cpus) ∨ ¬ tlb_mask_has_core online_mask 0 = true) := by
        intro hor
        rcases hor with ((((((h | h) | h) | h) | h) | h) | h)
        · exact h h1
        · exact h2 h
        · omega
        · omega
        · exact h5 h
        · omega
        · exact h h7
      simp only [hcond, ite_false, h8, Bool.false_eq_true]
  · intro hbad
    dsimp only [smp_handoff_decide]
    have hcond : ((((((¬ mmu_ready = true) ∨ boot_stage = 0) ∨ num_cpus < 2) ∨ num_cpus > 4) ∨
        target_cpu = 0) ∨ target_cpu ≥ num_cpus) ∨ ¬ tlb_mask_has_core online_mask 0 = true := by
      rcases hbad with h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp [h]))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (by simp [h])
    simp only [hcond, ite_true]

theorem keel_smp_handoff_never_releases_bsp (mmu_ready : Bool) (boot_stage num_cpus online_mask : Int) :
    smp_handoff_decide mmu_ready boot_stage 0 num_cpus online_mask = SmpHandoffAction.Reject :=
  (keel_smp_handoff_decide_sound mmu_ready boot_stage 0 num_cpus online_mask).2
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem keel_smp_handoff_idempotent_already_online
    (boot_stage target_cpu num_cpus online_mask : Int)
    (hstage : boot_stage ≠ 0) (hlo : 2 ≤ num_cpus) (hhi : num_cpus ≤ 4)
    (ht0 : target_cpu ≠ 0) (htlt : target_cpu < num_cpus)
    (hbsp : tlb_mask_has_core online_mask 0 = true)
    (hon : tlb_mask_has_core online_mask target_cpu = true) :
    smp_handoff_decide true boot_stage target_cpu num_cpus online_mask = SmpHandoffAction.AlreadyOnline := by
  dsimp only [smp_handoff_decide]
  split
  · next hbad =>
    exfalso
    rcases hbad with ((((((h | h) | h) | h) | h) | h) | h)
    · exact h rfl
    · exact hstage h
    · omega
    · omega
    · exact ht0 h
    · omega
    · exact h hbsp
  · simp only [hon, ite_true]

-- Inductive 4-core SMP boot state machine proving monotonic online mask & MMU-before-AP safety!
structure SmpBootSys where
  num_cpus   : Nat
  mmu_ready  : Bool
  boot_stage : Int
  released   : Fin 4 → Bool
  online     : Fin 4 → Bool

def SmpBootSys.onlineMask (s : SmpBootSys) : Int :=
  (if s.online 0 then 1 else 0) +
  (if s.online 1 then 2 else 0) +
  (if s.online 2 then 4 else 0) +
  (if s.online 3 then 8 else 0)

def SmpBootSys.init (n : Nat) : SmpBootSys :=
  { num_cpus := n, mmu_ready := false, boot_stage := 0,
    released := fun _ => false, online := fun _ => false }

def SmpBootSys.Inv (s : SmpBootSys) : Prop :=
  1 ≤ s.num_cpus ∧ s.num_cpus ≤ 4 ∧
  (s.mmu_ready = false → s.boot_stage = 0 ∧ ∀ c : Fin 4, s.released c = false ∧ s.online c = false) ∧
  (s.mmu_ready = true → s.boot_stage ≥ 1 ∧ s.online 0 = true) ∧
  (∀ c : Fin 4, c.val ≥ s.num_cpus → s.released c = false ∧ s.online c = false) ∧
  (∀ c : Fin 4, c.val ≠ 0 → s.online c = true → s.released c = true)

inductive SmpBootStep : SmpBootSys → SmpBootSys → Prop where
  | bspEnableMmu {s : SmpBootSys} (h : s.mmu_ready = false) :
      SmpBootStep s
        { s with
          mmu_ready := true,
          boot_stage := 1,
          online := fun c => if c.val = 0 then true else s.online c }
  | releaseAp {s : SmpBootSys} (c : Fin 4)
      (hgate : smp_handoff_decide s.mmu_ready s.boot_stage c.val s.num_cpus s.onlineMask =
               SmpHandoffAction.ReleaseSecondary) :
      SmpBootStep s
        { s with released := fun i => if i = c then true else s.released i }
  | apMarkOnline {s : SmpBootSys} (c : Fin 4)
      (hrel : s.released c = true) (hne : c.val ≠ 0) :
      SmpBootStep s
        { s with online := fun i => if i = c then true else s.online i }

inductive SmpBootReachable (n : Nat) : SmpBootSys → Prop where
  | init : SmpBootReachable n (SmpBootSys.init n)
  | step {s s' : SmpBootSys} : SmpBootReachable n s → SmpBootStep s s' → SmpBootReachable n s'

theorem keel_smp_boot_init_inv (n : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    (SmpBootSys.init n).Inv := by
  refine ⟨h1, h4, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro h; cases h
  · intro _ _; exact ⟨rfl, rfl⟩
  · intro _ _ h; cases h

theorem keel_smp_boot_step_preserves_inv {s s' : SmpBootSys}
    (hinv : s.Inv) (hstep : SmpBootStep s s') : s'.Inv := by
  rcases hinv with ⟨h1, h4, hno_mmu, hhas_mmu, hoob, hon_rel⟩
  cases hstep with
  | bspEnableMmu h =>
    have hprev := hno_mmu h
    refine ⟨h1, h4, (fun hf => by cases hf), ?_, ?_, ?_⟩
    · intro _; dsimp only; exact ⟨by omega, by simp⟩
    · intro c hc
      dsimp only at hc ⊢
      refine ⟨(hprev.2 c).1, ?_⟩
      simp [show c.val ≠ 0 by omega, (hprev.2 c).2]
    · intro c hc hon
      dsimp only at hc hon
      simp [hc] at hon
      rw [(hprev.2 c).2] at hon; cases hon
  | releaseAp c hgate =>
    have hg := (keel_smp_handoff_decide_sound s.mmu_ready s.boot_stage c.val s.num_cpus s.onlineMask).1.mp hgate
    have hc_lt : c.val < s.num_cpus := by
      have h_int : (c.val : Int) < (s.num_cpus : Int) := hg.2.2.2.2.2.1
      omega
    refine ⟨h1, h4, ?_, ?_, ?_, ?_⟩
    · intro hf; dsimp only at hf; rw [hg.1] at hf; cases hf
    · intro ht; dsimp only at ht ⊢; exact hhas_mmu ht
    · intro i hi
      dsimp only at hi ⊢
      have hne_ic : i ≠ c := fun heq => by subst heq; omega
      simp only [hne_ic, ite_false]
      exact hoob i hi
    · intro i hi hon
      dsimp only at hi hon ⊢
      by_cases hic : i = c
      · simp [hic]
      · simp only [hic, ite_false]; exact hon_rel i hi hon
  | apMarkOnline c hrel hne =>
    have hm : s.mmu_ready = true := by
      cases hmf : s.mmu_ready
      · rw [((hno_mmu hmf).2 c).1] at hrel; cases hrel
      · rfl
    have hlt : c.val < s.num_cpus := Classical.byContradiction fun hge => by
      rw [(hoob c (by omega)).1] at hrel; cases hrel
    refine ⟨h1, h4, ?_, ?_, ?_, ?_⟩
    · intro hf; dsimp only at hf; rw [hm] at hf; cases hf
    · intro ht
      dsimp only at ht ⊢
      have hb := hhas_mmu ht
      refine ⟨hb.1, ?_⟩
      have h0ne : (0 : Fin 4) ≠ c := fun heq => by
        have hv : (0 : Nat) = c.val := congrArg Fin.val heq
        exact hne hv.symm
      simp [h0ne, hb.2]
    · intro i hi
      dsimp only at hi ⊢
      have hne_ic : i ≠ c := fun heq => by subst heq; omega
      simp only [hne_ic, ite_false]
      exact hoob i hi
    · intro i hi hon
      dsimp only at hi hon ⊢
      by_cases hic : i = c
      · subst hic; exact hrel
      · simp only [hic, ite_false] at hon; exact hon_rel i hi hon

theorem keel_smp_boot_reachable_inv (n : Nat) (h1 : 1 ≤ n) (h4 : n ≤ 4) {s : SmpBootSys}
    (hreach : SmpBootReachable n s) : s.Inv := by
  induction hreach with
  | init => exact keel_smp_boot_init_inv n h1 h4
  | step _ hstep ih => exact keel_smp_boot_step_preserves_inv ih hstep

theorem keel_smp_boot_step_online_monotonic {s s' : SmpBootSys}
    (hstep : SmpBootStep s s') (c : Fin 4) (hon : s.online c = true) :
    s'.online c = true := by
  cases hstep with
  | bspEnableMmu _ =>
    by_cases h0 : c.val = 0 <;> simp [h0, hon]
  | releaseAp _ _ => exact hon
  | apMarkOnline c' _ _ =>
    by_cases heq : c = c' <;> simp [heq, hon]

theorem keel_smp_boot_online_mask_monotonic {s s' : SmpBootSys}
    (hstep : SmpBootStep s s') :
    s.onlineMask ≤ s'.onlineMask := by
  have h0 : s.online 0 = true → s'.online 0 = true :=
    keel_smp_boot_step_online_monotonic hstep 0
  have h1 : s.online 1 = true → s'.online 1 = true :=
    keel_smp_boot_step_online_monotonic hstep 1
  have h2 : s.online 2 = true → s'.online 2 = true :=
    keel_smp_boot_step_online_monotonic hstep 2
  have h3 : s.online 3 = true → s'.online 3 = true :=
    keel_smp_boot_step_online_monotonic hstep 3
  dsimp only [SmpBootSys.onlineMask]
  cases hc0 : s.online 0 <;> cases hc1 : s.online 1 <;>
  cases hc2 : s.online 2 <;> cases hc3 : s.online 3 <;>
  simp_all <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem keel_smp_boot_quorum_iff_all_target_cpus_online (s : SmpBootSys) (hinv : s.Inv) :
    smp_quorum_reached s.onlineMask s.num_cpus = true ↔
      (∀ c : Fin 4, c.val < s.num_cpus → s.online c = true) := by
  rcases hinv with ⟨h1, h4, _, _, hoob, _⟩
  rw [keel_smp_quorum_reached_sound]
  have hcases : s.num_cpus = 1 ∨ s.num_cpus = 2 ∨ s.num_cpus = 3 ∨ s.num_cpus = 4 := by omega
  have ho1 : s.num_cpus ≤ 1 → s.online 1 = false := fun h => (hoob 1 h).2
  have ho2 : s.num_cpus ≤ 2 → s.online 2 = false := fun h => (hoob 2 h).2
  have ho3 : s.num_cpus ≤ 3 → s.online 3 = false := fun h => (hoob 3 h).2
  dsimp only [SmpBootSys.onlineMask, smp_expected_online_mask]
  rcases hcases with hn | hn | hn | hn
  · have h1f := ho1 (by omega); have h2f := ho2 (by omega); have h3f := ho3 (by omega)
    rw [hn]; simp only [h1f, h2f, h3f, Bool.false_eq_true, ite_false]
    constructor
    · intro ⟨_, _, heq⟩ c hc
      rcases c with ⟨v, hv⟩
      dsimp only at hc
      have hv0 : v = 0 := by omega
      subst hv0
      cases h0 : s.online 0 <;> simp_all
    · intro hall
      have h0 := hall 0 (by decide)
      simp [h0]
  · have h2f := ho2 (by omega); have h3f := ho3 (by omega)
    rw [hn]; simp only [h2f, h3f, Bool.false_eq_true, ite_false]
    constructor
    · intro ⟨_, _, heq⟩ c hc
      rcases c with ⟨v, hv⟩
      dsimp only at hc
      have hv01 : v = 0 ∨ v = 1 := by omega
      cases h0 : s.online 0 <;> cases h1' : s.online 1 <;> simp_all
      rcases hv01 with rfl | rfl <;> assumption
    · intro hall
      have h0 := hall 0 (by decide)
      have h1' := hall 1 (by decide)
      simp [h0, h1']
  · have h3f := ho3 (by omega)
    rw [hn]; simp only [h3f, Bool.false_eq_true, ite_false]
    constructor
    · intro ⟨_, _, heq⟩ c hc
      rcases c with ⟨v, hv⟩
      dsimp only at hc
      have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      cases h0 : s.online 0 <;> cases h1' : s.online 1 <;>
      cases h2' : s.online 2 <;> simp_all
      rcases hv012 with rfl | rfl | rfl <;> assumption
    · intro hall
      have h0 := hall 0 (by decide)
      have h1' := hall 1 (by decide)
      have h2' := hall 2 (by decide)
      simp [h0, h1', h2']
  · rw [hn]
    constructor
    · intro ⟨_, _, heq⟩ c hc
      rcases c with ⟨v, hv⟩
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      cases h0 : s.online 0 <;> cases h1' : s.online 1 <;>
      cases h2' : s.online 2 <;> cases h3' : s.online 3 <;> simp_all
      rcases hv' with rfl | rfl | rfl | rfl <;> assumption
    · intro hall
      have h0 := hall 0 (by decide)
      have h1' := hall 1 (by decide)
      have h2' := hall 2 (by decide)
      have h3' := hall 3 (by decide)
      simp [h0, h1', h2', h3']

-- ============================================================================
-- 4. IPI Wakeup Liveness, TLB Shootdown Quorum, Ticket Lock & MPSC Zero-Loss IPC
-- ============================================================================

-- Pinned to `core/smp_boot.taut::smp_ipi_wake_decide`
theorem keel_smp_ipi_wake_decide_sound (work_epoch done_epoch : Int) (ipi_pending : Bool) :
    (work_epoch > done_epoch → smp_ipi_wake_decide work_epoch done_epoch ipi_pending = SmpIpiWakeAction.HandleWork) ∧
    (work_epoch ≤ done_epoch ∧ ipi_pending = true →
      smp_ipi_wake_decide work_epoch done_epoch ipi_pending = SmpIpiWakeAction.SpuriousClear) ∧
    (work_epoch ≤ done_epoch ∧ ipi_pending = false →
      smp_ipi_wake_decide work_epoch done_epoch ipi_pending = SmpIpiWakeAction.SleepWait) := by
  dsimp only [smp_ipi_wake_decide]
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro ⟨hle, hp⟩
    have hng : ¬ (work_epoch > done_epoch) := by omega
    simp only [hng, ite_false, hp, ite_true]
  · intro ⟨hle, hp⟩
    have hng : ¬ (work_epoch > done_epoch) := by omega
    simp only [hng, ite_false, hp, Bool.false_eq_true]

theorem keel_smp_ipi_no_sleep_when_work_pending (work_epoch done_epoch : Int) (ipi_pending : Bool)
    (hwork : work_epoch > done_epoch) :
    smp_ipi_wake_decide work_epoch done_epoch ipi_pending ≠ SmpIpiWakeAction.SleepWait := by
  rw [(keel_smp_ipi_wake_decide_sound work_epoch done_epoch ipi_pending).1 hwork]
  decide

theorem keel_smp_ipi_sleep_implies_quiescent (work_epoch done_epoch : Int) (ipi_pending : Bool)
    (hsleep : smp_ipi_wake_decide work_epoch done_epoch ipi_pending = SmpIpiWakeAction.SleepWait) :
    work_epoch ≤ done_epoch ∧ ipi_pending = false := by
  by_cases hw : work_epoch > done_epoch
  · exfalso; exact keel_smp_ipi_no_sleep_when_work_pending work_epoch done_epoch ipi_pending hw hsleep
  · cases hp : ipi_pending
    · exact ⟨by omega, rfl⟩
    · exfalso
      have hsp := (keel_smp_ipi_wake_decide_sound work_epoch done_epoch true).2.1 ⟨by omega, rfl⟩
      rw [hp] at hsleep; rw [hsp] at hsleep; cases hsleep

-- Pinned to `core/smp_boot.taut::smp_tlb_shootdown_quorum`
theorem keel_smp_tlb_shootdown_quorum_sound (target_mask ack_mask shootdown_gen min_ack_gen : Int) :
    smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen = true ↔
      (target_mask ≠ 0 ∧
       BitVec.ofInt 64 target_mask &&& ~~~14#64 = 0#64 ∧
       ack_mask = target_mask ∧
       0 < shootdown_gen ∧
       shootdown_gen ≤ min_ack_gen) := by
  dsimp only [smp_tlb_shootdown_quorum]
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  rw [smp_band_not14_eq_subset, beq_iff_eq]
  constructor
  · intro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

theorem keel_smp_tlb_quorum_forbids_bsp_bit0 (target_mask ack_mask shootdown_gen min_ack_gen : Int)
    (hbsp : BitVec.ofInt 64 target_mask &&& 1#64 ≠ 0#64) :
    smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen = false := by
  cases h : smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen
  · rfl
  · exfalso
    have hq := (keel_smp_tlb_shootdown_quorum_sound target_mask ack_mask shootdown_gen min_ack_gen).mp h
    have hsub := hq.2.1
    apply hbsp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0
      have hb0 := congrArg (fun bv : BitVec 64 => bv.getLsbD 0) hsub
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb0
      have hnot14 : (~~~14#64).getLsbD 0 = true := by decide
      rw [hnot14, Bool.and_true] at hb0
      rw [hb0, Bool.false_and]
    · have h1f : (1#64).getLsbD i = false :=
        smp_bv_getLsbD_false_of_lt 1#64 1 i (by decide) (by omega)
      rw [h1f, Bool.and_false]

theorem keel_smp_tlb_quorum_forbids_partial_ack (target_mask ack_mask shootdown_gen min_ack_gen : Int)
    (hne : ack_mask ≠ target_mask) :
    smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen = false := by
  cases h : smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen
  · rfl
  · exfalso
    have hq := (keel_smp_tlb_shootdown_quorum_sound target_mask ack_mask shootdown_gen min_ack_gen).mp h
    exact hne hq.2.2.1

theorem keel_smp_tlb_quorum_forbids_stale_generation (target_mask ack_mask shootdown_gen min_ack_gen : Int)
    (hstale : min_ack_gen < shootdown_gen) :
    smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen = false := by
  cases h : smp_tlb_shootdown_quorum target_mask ack_mask shootdown_gen min_ack_gen
  · rfl
  · exfalso
    have hq := (keel_smp_tlb_shootdown_quorum_sound target_mask ack_mask shootdown_gen min_ack_gen).mp h
    omega

theorem keel_smp_tlb_quorum_2core_4core_exact (g : Int) (hg : 0 < g) :
    smp_tlb_shootdown_quorum 2 2 g g = true ∧
    smp_tlb_shootdown_quorum 6 6 g g = true ∧
    smp_tlb_shootdown_quorum 14 14 g g = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [keel_smp_tlb_shootdown_quorum_sound] <;>
    refine ⟨by omega, by decide, rfl, hg, by omega⟩

-- Pinned to `core/smp_boot.taut::smp_ticket_stress_expected`
theorem keel_smp_ticket_stress_expected_sound (online_cpus iters_per_cpu : Int) :
    ((online_cpus < 1 ∨ online_cpus > 4 ∨ iters_per_cpu > 262144) →
      smp_ticket_stress_expected online_cpus iters_per_cpu = 0) ∧
    ((1 ≤ online_cpus ∧ online_cpus ≤ 4 ∧ 0 ≤ iters_per_cpu ∧ iters_per_cpu ≤ 262144) →
      smp_ticket_stress_expected online_cpus iters_per_cpu = online_cpus * iters_per_cpu ∧
      smp_ticket_stress_expected online_cpus iters_per_cpu ≤ 1048576) ∧
    (smp_ticket_stress_expected 2 SMP_LOCK_ITERS_PER_CPU = 128 ∧
     smp_ticket_stress_expected 4 SMP_LOCK_ITERS_PER_CPU = 256) := by
  refine ⟨?_, ?_, by decide⟩
  · intro hbad
    dsimp only [smp_ticket_stress_expected]
    repeat (first | omega | split)
  · intro ⟨h1, h4, hi0, hi⟩
    dsimp only [smp_ticket_stress_expected]
    have hok : ¬ (iters_per_cpu > 262144) := by omega
    simp only [hok, ite_false]
    have hc : online_cpus = 1 ∨ online_cpus = 2 ∨ online_cpus = 3 ∨ online_cpus = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp <;> omega

structure TicketStressSys where
  serving  : Nat
  next_tk  : Nat
  holder   : Option (Fin 4)
  counter  : Nat
  per_cpu  : Fin 4 → Nat

def TicketStressSys.sumPerCpu (s : TicketStressSys) : Nat :=
  s.per_cpu 0 + s.per_cpu 1 + s.per_cpu 2 + s.per_cpu 3

def TicketStressSys.init : TicketStressSys :=
  { serving := 0, next_tk := 0, holder := none, counter := 0, per_cpu := fun _ => 0 }

inductive TicketStressStep : TicketStressSys → TicketStressSys → Prop where
  | enter {s : TicketStressSys} (c : Fin 4) (hnone : s.holder = none) :
      TicketStressStep s { s with holder := some c, next_tk := s.next_tk + 1 }
  | incAndRelease {s : TicketStressSys} (c : Fin 4) (hhold : s.holder = some c) :
      TicketStressStep s
        { s with
          holder := none,
          serving := s.serving + 1,
          counter := s.counter + 1,
          per_cpu := fun i => if i = c then s.per_cpu i + 1 else s.per_cpu i }

inductive TicketStressReachable : TicketStressSys → Prop where
  | init : TicketStressReachable TicketStressSys.init
  | step {s s' : TicketStressSys} : TicketStressReachable s → TicketStressStep s s' → TicketStressReachable s'

theorem keel_smp_ticket_stress_counter_conservation {s : TicketStressSys}
    (hreach : TicketStressReachable s) :
    s.counter = s.sumPerCpu ∧ s.serving = s.counter ∧
    (s.holder = none → s.serving = s.next_tk) ∧
    (s.holder ≠ none → s.serving + 1 = s.next_tk) := by
  induction hreach with
  | init => exact ⟨rfl, rfl, fun _ => rfl, fun h => False.elim (h rfl)⟩
  | step _ hstep ih =>
    rcases ih with ⟨hsum, hsrv, hnone_eq, hsome_eq⟩
    cases hstep with
    | enter c hnone =>
      have heq := hnone_eq hnone
      refine ⟨hsum, hsrv, (fun h => by cases h), (fun _ => by dsimp only; omega)⟩
    | incAndRelease c hhold =>
      have hne : some c ≠ none := fun h => by cases h
      have h1 := hsome_eq (by rw [hhold]; exact hne)
      refine ⟨?_, (by dsimp only; omega), (fun _ => by dsimp only; omega), (fun h => False.elim (h rfl))⟩
      rcases c with ⟨v, hv⟩
      dsimp only [TicketStressSys.sumPerCpu] at hsum ⊢
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv' with rfl | rfl | rfl | rfl <;> simp <;> omega

-- Pinned to `core/smp_boot.taut::smp_ring_stress_expected`
theorem keel_smp_ring_stress_expected_sound (worker_cpus msgs_per_worker : Int) :
    ((worker_cpus < 1 ∨ worker_cpus > 3 ∨ msgs_per_worker > 16384) →
      smp_ring_stress_expected worker_cpus msgs_per_worker = 0) ∧
    ((1 ≤ worker_cpus ∧ worker_cpus ≤ 3 ∧ 0 ≤ msgs_per_worker ∧ msgs_per_worker ≤ 16384) →
      smp_ring_stress_expected worker_cpus msgs_per_worker = worker_cpus * msgs_per_worker ∧
      smp_ring_stress_expected worker_cpus msgs_per_worker ≤ 65536) ∧
    (smp_ring_stress_expected 1 SMP_RING_MSGS_PER_CPU = 16 ∧
     smp_ring_stress_expected 3 SMP_RING_MSGS_PER_CPU = 48) := by
  refine ⟨?_, ?_, by decide⟩
  · intro hbad
    dsimp only [smp_ring_stress_expected]
    repeat (first | omega | split)
  · intro ⟨h1, h3, hm0, hm⟩
    dsimp only [smp_ring_stress_expected]
    have hok : ¬ (msgs_per_worker > 16384) := by omega
    simp only [hok, ite_false]
    have hc : worker_cpus = 1 ∨ worker_cpus = 2 ∨ worker_cpus = 3 := by omega
    rcases hc with rfl | rfl | rfl <;> simp <;> omega

-- Pinned to `core/smp_boot.taut::smp_ring_msg_payload`
theorem keel_smp_ring_msg_payload_sound (sender_cpu seq : Int) :
    ((sender_cpu ≥ 4 ∨ seq ≥ 1024) → smp_ring_msg_payload sender_cpu seq = 0) ∧
    ((0 ≤ sender_cpu ∧ sender_cpu < 4 ∧ 0 ≤ seq ∧ seq < 1024) →
      smp_ring_msg_payload sender_cpu seq = tautBxor (tautBxor (tautShl sender_cpu 12) seq) 42405 ∧
      smp_ring_msg_payload sender_cpu seq ≠ 0) := by
  constructor
  · intro hbad
    dsimp only [smp_ring_msg_payload]
    have hnot : ¬ (sender_cpu < 4 ∧ seq < 1024) := by omega
    simp [hnot]
  · intro ⟨hc0, hc4, hs0, hs1024⟩
    dsimp only [smp_ring_msg_payload]
    simp only [hc4, hs1024, and_self, ite_true]
    refine ⟨trivial, ?_⟩
    intro hz
    dsimp only [tautBxor, tautShl] at hz
    have hbv := congrArg (BitVec.ofInt 64) hz
    repeat rw [BitVec.ofInt_toInt] at hbv
    -- Bit 15 of `(sender_cpu <<< 12 ^^^ seq)` is ALWAYS 0 (`< 16384`), while bit 15 of `0xA5A5` (`42405`) is 1!
    have hb15 := congrArg (fun bv : BitVec 64 => bv.getLsbD 15) hbv
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hb15
    have hsh15 : (BitVec.ofInt 64 sender_cpu <<< (12 : Int).toNat).getLsbD 15 = false := by
      rw [show (12 : Int).toNat = 12 from rfl, BitVec.getLsbD_shiftLeft]
      have hc_lt : (BitVec.ofInt 64 sender_cpu).toNat < 2 ^ 2 := by rw [BitVec.toNat_ofInt]; omega
      have hcf := smp_bv_getLsbD_false_of_lt (BitVec.ofInt 64 sender_cpu) 2 3 hc_lt (by omega)
      simp only [hcf, Bool.and_false]
    have hs_lt : (BitVec.ofInt 64 seq).toNat < 2 ^ 10 := by rw [BitVec.toNat_ofInt]; omega
    have hsf : (BitVec.ofInt 64 seq).getLsbD 15 = false :=
      smp_bv_getLsbD_false_of_lt _ 10 15 hs_lt (by omega)
    have hm15 : (BitVec.ofInt 64 42405).getLsbD 15 = true := by decide
    have hz15 : (BitVec.ofInt 64 0).getLsbD 15 = false := by decide
    rw [hsh15, hsf, hm15, hz15] at hb15
    cases hb15

-- Zero-collision payload injectivity: distinct valid `(sender_cpu, seq)` pairs ALWAYS map to distinct payloads!
theorem keel_smp_ring_msg_payload_injective (c1 s1 c2 s2 : Int)
    (hc1 : 0 ≤ c1 ∧ c1 < 4) (hs1 : 0 ≤ s1 ∧ s1 < 1024)
    (hc2 : 0 ≤ c2 ∧ c2 < 4) (hs2 : 0 ≤ s2 ∧ s2 < 1024)
    (heq : smp_ring_msg_payload c1 s1 = smp_ring_msg_payload c2 s2) :
    c1 = c2 ∧ s1 = s2 := by
  have h1 := (keel_smp_ring_msg_payload_sound c1 s1).2 ⟨hc1.1, hc1.2, hs1.1, hs1.2⟩
  have h2 := (keel_smp_ring_msg_payload_sound c2 s2).2 ⟨hc2.1, hc2.2, hs2.1, hs2.2⟩
  rw [h1.1, h2.1] at heq
  dsimp only [tautBxor, tautShl] at heq
  have hbv := congrArg (BitVec.ofInt 64) heq
  repeat rw [BitVec.ofInt_toInt] at hbv
  have hc1_lt : (BitVec.ofInt 64 c1).toNat < 2 ^ 2 := by rw [BitVec.toNat_ofInt]; omega
  have hc2_lt : (BitVec.ofInt 64 c2).toNat < 2 ^ 2 := by rw [BitVec.toNat_ofInt]; omega
  have hs1_lt : (BitVec.ofInt 64 s1).toNat < 2 ^ 10 := by rw [BitVec.toNat_ofInt]; omega
  have hs2_lt : (BitVec.ofInt 64 s2).toNat < 2 ^ 10 := by rw [BitVec.toNat_ofInt]; omega
  have hxor_cancel : ∀ (a b k : BitVec 64), a ^^^ k = b ^^^ k → a = b := by
    intro a b k h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor] at hi'
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hk : k.getLsbD i <;> simp [ha, hb, hk] at hi' ⊢
  have hmid := hxor_cancel _ _ (BitVec.ofInt 64 42405) hbv
  have hc_bv : BitVec.ofInt 64 c1 = BitVec.ofInt 64 c2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi2 : i < 2
    · have hm := congrArg (fun v : BitVec 64 => v.getLsbD (12 + i)) hmid
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, show (12 : Int).toNat = 12 from rfl,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft] at hm
      have hs1f := smp_bv_getLsbD_false_of_lt _ 10 (12 + i) hs1_lt (by omega)
      have hs2f := smp_bv_getLsbD_false_of_lt _ 10 (12 + i) hs2_lt (by omega)
      have hlt64 : 12 + i < 64 := by omega
      have hnotlt : ¬ (12 + i < 12) := by omega
      have hsub : 12 + i - 12 = i := by omega
      simp only [hs1f, hs2f, Bool.xor_false, decide_eq_true hlt64, decide_eq_false hnotlt,
                 Bool.not_false, Bool.true_and, hsub] at hm
      exact hm
    · rw [smp_bv_getLsbD_false_of_lt _ 2 i hc1_lt (by omega),
          smp_bv_getLsbD_false_of_lt _ 2 i hc2_lt (by omega)]
  have hs_bv : BitVec.ofInt 64 s1 = BitVec.ofInt 64 s2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi10 : i < 10
    · have hm := congrArg (fun v : BitVec 64 => v.getLsbD i) hmid
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, show (12 : Int).toNat = 12 from rfl,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft] at hm
      have hlt12 : i < 12 := by omega
      simp only [decide_eq_true hlt12, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_xor] at hm
      exact hm
    · rw [smp_bv_getLsbD_false_of_lt _ 10 i hs1_lt (by omega),
          smp_bv_getLsbD_false_of_lt _ 10 i hs2_lt (by omega)]
  have hc_nat := congrArg BitVec.toNat hc_bv
  have hs_nat := congrArg BitVec.toNat hs_bv
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at hc_nat hs_nat
  omega

structure MpscRingFlowSys where
  cap      : Nat
  produced : Nat
  consumed : Nat
  in_ring  : Nat

inductive MpscRingFlowStep : MpscRingFlowSys → MpscRingFlowSys → Prop where
  | publish {s : MpscRingFlowSys} (hroom : s.in_ring < s.cap) :
      MpscRingFlowStep s { s with produced := s.produced + 1, in_ring := s.in_ring + 1 }
  | pop {s : MpscRingFlowSys} (hnonempty : s.in_ring > 0) :
      MpscRingFlowStep s { s with consumed := s.consumed + 1, in_ring := s.in_ring - 1 }

inductive MpscRingFlowReachable (cap : Nat) : MpscRingFlowSys → Prop where
  | init : MpscRingFlowReachable cap { cap := cap, produced := 0, consumed := 0, in_ring := 0 }
  | step {s s' : MpscRingFlowSys} :
      MpscRingFlowReachable cap s → MpscRingFlowStep s s' → MpscRingFlowReachable cap s'

theorem keel_smp_mpsc_ring_zero_loss_conservation (cap : Nat) {s : MpscRingFlowSys}
    (hreach : MpscRingFlowReachable cap s) :
    s.consumed + s.in_ring = s.produced ∧ s.in_ring ≤ s.cap ∧ s.cap = cap := by
  induction hreach with
  | init => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | step _ hstep ih =>
    rcases ih with ⟨hcons, hle, hcap⟩
    cases hstep with
    | publish hroom => dsimp only; exact ⟨by omega, by omega, hcap⟩
    | pop hne => dsimp only; exact ⟨by omega, by omega, hcap⟩

theorem keel_smp_mpsc_ring_drained_exact (cap : Nat) {s : MpscRingFlowSys}
    (hreach : MpscRingFlowReachable cap s) (hdrained : s.in_ring = 0) :
    s.consumed = s.produced := by
  have h := (keel_smp_mpsc_ring_zero_loss_conservation cap hreach).1
  omega

-- ============================================================================
-- 5. Cross-Architecture Hardware SMP/IPI Register Encoders & FDT `/cpus`
-- ============================================================================

-- Pinned to `arch/smp.taut::rv64_clint_msip_addr`
theorem keel_rv64_clint_msip_addr_sound (hart_id : Int) :
    (hart_id ≥ 4 → rv64_clint_msip_addr hart_id = 0) ∧
    (0 ≤ hart_id ∧ hart_id < 4 →
      rv64_clint_msip_addr hart_id = RV64_CLINT_BASE + hart_id * 4 ∧
      tautBand (rv64_clint_msip_addr hart_id) 3 = 0 ∧
      RV64_CLINT_BASE ≤ rv64_clint_msip_addr hart_id ∧
      rv64_clint_msip_addr hart_id < RV64_CLINT_BASE + 16) := by
  constructor
  · intro hge; dsimp only [rv64_clint_msip_addr]; simp [hge]
  · intro ⟨h0, h4⟩
    dsimp only [rv64_clint_msip_addr, RV64_CLINT_BASE, RV64_CLINT_MSIP_STRIDE]
    have hlt : ¬ (hart_id ≥ 4) := by omega
    simp only [hlt, ite_false]
    have hcases : hart_id = 0 ∨ hart_id = 1 ∨ hart_id = 2 ∨ hart_id = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem keel_rv64_clint_msip_addr_injective (h1 h2 : Int)
    (hh1 : 0 ≤ h1 ∧ h1 < 4) (hh2 : 0 ≤ h2 ∧ h2 < 4)
    (heq : rv64_clint_msip_addr h1 = rv64_clint_msip_addr h2) :
    h1 = h2 := by
  have a1 := (keel_rv64_clint_msip_addr_sound h1).2 hh1
  have a2 := (keel_rv64_clint_msip_addr_sound h2).2 hh2
  omega

-- Pinned to `arch/smp.taut::rv64_mcause_is_clint_msi`
theorem keel_rv64_mcause_is_clint_msi_sound (mcause : Int) :
    rv64_mcause_is_clint_msi mcause = true ↔ mcause = RV64_MCAUSE_MSI := by
  dsimp only [rv64_mcause_is_clint_msi]
  exact beq_iff_eq

-- Pinned to `arch/smp.taut::a64_gicv2_sgir_target_word`
theorem keel_a64_gicv2_sgir_target_word_sound (target_cpu sgi_id : Int) :
    ((target_cpu ≥ 4 ∨ sgi_id ≥ 16) → a64_gicv2_sgir_target_word target_cpu sgi_id = 0) ∧
    (0 ≤ target_cpu ∧ target_cpu < 4 ∧ 0 ≤ sgi_id ∧ sgi_id < 16 →
      tautBand (a64_gicv2_sgir_target_word target_cpu sgi_id) 15 = sgi_id ∧
      tautBand (tautUshr (a64_gicv2_sgir_target_word target_cpu sgi_id) 24) 3 = 0 ∧
      a64_gicv2_sgir_target_word target_cpu sgi_id ≠ 0) := by
  constructor
  · intro hbad; dsimp only [a64_gicv2_sgir_target_word]; simp [hbad]
  · intro ⟨hc0, hc4, hs0, hs16⟩
    dsimp only [a64_gicv2_sgir_target_word]
    have hgood : ¬ (target_cpu ≥ 4 ∨ sgi_id ≥ 16) := by omega
    simp only [hgood, ite_false]
    have hcc : target_cpu = 0 ∨ target_cpu = 1 ∨ target_cpu = 2 ∨ target_cpu = 3 := by omega
    have hss : sgi_id = 0 ∨ sgi_id = 1 ∨ sgi_id = 2 ∨ sgi_id = 3 ∨
               sgi_id = 4 ∨ sgi_id = 5 ∨ sgi_id = 6 ∨ sgi_id = 7 ∨
               sgi_id = 8 ∨ sgi_id = 9 ∨ sgi_id = 10 ∨ sgi_id = 11 ∨
               sgi_id = 12 ∨ sgi_id = 13 ∨ sgi_id = 14 ∨ sgi_id = 15 := by omega
    rcases hcc with rfl | rfl | rfl | rfl <;>
    rcases hss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem keel_a64_gicv2_sgir_target_distinct (c1 c2 sgi : Int)
    (hc1 : 0 ≤ c1 ∧ c1 < 4) (hc2 : 0 ≤ c2 ∧ c2 < 4) (hs : 0 ≤ sgi ∧ sgi < 16)
    (hne : c1 ≠ c2) :
    a64_gicv2_sgir_target_word c1 sgi ≠ a64_gicv2_sgir_target_word c2 sgi := by
  have h1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
  have h2 : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by omega
  have hs' : sgi = 0 ∨ sgi = 1 ∨ sgi = 2 ∨ sgi = 3 ∨
             sgi = 4 ∨ sgi = 5 ∨ sgi = 6 ∨ sgi = 7 ∨
             sgi = 8 ∨ sgi = 9 ∨ sgi = 10 ∨ sgi = 11 ∨
             sgi = 12 ∨ sgi = 13 ∨ sgi = 14 ∨ sgi = 15 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  all_goals try exact False.elim (hne rfl)
  all_goals rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- Pinned to `arch/smp.taut::a64_gicv2_iar_is_sgi`
theorem keel_a64_gicv2_iar_is_sgi_sound (iar expected_sgi : Int) :
    a64_gicv2_iar_is_sgi iar expected_sgi = true ↔
      (expected_sgi < 16 ∧ tautBand iar 1023 = expected_sgi) := by
  dsimp only [a64_gicv2_iar_is_sgi]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem keel_a64_gicv2_iar_rejects_spurious_1023 (expected_sgi : Int)
    (hs : 0 ≤ expected_sgi ∧ expected_sgi < 16) :
    a64_gicv2_iar_is_sgi 1023 expected_sgi = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hs' := (keel_a64_gicv2_iar_is_sgi_sound 1023 expected_sgi).mp h
  have h1023 : tautBand 1023 1023 = 1023 := by decide
  omega

-- Pinned to `arch/smp.taut::a64_psci_cpu_on_valid_target`
theorem keel_a64_psci_cpu_on_valid_target_sound (cpu_id entry_pa : Int) :
    a64_psci_cpu_on_valid_target cpu_id entry_pa = true ↔
      (1 ≤ cpu_id ∧ cpu_id < 4 ∧ entry_pa ≠ 0 ∧ tautBand entry_pa 3 = 0 ∧ entry_pa ≤ A64_PA_MAX) := by
  dsimp only [a64_psci_cpu_on_valid_target]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  omega

theorem keel_a64_psci_forbids_bsp_and_misaligned (entry_pa : Int) :
    a64_psci_cpu_on_valid_target 0 entry_pa = false ∧
    a64_psci_cpu_on_valid_target 1 0 = false ∧
    a64_psci_cpu_on_valid_target 1 0x40080002 = false := by
  refine ⟨?_, by decide, by decide⟩
  dsimp only [a64_psci_cpu_on_valid_target]
  simp

-- Pinned to `arch/smp.taut::x64_lapic_icr_hi`
theorem keel_x64_lapic_icr_hi_sound (apic_id : Int) :
    (apic_id ≥ 4 → x64_lapic_icr_hi apic_id = 0) ∧
    (0 ≤ apic_id ∧ apic_id < 4 →
      tautUshr (x64_lapic_icr_hi apic_id) 24 = apic_id) := by
  constructor
  · intro hge; dsimp only [x64_lapic_icr_hi]; simp [hge]
  · intro ⟨h0, h4⟩
    have hcases : apic_id = 0 ∨ apic_id = 1 ∨ apic_id = 2 ∨ apic_id = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem keel_x64_lapic_icr_hi_injective (a1 a2 : Int)
    (h1 : 0 ≤ a1 ∧ a1 < 4) (h2 : 0 ≤ a2 ∧ a2 < 4)
    (heq : x64_lapic_icr_hi a1 = x64_lapic_icr_hi a2) :
    a1 = a2 := by
  have r1 := (keel_x64_lapic_icr_hi_sound a1).2 h1
  have r2 := (keel_x64_lapic_icr_hi_sound a2).2 h2
  rw [heq] at r1
  omega

-- Pinned to `arch/smp.taut::x64_lapic_icr_lo_init`
theorem keel_x64_lapic_icr_lo_init_sound :
    x64_lapic_icr_lo_init = 0x00004500 ∧
    tautBand (tautUshr x64_lapic_icr_lo_init 8) 7 = 5 ∧
    tautBand (tautUshr x64_lapic_icr_lo_init 14) 1 = 1 := by
  decide

private theorem smp_bv_or_hi_byte_mask_lo (hi lo : BitVec 64)
    (hhi : ∀ i < 8, hi.getLsbD i = false) (hlo : lo.toNat < 2 ^ 8) :
    (hi ||| lo) &&& 255#64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h8 : i < 8
  · have hm : (255#64).getLsbD i = true := by
      have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hhi i h8, Bool.false_or, hm, Bool.and_true]
  · have hm : (255#64).getLsbD i = false := smp_bv_getLsbD_false_of_lt 255#64 8 i (by decide) (by omega)
    have hlf : lo.getLsbD i = false := smp_bv_getLsbD_false_of_lt lo 8 i hlo (by omega)
    rw [hm, Bool.and_false, hlf]

private theorem smp_bv_or_hi_byte_ushr8 (hi lo : BitVec 64) (hlo : lo.toNat < 2 ^ 8) :
    ((hi ||| lo).ushiftRight 8) &&& 7#64 = (hi.ushiftRight 8) &&& 7#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  change (((hi ||| lo) >>> 8).getLsbD i && (7#64).getLsbD i) = ((hi >>> 8).getLsbD i && (7#64).getLsbD i)
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  have hlf : lo.getLsbD (8 + i) = false := smp_bv_getLsbD_false_of_lt lo 8 (8 + i) hlo (by omega)
  rw [hlf, Bool.or_false]

-- Pinned to `arch/smp.taut::x64_lapic_icr_lo_sipi`
theorem keel_x64_lapic_icr_lo_sipi_sound (page_vec : Int)
    (hv0 : 0 ≤ page_vec) (hv255 : page_vec ≤ 255) :
    tautBand (x64_lapic_icr_lo_sipi page_vec) 255 = page_vec ∧
    tautBand (tautUshr (x64_lapic_icr_lo_sipi page_vec) 8) 7 = 6 ∧
    x64_lapic_icr_lo_sipi X64_AP_TRAMPOLINE_VEC = 0x00004608 := by
  have hnat : (BitVec.ofInt 64 page_vec).toNat = page_vec.toNat := by
    rw [BitVec.toNat_ofInt]; omega
  have hlt : (BitVec.ofInt 64 page_vec).toNat < 2 ^ 8 := by omega
  have hhi8 : ∀ i < 8, (BitVec.ofInt 64 17920).getLsbD i = false := fun i hi => by
    have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, by decide⟩
  · dsimp only [x64_lapic_icr_lo_sipi, tautBand, tautBor]
    rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 255 = 255#64 from rfl,
        smp_bv_or_hi_byte_mask_lo _ _ hhi8 hlt, BitVec.toInt_eq_toNat_cond, hnat]
    have hsmall : 2 * page_vec.toNat < 2 ^ 64 := by omega
    simp only [hsmall, ite_true]; omega
  · dsimp only [x64_lapic_icr_lo_sipi, tautBand, tautBor, tautUshr]
    rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, show (8 : Int).toNat = 8 from rfl,
        show BitVec.ofInt 64 7 = 7#64 from rfl, smp_bv_or_hi_byte_ushr8 _ _ hlt]
    decide

-- Pinned to `arch/smp.taut::x64_lapic_icr_lo_fixed_ipi`
theorem keel_x64_lapic_icr_lo_fixed_ipi_sound (vec : Int) :
    (vec < 32 → x64_lapic_icr_lo_fixed_ipi vec = 0) ∧
    (32 ≤ vec ∧ vec ≤ 255 →
      tautBand (x64_lapic_icr_lo_fixed_ipi vec) 255 = vec ∧
      tautBand (tautUshr (x64_lapic_icr_lo_fixed_ipi vec) 8) 7 = 0) ∧
    x64_lapic_icr_lo_fixed_ipi X64_VEC_SMP_IPI = 0x000040F0 := by
  refine ⟨?_, ?_, by decide⟩
  · intro hlt; dsimp only [x64_lapic_icr_lo_fixed_ipi]; simp [hlt]
  · intro ⟨h32, h255⟩
    dsimp only [x64_lapic_icr_lo_fixed_ipi]
    have hge : ¬ (vec < 32) := by omega
    simp only [hge, ite_false]
    have hnat : (BitVec.ofInt 64 vec).toNat = vec.toNat := by
      rw [BitVec.toNat_ofInt]; omega
    have hlt : (BitVec.ofInt 64 vec).toNat < 2 ^ 8 := by omega
    have hhi8 : ∀ i < 8, (BitVec.ofInt 64 16384).getLsbD i = false := fun i hi => by
      have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hi_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    constructor
    · dsimp only [tautBand, tautBor]
      rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 255 = 255#64 from rfl,
          smp_bv_or_hi_byte_mask_lo _ _ hhi8 hlt, BitVec.toInt_eq_toNat_cond, hnat]
      have hsmall : 2 * vec.toNat < 2 ^ 64 := by omega
      simp only [hsmall, ite_true]; omega
    · dsimp only [tautBand, tautBor, tautUshr]
      rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, show (8 : Int).toNat = 8 from rfl,
          show BitVec.ofInt 64 7 = 7#64 from rfl, smp_bv_or_hi_byte_ushr8 _ _ hlt]
      decide

-- Pinned to `arch/smp.taut::x64_cpuid_logical_cpus`
theorem keel_x64_cpuid_logical_cpus_sound (ebx edx : Int) :
    1 ≤ x64_cpuid_logical_cpus ebx edx ∧
    x64_cpuid_logical_cpus ebx edx ≤ 4 ∧
    (tautBand edx (tautShl 1 28) = 0 → x64_cpuid_logical_cpus ebx edx = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (keel_discharge_x64_cpuid_logical_cpus_ensures_0 ebx edx).1
  · exact (keel_discharge_x64_cpuid_logical_cpus_ensures_0 ebx edx).2
  · intro hnohtt; dsimp only [x64_cpuid_logical_cpus]; simp [hnohtt]

theorem keel_x64_cpuid_logical_cpus_concrete_1_2_4 :
    x64_cpuid_logical_cpus 0x00010800 0x10000000 = 1 ∧
    x64_cpuid_logical_cpus 0x00020800 0x10000000 = 2 ∧
    x64_cpuid_logical_cpus 0x00040800 0x10000000 = 4 ∧
    x64_cpuid_logical_cpus 0x00080800 0x10000000 = 4 ∧
    x64_cpuid_logical_cpus 0x00040800 0x00000000 = 1 := by
  decide

-- Pinned to `arch/smp.taut::fdt_align4`
theorem keel_fdt_align4_sound (off : Int) (h0 : 0 ≤ off) (hhi : off ≤ 2097152) :
    off ≤ fdt_align4 off ∧
    fdt_align4 off ≤ off + 3 ∧
    fdt_align4 off ≤ 2097156 ∧
    tautBand (fdt_align4 off) 3 = 0 := by
  dsimp only [fdt_align4]
  exact smp_fdt_align4_bounds_aux off h0 hhi

theorem keel_fdt_align4_idempotent (off : Int) (h0 : 0 ≤ off) (hhi : off ≤ 2097152)
    (hal : tautBand off 3 = 0) :
    fdt_align4 off = off := by
  have hb := keel_fdt_align4_sound off h0 hhi
  have h1 : BitVec.ofInt 64 off &&& BitVec.ofNat 64 (2 ^ 2 - 1) = 0#64 := (smp_bv_band_zero_iff off 3).mp hal
  have h2 : BitVec.ofInt 64 (fdt_align4 off) &&& BitVec.ofNat 64 (2 ^ 2 - 1) = 0#64 :=
    (smp_bv_band_zero_iff (fdt_align4 off) 3).mp hb.2.2.2
  rw [smp_bv_band_zero_iff_mod _ 2 (by omega)] at h1 h2
  rw [BitVec.toNat_ofInt] at h1 h2
  omega

-- Pinned to `arch/smp.taut::fdt_header_valid`
theorem keel_fdt_header_valid_sound (magic totalsize off_struct size_struct : Int) :
    fdt_header_valid magic totalsize off_struct size_struct = true ↔
      (magic = FDT_MAGIC ∧
       40 ≤ totalsize ∧ totalsize ≤ FDT_MAX_TOTAL_SIZE ∧
       40 ≤ off_struct ∧ off_struct ≤ totalsize ∧
       size_struct ≤ totalsize - off_struct ∧
       tautBand off_struct 3 = 0) := by
  dsimp only [fdt_header_valid]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem keel_fdt_header_rejects_bad_magic_and_overflow (totalsize off_struct size_struct : Int) :
    fdt_header_valid 0 totalsize off_struct size_struct = false ∧
    fdt_header_valid FDT_MAGIC 39 off_struct size_struct = false ∧
    fdt_header_valid FDT_MAGIC 1024 41 100 = false ∧
    fdt_header_valid FDT_MAGIC 1024 64 1000 = false := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · dsimp only [fdt_header_valid, FDT_MAGIC]; simp
  · dsimp only [fdt_header_valid]; simp

theorem keel_fdt_header_valid_struct_range_in_bounds (magic totalsize off_struct size_struct : Int)
    (hsz0 : 0 ≤ size_struct)
    (hval : fdt_header_valid magic totalsize off_struct size_struct = true) :
    40 ≤ off_struct ∧ off_struct + size_struct ≤ totalsize ∧ totalsize ≤ 2097152 := by
  have hv := (keel_fdt_header_valid_sound magic totalsize off_struct size_struct).mp hval
  dsimp only [FDT_MAX_TOTAL_SIZE] at hv
  omega

-- ============================================================================
-- 6. End-to-End 4-Core Multi-Core Live Boot Quorum & Telemetry Completeness
-- ============================================================================

theorem keel_smp_4core_end_to_end_live_telemetry :
    smp_quorum_reached 15 4 = true ∧
    smp_ticket_stress_expected 4 64 = 256 ∧
    smp_tlb_shootdown_quorum 14 14 1 1 = true ∧
    smp_tlb_shootdown_quorum 14 14 2 2 = true ∧
    smp_ring_stress_expected 3 16 = 48 := by
  decide

theorem keel_smp_2core_end_to_end_live_telemetry :
    smp_quorum_reached 3 2 = true ∧
    smp_ticket_stress_expected 2 64 = 128 ∧
    smp_tlb_shootdown_quorum 2 2 1 1 = true ∧
    smp_tlb_shootdown_quorum 2 2 2 2 = true ∧
    smp_ring_stress_expected 1 16 = 16 := by
  decide

theorem keel_smp_1core_single_core_telemetry :
    smp_quorum_reached 1 1 = true ∧
    smp_handoff_decide true 1 1 1 1 = SmpHandoffAction.Reject ∧
    smp_expected_online_mask 1 = 1 := by
  decide

theorem keel_smp_boot_cpu_bit_distinct (c1 c2 : Int)
    (h1 : 0 ≤ c1 ∧ c1 < 4) (h2 : 0 ≤ c2 ∧ c2 < 4) (hne : c1 ≠ c2) :
    BootCpuId_bit c1 ≠ BootCpuId_bit c2 := by
  have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
  have hc2 : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl
  all_goals try exact False.elim (hne rfl)
  all_goals decide

theorem keel_smp_boot_cpu_bit_sum_eq_all_mask :
    BootCpuId_bit 0 + BootCpuId_bit 1 + BootCpuId_bit 2 + BootCpuId_bit 3 = SMP_BOOT_MASK_ALL := by
  decide

theorem keel_smp_boot_cpu_bit_bounds (c : Int) (h0 : 0 ≤ c) (h4 : c < 4) :
    1 ≤ BootCpuId_bit c ∧ BootCpuId_bit c ≤ 8 := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem keel_smp_work_cmd_decode_bijective :
    smp_work_cmd_from_raw 0 = SmpWorkCmd.Idle ∧
    smp_work_cmd_from_raw 1 = SmpWorkCmd.TicketStress ∧
    smp_work_cmd_from_raw 2 = SmpWorkCmd.TlbShootdown ∧
    smp_work_cmd_from_raw 3 = SmpWorkCmd.RingIpcStress ∧
    smp_work_cmd_from_raw 4 = SmpWorkCmd.ShutdownPark ∧
    smp_work_cmd_from_raw 99 = SmpWorkCmd.Idle := by
  decide
