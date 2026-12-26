-- Keel Arch (x86_64) — Machine-Checked Formal Parity Proofs & Tri-Arch Metatheorems
-- Standalone Lean 4.36.0 (0 Mathlib, 0 sorry, 0 admit, 0 custom axioms).
--
-- Proves full formal verification parity for `arch/x86_64.taut` & `arch/x86_64_sched.taut`
-- alongside `arch/riscv64.taut` and `arch/aarch64.taut`:
--   1. Exact-type discharges for ALL 10 deferred obligations of `arch/x86_64_sched.taut`
--   2. Source-pinned `@verify.lean` soundness theorems for CR4/EFER/LAPIC LVT timer,
--      nested `cli`/`sti` IRQ-lock depth & non-underflow, APIC timer preemption gating,
--      Ring-3 `iretq` hardware-frame canonical VA + privilege safety (CVE-2014-4699),
--      CR3 address-space switch + PCID + cross-core TLB shootdown + capability isolation,
--      Ring-0 context-switch safety composition, LAPIC EOI exception rejection, & COM1 port bounds
--   3. `boot_x64` (`x86_64-freestanding`) target-delta parity theorems
--   4. Unified Tri-Architecture (`RV64 Sv39` + `AArch64 Stage-1` + `x86_64 4-Level PT`)
--      W^X & privilege-return sanitization parity metatheorem!

import TautSpecDefsCommon
import TautSpecDefs
import TautSpecDefsA64
import TautSpecDefsX64
import KeelMetatheory

set_option linter.unusedVariables false

open boot

-- ============================================================================
-- 1. Exact-Type Discharges for `arch/x86_64_sched.taut` (10/10)
-- ============================================================================

theorem keel_discharge_x64_irq_lock_exit_action_ensures_0 :
    boot.taut_obl_prop_x64_irq_lock_exit_action_ensures_0 := by
  intro depth saved_if
  dsimp only [x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h0b : (depth == 0) = false := beq_eq_false_iff_ne.mpr h0
      cases saved_if <;> simp [h0, h1, h0b]

theorem keel_discharge_x64_irq_lock_exit_action_ensures_1 :
    boot.taut_obl_prop_x64_irq_lock_exit_action_ensures_1 := by
  intro depth saved_if
  dsimp only [x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h1b : (depth == 1) = false := beq_eq_false_iff_ne.mpr h1
      cases saved_if <;> simp [h0, h1, h1b]

theorem keel_discharge_x64_irq_lock_exit_action_ensures_2 :
    boot.taut_obl_prop_x64_irq_lock_exit_action_ensures_2 := by
  intro depth saved_if
  dsimp only [x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h0b : (depth != 0) = true := bne_iff_ne.mpr h0
      have h1b : (depth == 1) = false := beq_eq_false_iff_ne.mpr h1
      cases saved_if <;> simp [h0, h1, h0b, h1b]

theorem keel_discharge_x64_sched_preempt_decide_ensures_0 :
    boot.taut_obl_prop_x64_sched_preempt_decide_ensures_0 := by
  intro in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only [x64_sched_preempt_decide]
  by_cases hm : tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT = 0
  · have hmb : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) != 0) = false := by
      simp [hm]
    by_cases hv : tautBand lvt_timer 255 < X64_LAPIC_TIMER_VEC_MIN
    · simp [hmb, hv]
    · by_cases hld : lock_depth = 0
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb, hv, hld]
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb, hv, hld]
  · have hmb : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) != 0) = true := bne_iff_ne.mpr hm
    simp [hmb]

theorem keel_discharge_x64_sched_preempt_decide_ensures_1 :
    boot.taut_obl_prop_x64_sched_preempt_decide_ensures_1 := by
  intro in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only [x64_sched_preempt_decide]
  by_cases hm : tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT = 0
  · have hmb0 : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) == 0) = true := beq_iff_eq.mpr hm
    have hmb1 : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) != 0) = false := by simp [hm]
    by_cases hv : tautBand lvt_timer 255 < X64_LAPIC_TIMER_VEC_MIN
    · have hge : ¬ (tautBand lvt_timer 255 ≥ X64_LAPIC_TIMER_VEC_MIN) := by omega
      simp [hmb0, hmb1, hv, hge]
    · have hge : tautBand lvt_timer 255 ≥ X64_LAPIC_TIMER_VEC_MIN := by omega
      by_cases hld : lock_depth = 0
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb0, hmb1, hv, hge, hld]
      · have hldb : (lock_depth == 0) = false := beq_eq_false_iff_ne.mpr hld
        cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb0, hmb1, hv, hge, hld, hldb]
  · have hmb0 : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) == 0) = false := beq_eq_false_iff_ne.mpr hm
    have hmb1 : ((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) != 0) = true := bne_iff_ne.mpr hm
    simp [hmb0, hmb1]

theorem keel_discharge_x64_cr3_switch_decide_ensures_0 :
    boot.taut_obl_prop_x64_cr3_switch_decide_ensures_0 := by
  intro target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  dsimp only [x64_cr3_switch_decide]
  generalize hb_pa :
    (((target_pml4_pa != 0) && ((tautBand target_pml4_pa 4095) == 0)) &&
      (decide (target_pml4_pa ≤ X64_PA_MAX))) = b_pa
  generalize hb_le : decide (target_pcid ≤ 4095) = b_le
  generalize hb_en : (pcid_enabled || (target_pcid == 0)) = b_en
  cases b_pa <;> cases b_le <;> cases b_en <;> cases owner_valid <;> cases cap_ok <;>
    by_cases hsd : shootdown_pending_mask = 0
  all_goals try (have hsdb : (shootdown_pending_mask == 0) = false := beq_eq_false_iff_ne.mpr hsd; simp [hsd, hsdb])
  all_goals try (simp [hsd])
  split <;> decide

theorem keel_discharge_x64_cr3_switch_decide_ensures_1 :
    boot.taut_obl_prop_x64_cr3_switch_decide_ensures_1 := by
  intro target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  dsimp only [x64_cr3_switch_decide]
  generalize hb_pa :
    (((target_pml4_pa != 0) && ((tautBand target_pml4_pa 4095) == 0)) &&
      (decide (target_pml4_pa ≤ X64_PA_MAX))) = b_pa
  generalize hb_pcid :
    ((decide (target_pcid ≤ 4095)) && (pcid_enabled || (target_pcid == 0))) = b_pcid
  cases b_pa <;> cases b_pcid <;> cases owner_valid <;> cases cap_ok <;>
    by_cases hsd : shootdown_pending_mask = 0
  all_goals try (simp [hsd])
  by_cases hp0 : target_pcid = 0
  · cases pcid_enabled <;> simp [hp0]
  · have hp0b : (target_pcid != 0) = true := bne_iff_ne.mpr hp0
    by_cases hpfn : x64_cr3_pfn old_cr3 = tautBand (tautUshr target_pml4_pa 12) X64_PFN_MAX
    · by_cases hpc : tautBand old_cr3 4095 = target_pcid
      · cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpc]
      · have hpcb : ((tautBand old_cr3 4095) == target_pcid) = false := beq_eq_false_iff_ne.mpr hpc
        cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpc, hpcb]
    · have hpfnb : ((x64_cr3_pfn old_cr3) == (tautBand (tautUshr target_pml4_pa 12) X64_PFN_MAX)) = false :=
        beq_eq_false_iff_ne.mpr hpfn
      cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpfnb]

theorem keel_discharge_x64_cr3_as_isolated_ensures_0 :
    boot.taut_obl_prop_x64_cr3_as_isolated_ensures_0 :=
  fun _ _ _ => rfl

theorem keel_discharge_x64_context_switch_safe_ensures_0 :
    boot.taut_obl_prop_x64_context_switch_safe_ensures_0 := by
  intro irq_masked next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss
  dsimp only [x64_context_switch_safe]
  simp only [Bool.and_assoc]

theorem keel_discharge_x64_apic_eoi_decide_ensures_0 :
    boot.taut_obl_prop_x64_apic_eoi_decide_ensures_0 := by
  intro irq_in_service vec
  dsimp only [x64_apic_eoi_decide]
  cases irq_in_service <;> by_cases h : vec ≥ 32 <;> simp [h]

-- ============================================================================
-- 2. Source-Pinned `@verify.lean` Soundness Theorems (`arch/x86_64*.taut`, 13/13)
-- ============================================================================

-- Pinned to `arch/x86_64.taut::x64_cr4_kernel_mask`
theorem keel_x64_cr4_kernel_mask_sound (has_smep : Bool) :
    tautBand (x64_cr4_kernel_mask has_smep) X64_CR4_PAE = X64_CR4_PAE ∧
    ((tautBand (x64_cr4_kernel_mask has_smep) X64_CR4_SMEP != 0) = has_smep) :=
  ⟨keel_discharge_x64_cr4_kernel_mask_ensures_0 has_smep,
   keel_discharge_x64_cr4_kernel_mask_ensures_1 has_smep⟩

-- Pinned to `arch/x86_64.taut::x64_efer_has_lme_and_nxe`
theorem keel_x64_efer_lme_nxe_sound (efer : Int) :
    x64_efer_has_lme_and_nxe efer =
      ((tautBand efer X64_EFER_LME != 0) && (tautBand efer X64_EFER_NXE != 0)) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_lapic_lvt_timer`
theorem keel_x64_lapic_lvt_timer_sound (vec : Int) (periodic masked : Bool) (h_vec : vec ≥ 32) :
    let lvt := x64_lapic_lvt_timer vec periodic masked
    tautBand lvt 255 = tautBand vec 255 ∧
    ((tautBand lvt X64_LAPIC_LVT_MASK_BIT != 0) = masked) ∧
    ((tautBand lvt X64_LAPIC_LVT_PERIODIC_BIT != 0) = periodic) :=
  ⟨keel_discharge_x64_lapic_lvt_timer_ensures_0 vec periodic masked h_vec,
   keel_discharge_x64_lapic_lvt_timer_ensures_1 vec periodic masked h_vec,
   keel_discharge_x64_lapic_lvt_timer_ensures_2 vec periodic masked h_vec⟩

-- Pinned to `arch/x86_64_sched.taut::x64_rflags_if_enabled`
theorem keel_x64_rflags_if_enabled_sound (rflags : Int) :
    x64_rflags_if_enabled rflags = (tautBand rflags X64_RFLAGS_IF_BIT != 0) :=
  rfl

-- Pinned to `arch/x86_64_sched.taut::x64_irq_lock_enter_depth`
theorem keel_x64_irq_lock_enter_sound (depth : Int) (h : depth < X64_MAX_IRQ_LOCK_DEPTH) :
    x64_irq_lock_enter_depth depth = depth + 1 ∧
    x64_irq_lock_enter_depth depth ≤ X64_MAX_IRQ_LOCK_DEPTH :=
  ⟨taut_obl_x64_irq_lock_enter_depth_ensures_0 depth h,
   taut_obl_x64_irq_lock_enter_depth_ensures_1 depth h⟩

-- Pinned to `arch/x86_64_sched.taut::x64_irq_lock_exit_action`
theorem keel_x64_irq_lock_exit_sound (depth : Int) (saved_if : Bool) :
    ((x64_irq_lock_exit_action depth saved_if == X64IrqMaskAction.RejectUnderflow) = (depth == 0)) ∧
    ((x64_irq_lock_exit_action depth saved_if == X64IrqMaskAction.EnableIrq) = ((depth == 1) && saved_if)) ∧
    ((x64_irq_lock_exit_action depth saved_if == X64IrqMaskAction.KeepMasked) =
      ((depth != 0) && !((depth == 1) && saved_if))) :=
  ⟨keel_discharge_x64_irq_lock_exit_action_ensures_0 depth saved_if,
   keel_discharge_x64_irq_lock_exit_action_ensures_1 depth saved_if,
   keel_discharge_x64_irq_lock_exit_action_ensures_2 depth saved_if⟩

-- Pinned to `arch/x86_64_sched.taut::x64_sched_preempt_decide`
theorem keel_x64_sched_preempt_sound (in_ring0 irq_enabled : Bool) (lock_depth lvt_timer : Int) (has_runnable : Bool) :
    ((x64_sched_preempt_decide in_ring0 irq_enabled lock_depth lvt_timer has_runnable ==
        X64SchedPreemptAction.Reject) =
      (((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) != 0) ||
        decide (tautBand lvt_timer 255 < X64_LAPIC_TIMER_VEC_MIN))) ∧
    ((x64_sched_preempt_decide in_ring0 irq_enabled lock_depth lvt_timer has_runnable ==
        X64SchedPreemptAction.PreemptNow) =
      ((((((tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT) == 0) &&
            decide (tautBand lvt_timer 255 ≥ X64_LAPIC_TIMER_VEC_MIN)) &&
          (lock_depth == 0)) && ((!in_ring0) || irq_enabled)) && has_runnable)) :=
  ⟨keel_discharge_x64_sched_preempt_decide_ensures_0 in_ring0 irq_enabled lock_depth lvt_timer has_runnable,
   keel_discharge_x64_sched_preempt_decide_ensures_1 in_ring0 irq_enabled lock_depth lvt_timer has_runnable⟩

-- Pinned to `arch/x86_64_sched.taut::x64_trapframe_iret_safe`
theorem keel_x64_trapframe_iret_safe_sound (rip cs rflags rsp ss : Int) :
    x64_trapframe_iret_safe rip cs rflags rsp ss =
      (((((x64_va_is_user_canonical rip) && (x64_va_is_user_canonical rsp)) &&
          (cs == X64_SEL_USER_CODE)) && (ss == X64_SEL_USER_DATA)) &&
        (x64_rflags_is_user_safe rflags)) :=
  rfl

-- Pinned to `arch/x86_64_sched.taut::x64_cr3_switch_decide`
theorem keel_x64_cr3_switch_sound
    (target_pml4_pa target_pcid : Int) (pcid_enabled owner_valid cap_ok : Bool)
    (shootdown_pending_mask old_cr3 : Int) :
    let act := x64_cr3_switch_decide target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
    ((act != X64Cr3SwitchAction.Reject) =
      ((((((((target_pml4_pa != 0) && ((tautBand target_pml4_pa 4095) == 0)) &&
            decide (target_pml4_pa ≤ X64_PA_MAX)) && decide (target_pcid ≤ 4095)) &&
          (pcid_enabled || (target_pcid == 0))) && owner_valid) && cap_ok) &&
        (shootdown_pending_mask == 0))) ∧
    ((act == X64Cr3SwitchAction.SwitchPcidNoFlush) =
      (((((act != X64Cr3SwitchAction.Reject) && pcid_enabled) && (target_pcid != 0)) &&
          ((x64_cr3_pfn old_cr3) == (tautBand (tautUshr target_pml4_pa 12) X64_PFN_MAX))) &&
        ((tautBand old_cr3 4095) == target_pcid))) :=
  ⟨keel_discharge_x64_cr3_switch_decide_ensures_0 target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3,
   keel_discharge_x64_cr3_switch_decide_ensures_1 target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3⟩

-- Pinned to `arch/x86_64_sched.taut::x64_cr3_as_isolated`
theorem keel_x64_cr3_as_isolated_sound (cr3_a cr3_b : Int) (pcid_enabled : Bool) :
    x64_cr3_as_isolated cr3_a cr3_b pcid_enabled =
      (((x64_cr3_pfn cr3_a) != (x64_cr3_pfn cr3_b)) ||
        (((pcid_enabled && ((tautBand cr3_a 4095) != 0)) &&
            ((tautBand cr3_b 4095) != 0)) &&
          ((tautBand cr3_a 4095) != (tautBand cr3_b 4095)))) :=
  rfl

-- Pinned to `arch/x86_64_sched.taut::x64_context_switch_safe`
theorem keel_x64_context_switch_sound
    (irq_masked : Bool) (next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss : Int) :
    x64_context_switch_safe irq_masked next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss =
      ((((((irq_masked && ((x64_cr3_pfn next_cr3) != 0)) && ((tautUshr next_cr3 52) == 0)) &&
            (next_rsp0 != 0)) && ((tautBand next_rsp0 15) == 0)) &&
          (x64_va_is_canonical next_rsp0)) &&
        (x64_trapframe_iret_safe next_rip next_cs next_rflags next_rsp next_ss)) :=
  keel_discharge_x64_context_switch_safe_ensures_0 irq_masked next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss

-- Pinned to `arch/x86_64_sched.taut::x64_apic_eoi_decide`
theorem keel_x64_apic_eoi_sound (irq_in_service : Bool) (vec : Int) :
    (x64_apic_eoi_decide irq_in_service vec == X64ApicEoiAction.IssueEoi) =
      (irq_in_service && decide (vec ≥ 32)) :=
  keel_discharge_x64_apic_eoi_decide_ensures_0 irq_in_service vec

-- Pinned to `arch/x86_64_sched.taut::x64_com1_port_in_window`
theorem keel_x64_com1_port_in_window_sound (port : Int) :
    x64_com1_port_in_window port = (decide (port ≥ X64_PORT_COM1_BASE) && decide (port ≤ 1023)) :=
  rfl

-- ============================================================================
-- 3. Compositional x86_64 Security & Scheduler Invariant Metatheorems
-- ============================================================================

-- Nested IRQ lock (`depth ≥ 2`) NEVER re-enables interrupts (`IF=1`), regardless of `saved_if`!
theorem keel_x64_irq_lock_nested_stays_masked (depth : Int) (saved_if : Bool) (h : depth ≥ 2) :
    x64_irq_lock_exit_action depth saved_if = X64IrqMaskAction.KeepMasked := by
  dsimp only [x64_irq_lock_exit_action]
  have h0 : depth ≠ 0 := by omega
  have h1 : depth ≠ 1 := by omega
  simp [h0, h1]

-- Unbalanced unlock at `depth = 0` ALWAYS fails closed (`RejectUnderflow`)!
theorem keel_x64_irq_lock_underflow_rejected (saved_if : Bool) :
    x64_irq_lock_exit_action 0 saved_if = X64IrqMaskAction.RejectUnderflow := by
  cases saved_if <;> decide

-- Local APIC timer tick NEVER preempts while holding ANY Ring-0 scheduler lock (`lock_depth ≠ 0`)!
theorem keel_x64_sched_never_preempts_locked
    (in_ring0 irq_enabled : Bool) (lock_depth lvt_timer : Int) (has_runnable : Bool)
    (h_lock : lock_depth ≠ 0) :
    x64_sched_preempt_decide in_ring0 irq_enabled lock_depth lvt_timer has_runnable ≠
      X64SchedPreemptAction.PreemptNow := by
  intro heq
  have h1 := keel_discharge_x64_sched_preempt_decide_ensures_1 in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only at h1
  rw [heq] at h1
  have hldb : (lock_depth == 0) = false := beq_eq_false_iff_ne.mpr h_lock
  simp [hldb] at h1

-- Local APIC timer tick NEVER preempts when the LVT timer is masked or uses a CPU exception vector (`< 32`)!
theorem keel_x64_sched_never_preempts_masked_or_exc
    (in_ring0 irq_enabled : Bool) (lock_depth lvt_timer : Int) (has_runnable : Bool)
    (h_bad : tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT ≠ 0 ∨ tautBand lvt_timer 255 < X64_LAPIC_TIMER_VEC_MIN) :
    x64_sched_preempt_decide in_ring0 irq_enabled lock_depth lvt_timer has_runnable =
      X64SchedPreemptAction.Reject := by
  have h0 := keel_discharge_x64_sched_preempt_decide_ensures_0 in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only at h0
  rcases h_bad with hm | hv
  · have hmb : (tautBand lvt_timer X64_LAPIC_LVT_MASK_BIT != 0) = true := bne_iff_ne.mpr hm
    rw [hmb, Bool.true_or] at h0
    exact beq_iff_eq.mp h0
  · have hvb : decide (tautBand lvt_timer 255 < X64_LAPIC_TIMER_VEC_MIN) = true := decide_eq_true hv
    rw [hvb, Bool.or_true] at h0
    exact beq_iff_eq.mp h0

-- CVE-2014-4699 Shield: Any non-user-canonical RIP (`va >> 47 ≠ 0`, incl. non-canonical hole or higher-half kernel!)
-- is strictly rejected by `x64_trapframe_iret_safe`!
theorem keel_x64_iret_rejects_non_user_canonical_rip
    (rip cs rflags rsp ss : Int) (h_bad : x64_va_is_user_canonical rip = false) :
    x64_trapframe_iret_safe rip cs rflags rsp ss = false := by
  dsimp only [x64_trapframe_iret_safe]
  simp [h_bad]

-- Privilege Separation Shield: Ring-0 CS (`0x08`) or Ring-0 SS (`0x10`) NEVER passes `x64_trapframe_iret_safe`!
theorem keel_x64_iret_rejects_ring0_selectors (rip rflags rsp : Int) :
    x64_trapframe_iret_safe rip X64_SEL_KERNEL_CODE rflags rsp X64_SEL_USER_DATA = false ∧
    x64_trapframe_iret_safe rip X64_SEL_USER_CODE rflags rsp X64_SEL_KERNEL_DATA = false := by
  dsimp only [x64_trapframe_iret_safe, X64_SEL_KERNEL_CODE, X64_SEL_USER_CODE, X64_SEL_KERNEL_DATA, X64_SEL_USER_DATA]
  constructor <;> simp

-- Sanitized Ring-3 `RFLAGS` ALWAYS clears `RFLAGS.IF` (`x64_rflags_if_enabled = false`) and passes `x64_rflags_is_user_safe`!
theorem keel_x64_sanitized_rflags_clears_if (saved : Int) :
    x64_rflags_if_enabled (x64_rflags_sanitize_user saved) = false := by
  dsimp only [x64_rflags_if_enabled, x64_rflags_sanitize_user, X64_RFLAGS_IF_BIT,
              X64_RFLAGS_USER_ALLOWED_MASK, X64_RFLAGS_MB1]
  have hz : tautBand (tautBor (tautBand saved 2100439) 2) (tautShl 1 9) = 0 := by
    rw [show tautShl 1 9 = 512 from rfl]
    apply taut_bv_band_eq_int _ _ _ (by omega)
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_band, taut_bv_and_or, BitVec.and_assoc]
    rw [show BitVec.ofInt 64 2100439 &&& BitVec.ofInt 64 512 = 0#64 from rfl,
        show BitVec.ofInt 64 2 &&& BitVec.ofInt 64 512 = 0#64 from rfl,
        BitVec.and_zero, BitVec.or_zero]
    rfl
  simp [hz]

-- TLB Shootdown Barrier: CR3 switch ALWAYS fails closed (`Reject`) whenever ANY remote core still owes a shootdown ack!
theorem keel_x64_cr3_switch_rejects_pending_shootdown
    (target_pml4_pa target_pcid : Int) (pcid_enabled owner_valid cap_ok : Bool)
    (shootdown_pending_mask old_cr3 : Int) (h_pend : shootdown_pending_mask ≠ 0) :
    x64_cr3_switch_decide target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3 =
      X64Cr3SwitchAction.Reject := by
  have h0 := keel_discharge_x64_cr3_switch_decide_ensures_0 target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  dsimp only at h0
  have hsdb : (shootdown_pending_mask == 0) = false := beq_eq_false_iff_ne.mpr h_pend
  rw [hsdb, Bool.and_false] at h0
  cases hact : x64_cr3_switch_decide target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  · rw [hact] at h0; cases h0
  · rw [hact] at h0; cases h0
  · rfl

-- Capability Isolation Barrier: CR3 switch ALWAYS fails closed (`Reject`) on capability mismatch!
theorem keel_x64_cr3_switch_rejects_cap_mismatch
    (target_pml4_pa target_pcid : Int) (pcid_enabled owner_valid : Bool)
    (shootdown_pending_mask old_cr3 : Int) :
    x64_cr3_switch_decide target_pml4_pa target_pcid pcid_enabled owner_valid false shootdown_pending_mask old_cr3 =
      X64Cr3SwitchAction.Reject := by
  have h0 := keel_discharge_x64_cr3_switch_decide_ensures_0 target_pml4_pa target_pcid pcid_enabled owner_valid false shootdown_pending_mask old_cr3
  dsimp only at h0
  simp only [Bool.and_false, Bool.false_and] at h0
  cases hact : x64_cr3_switch_decide target_pml4_pa target_pcid pcid_enabled owner_valid false shootdown_pending_mask old_cr3
  · rw [hact] at h0; cases h0
  · rw [hact] at h0; cases h0
  · rfl

-- Address-space isolation relation `x64_cr3_as_isolated` is symmetric and irreflexive!
theorem keel_x64_cr3_as_isolated_symm (cr3_a cr3_b : Int) (pcid_enabled : Bool) :
    x64_cr3_as_isolated cr3_a cr3_b pcid_enabled = x64_cr3_as_isolated cr3_b cr3_a pcid_enabled := by
  dsimp only [x64_cr3_as_isolated]
  by_cases hp : x64_cr3_pfn cr3_a = x64_cr3_pfn cr3_b
  · have hpb1 : (x64_cr3_pfn cr3_a != x64_cr3_pfn cr3_b) = false := by simp [hp]
    have hpb2 : (x64_cr3_pfn cr3_b != x64_cr3_pfn cr3_a) = false := by simp [hp.symm]
    rw [hpb1, hpb2, Bool.false_or, Bool.false_or]
    by_cases hpa : tautBand cr3_a 4095 = 0
    · by_cases hpb : tautBand cr3_b 4095 = 0 <;> cases pcid_enabled <;> simp [hpa, hpb]
    · by_cases hpb : tautBand cr3_b 4095 = 0
      · cases pcid_enabled <;> simp [hpb]
      · by_cases heq : tautBand cr3_a 4095 = tautBand cr3_b 4095
        · cases pcid_enabled <;> simp [heq]
        · have hne1 : (tautBand cr3_a 4095 != tautBand cr3_b 4095) = true := bne_iff_ne.mpr heq
          have hne2 : (tautBand cr3_b 4095 != tautBand cr3_a 4095) = true := bne_iff_ne.mpr (Ne.symm heq)
          have ha1 : (tautBand cr3_a 4095 != 0) = true := bne_iff_ne.mpr hpa
          have hb1 : (tautBand cr3_b 4095 != 0) = true := bne_iff_ne.mpr hpb
          cases pcid_enabled <;> simp [ha1, hb1, hne1, hne2]
  · have hpb1 : (x64_cr3_pfn cr3_a != x64_cr3_pfn cr3_b) = true := bne_iff_ne.mpr hp
    have hpb2 : (x64_cr3_pfn cr3_b != x64_cr3_pfn cr3_a) = true := bne_iff_ne.mpr (Ne.symm hp)
    simp [hpb1, hpb2]

theorem keel_x64_cr3_as_isolated_irrefl (cr3 : Int) (pcid_enabled : Bool) :
    x64_cr3_as_isolated cr3 cr3 pcid_enabled = false := by
  dsimp only [x64_cr3_as_isolated]
  simp

-- Ring-0 context switch ALWAYS fails closed if IRQs are unmasked!
theorem keel_x64_context_switch_requires_masked_irq
    (next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss : Int) :
    x64_context_switch_safe false next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss = false := by
  dsimp only [x64_context_switch_safe]
  simp

-- Local APIC EOI strictly rejects all CPU exception vectors (`0..31`)!
theorem keel_x64_apic_eoi_rejects_exceptions (irq_in_service : Bool) (vec : Int) (h_exc : vec < 32) :
    x64_apic_eoi_decide irq_in_service vec = X64ApicEoiAction.Reject := by
  dsimp only [x64_apic_eoi_decide]
  have hge : ¬ (vec ≥ 32) := by omega
  simp [hge]

-- ============================================================================
-- 4. `x86_64-freestanding` Target-Delta Parity & Unified Tri-Arch Parity Theorem
-- ============================================================================

-- Verifies `boot_x64` (`TautSpecDefsX64.lean`) hardware constants match QEMU `pc` PVH x86_64 layout.
theorem keel_x64_target_delta_exact :
    boot_x64.arch_id_code = 62 ∧
    boot_x64.arch_uart_base = 1016 ∧
    boot_x64.arch_ram_base = 536870912 ∧
    boot_x64.arch_ram_end = 570425344 ∧
    boot_x64.arch_default_frame_pool_base = 537919488 ∧
    boot_x64.arch_is_user_syscall_cause X64_VEC_SYSCALL_INT80 = true ∧
    boot_x64.arch_is_user_syscall_cause 14 = false ∧
    boot_x64.arch_syscall_pc_step_for_cause X64_VEC_SYSCALL_INT80 = 0 := by
  decide

-- Unified Tri-Architecture (`RV64 Sv39` + `AArch64 Stage-1` + `x86_64 4-Level PT`) Formal Parity:
-- Across ALL THREE 64-bit hardware targets simultaneously:
--   1. Every non-W+X leaf PTE satisfies its architectural hardware W^X check,
--   2. Every sanitized user trap-return status register enforces strict unprivileged return
--      (`RV64 SPP=0/SUM=0`, `AArch64 EL0t`, `x86_64 MB1=1/IOPL=0/IF=0/TF=0`),
--   3. All 3 ELF machine IDs (`EM_RISCV=243`, `EM_AARCH64=183`, `EM_X86_64=62`) are pairwise distinct
--      and all 3 syscall trap classifiers match their exact hardware syscall cause/vector!
theorem keel_tri_arch_wx_and_priv_return_parity
    (ppn : Int) (writable executable user : Bool) (saved_status : Int)
    (h_ppn_x64 : ppn ≤ X64_PFN_MAX)
    (h_wx : ¬ (writable ∧ executable)) :
    sv39_raw_is_wx_safe (sv39_make_leaf_raw ppn true writable executable user) = true ∧
    a64_raw_is_wx_safe (a64_make_leaf_raw ppn writable executable user) = true ∧
    x64_raw_is_wx_safe (x64_make_leaf_raw ppn writable executable user) = true ∧
    tautBand (rv64_sstatus_sanitize_return saved_status) RV64_SSTATUS_RET_CLEAR_MASK = 0 ∧
    (tautBand (a64_spsr_sanitize_el0 saved_status) A64_SPSR_MODE_MASK = 0 ∧
      tautBand (a64_spsr_sanitize_el0 saved_status) A64_SPSR_EL0T_DAIF = A64_SPSR_EL0T_DAIF) ∧
    x64_rflags_is_user_safe (x64_rflags_sanitize_user saved_status) = true ∧
    boot.arch_id_code ≠ boot_a64.arch_id_code ∧
    boot.arch_id_code ≠ boot_x64.arch_id_code ∧
    boot_a64.arch_id_code ≠ boot_x64.arch_id_code := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := keel_sv39_make_leaf_wx ppn true writable executable user h_wx (by simp) (Or.inl rfl)
    dsimp only [sv39_raw_is_wx_safe]
    rcases h with hw | hx
    · simp [hw]
    · simp [hx]
  · exact keel_a64_make_leaf_passes_wx_check ppn writable executable user h_wx
  · exact (keel_x64_make_leaf_passes_wx_check ppn writable executable user h_ppn_x64 h_wx).1
  · exact keel_rv64_sstatus_return_safe saved_status
  · exact keel_a64_spsr_sanitize_el0_safe saved_status
  · exact (keel_x64_rflags_sanitize_user_safe saved_status).2.2
  · decide
  · decide
  · decide
