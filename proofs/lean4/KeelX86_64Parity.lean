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

-- ============================================================================
-- 5. BitVec Helpers & Newly Pinned `arch/x86_64.taut` Soundness Theorems (11/11)
-- ============================================================================

private theorem x64p_band_nonneg_le (x m : Int)
    (hm : 0 ≤ m ∧ m < ((2^63 : Nat) : Int)) :
    0 ≤ tautBand x m ∧ tautBand x m ≤ m := by
  dsimp only [tautBand]
  have hm_nat : (BitVec.ofInt 64 m).toNat = m.toNat := by
    rw [BitVec.toNat_ofInt]; omega
  have hle : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat ≤ (BitVec.ofInt 64 m).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hlt63 : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat < 2^63 := by omega
  rw [BitVec.toInt_eq_toNat_cond]
  have hcond : 2 * (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat < 2^64 := by omega
  simp only [hcond, ite_true]
  omega

private theorem x64p_band_exact_of_nonneg (x : Int) (w : Nat)
    (hw : w ≤ 62) (hx : 0 ≤ x ∧ x < ((2^w : Nat) : Int)) :
    tautBand x ((2^w - 1 : Nat) : Int) = x := by
  have hpow : 2^w ≤ 2^62 := Nat.pow_le_pow_right (by omega) hw
  apply taut_bv_band_eq_int x ((2^w - 1 : Nat) : Int) x (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, taut_bv_mask_getLsbD w i (by omega)]
  by_cases hiw : i < w
  · simp [hiw]
  · have hz := taut_bv_getLsbD_ofInt_zero x w i hx (by omega) (by omega)
    simp [hiw, hz]

private theorem x64p_bv_sign_ext_mask_getLsbD (i : Nat) (hi : i < 64) :
    (BitVec.ofInt 64 X64_CANONICAL_SIGN_EXT_MASK).getLsbD i = decide (48 ≤ i) := by
  dsimp only [X64_CANONICAL_SIGN_EXT_MASK]
  have h : (BitVec.ofInt 64 (-281474976710656)).toNat = 2^64 - 2^48 := by decide
  rw [BitVec.getLsbD, h]
  by_cases h48 : 48 ≤ i
  · simp only [h48, decide_true]
    have hsplit : 2^64 - 2^48 = 2^48 * (2^16 - 1) := by decide
    have h2i : 2^i = 2^48 * 2^(i - 48) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hsplit, h2i,
        Nat.mul_div_mul_left _ _ (Nat.two_pow_pos 48)]
    have hlt16 : i - 48 < 16 := by omega
    have htb : (2^16 - 1).testBit (i - 48) = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt16
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    exact htb
  · simp only [h48, decide_false]
    have hsplit : 2^64 - 2^48 = 2^i * (2^(64 - i) - 2^(48 - i)) := by
      have h1 : 2^i * 2^(64 - i) = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
      have h2 : 2^i * 2^(48 - i) = 2^48 := by rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.mul_sub, h1, h2]
    rw [Nat.testBit_eq_decide_div_mod_eq, hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    have he1 : 2^(64 - i) % 2 = 0 := by
      have : 2^(64 - i) = 2 * 2^(64 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega
    have he2 : 2^(48 - i) % 2 = 0 := by
      have : 2^(48 - i) = 2 * 2^(48 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega
    have hle : 2^(48 - i) ≤ 2^(64 - i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmod0 : (2^(64 - i) - 2^(48 - i)) % 2 = 0 := by omega
    simp [hmod0]

private theorem x64p_bv_zero_getLsbD (i : Nat) :
    (BitVec.ofInt 64 0).getLsbD i = false := by
  change (0#64 : BitVec 64).getLsbD i = false
  exact BitVec.getLsbD_zero

private theorem x64p_bv_ge64_getLsbD (bv : BitVec 64) (i : Nat) (hi : 64 ≤ i) :
    bv.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem x64p_mask9 (j : Nat) :
    (BitVec.ofInt 64 511).getLsbD j = decide (j < 9) :=
  taut_bv_mask_getLsbD 9 j (by omega)

private theorem x64p_mask12 (j : Nat) :
    (BitVec.ofInt 64 4095).getLsbD j = decide (j < 12) :=
  taut_bv_mask_getLsbD 12 j (by omega)

private theorem x64p_mask17 (j : Nat) :
    (BitVec.ofInt 64 131071).getLsbD j = decide (j < 17) :=
  taut_bv_mask_getLsbD 17 j (by omega)

private theorem x64p_bv_compose_getLsbD
    (p4 p3 p2 p1 off : Int) (i : Nat) (hi : i < 64) :
    (BitVec.ofInt 64 (x64_compose_canonical_va p4 p3 p2 p1 off)).getLsbD i =
      if i < 12 then (BitVec.ofInt 64 off).getLsbD i
      else if i < 21 then (BitVec.ofInt 64 p1).getLsbD (i - 12)
      else if i < 30 then (BitVec.ofInt 64 p2).getLsbD (i - 21)
      else if i < 39 then (BitVec.ofInt 64 p3).getLsbD (i - 30)
      else if i < 48 then (BitVec.ofInt 64 p4).getLsbD (i - 39)
      else decide (p4 ≥ 256) := by
  dsimp only [x64_compose_canonical_va]
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
             x64p_mask9, x64p_mask12, hi, decide_true, Bool.true_and]
  have hsh : (BitVec.ofInt 64 (if p4 ≥ 256 then X64_CANONICAL_SIGN_EXT_MASK else 0)).getLsbD i =
      (decide (p4 ≥ 256) && decide (48 ≤ i)) := by
    by_cases h : p4 ≥ 256
    · simp only [h, ite_true, decide_true, Bool.true_and]
      exact x64p_bv_sign_ext_mask_getLsbD i hi
    · simp only [h, ite_false, decide_false, Bool.false_and]
      exact x64p_bv_zero_getLsbD i
  rw [hsh]
  by_cases h12 : i < 12
  · simp only [h12, ite_true, decide_true,
               show ¬ (48 ≤ i) by omega,
               show i < (39 : Int).toNat by omega,
               show i < (30 : Int).toNat by omega,
               show i < (21 : Int).toNat by omega,
               show i < (12 : Int).toNat by omega,
               decide_false, Bool.and_false, Bool.not_true, Bool.false_and,
               Bool.false_or, Bool.and_true]
  · by_cases h21 : i < 21
    · simp only [h12, h21, ite_false, ite_true, decide_false, decide_true,
                 show ¬ (48 ≤ i) by omega,
                 show i < (39 : Int).toNat by omega,
                 show i < (30 : Int).toNat by omega,
                 show i < (21 : Int).toNat by omega,
                 show ¬ (i < (12 : Int).toNat) by omega,
                 show i - (12 : Int).toNat = i - 12 by omega,
                 show i - 12 < 9 by omega,
                 Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
                 Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
    · by_cases h30 : i < 30
      · simp only [h12, h21, h30, ite_false, ite_true, decide_false, decide_true,
                   show ¬ (48 ≤ i) by omega,
                   show i < (39 : Int).toNat by omega,
                   show i < (30 : Int).toNat by omega,
                   show ¬ (i < (21 : Int).toNat) by omega,
                   show ¬ (i < (12 : Int).toNat) by omega,
                   show i - (21 : Int).toNat = i - 21 by omega,
                   show i - 21 < 9 by omega,
                   show ¬ (i - (12 : Int).toNat < 9) by omega,
                   Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
                   Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
      · by_cases h39 : i < 39
        · simp only [h12, h21, h30, h39, ite_false, ite_true, decide_false, decide_true,
                     show ¬ (48 ≤ i) by omega,
                     show i < (39 : Int).toNat by omega,
                     show ¬ (i < (30 : Int).toNat) by omega,
                     show ¬ (i < (21 : Int).toNat) by omega,
                     show ¬ (i < (12 : Int).toNat) by omega,
                     show i - (30 : Int).toNat = i - 30 by omega,
                     show i - 30 < 9 by omega,
                     show ¬ (i - (21 : Int).toNat < 9) by omega,
                     show ¬ (i - (12 : Int).toNat < 9) by omega,
                     Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and,
                     Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
        · by_cases h48 : i < 48
          · simp only [h12, h21, h30, h39, h48, ite_false, ite_true, decide_false, decide_true,
                       show ¬ (48 ≤ i) by omega,
                       show ¬ (i < (39 : Int).toNat) by omega,
                       show ¬ (i < (30 : Int).toNat) by omega,
                       show ¬ (i < (21 : Int).toNat) by omega,
                       show ¬ (i < (12 : Int).toNat) by omega,
                       show i - (39 : Int).toNat = i - 39 by omega,
                       show i - 39 < 9 by omega,
                       show ¬ (i - (30 : Int).toNat < 9) by omega,
                       show ¬ (i - (21 : Int).toNat < 9) by omega,
                       show ¬ (i - (12 : Int).toNat < 9) by omega,
                       Bool.and_false, Bool.not_false,
                       Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]
          · simp only [h12, h21, h30, h39, h48, ite_false,
                       show 48 ≤ i by omega, decide_true, decide_false,
                       show ¬ (i - (39 : Int).toNat < 9) by omega,
                       show ¬ (i - (30 : Int).toNat < 9) by omega,
                       show ¬ (i - (21 : Int).toNat < 9) by omega,
                       show ¬ (i - (12 : Int).toNat < 9) by omega,
                       Bool.and_true, Bool.and_false, Bool.or_false]

private theorem x64p_bit8_of_ge256 (p4 : Int) (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) :
    (BitVec.ofInt 64 p4).getLsbD 8 = decide (p4 ≥ 256) := by
  have hmod : (p4 % ((2^64 : Nat) : Int)).toNat = p4.toNat := by omega
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, hmod, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : p4.toNat / 2^8 = if p4 ≥ 256 then 1 else 0 := by
    by_cases h : p4 ≥ 256 <;> simp only [h, ite_true, ite_false] <;> omega
  rw [hdiv]
  by_cases h : p4 ≥ 256 <;> simp [h]

private theorem x64p_ushr47_eq_iff_bits (va : Int) :
    (tautUshr va 47 = 0 ↔ ∀ i, 47 ≤ i → i < 64 → (BitVec.ofInt 64 va).getLsbD i = false) ∧
    (tautUshr va 47 = X64_CANONICAL_HIGH_TOP17 ↔
      ∀ i, 47 ≤ i → i < 64 → (BitVec.ofInt 64 va).getLsbD i = true) := by
  constructor
  · constructor
    · intro h i hi47 hi64
      have hbv : (BitVec.ofInt 64 va).ushiftRight 47 = 0#64 := by
        have := congrArg (BitVec.ofInt 64) h
        rw [taut_bv_ofInt_ushr] at this
        exact this
      have hbi := congrArg (fun bv => bv.getLsbD (i - 47)) hbv
      simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
                 show 47 + (i - 47) = i by omega] at hbi
      exact hbi
    · intro hall
      apply taut_bv_ushr_eq_int va 47 0 (by omega)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                 show (47 : Int).toNat = 47 from rfl, x64p_bv_zero_getLsbD]
      by_cases hlt : 47 + i < 64
      · exact hall (47 + i) (by omega) hlt
      · exact x64p_bv_ge64_getLsbD _ _ (by omega)
  · constructor
    · intro h i hi47 hi64
      have hbv : (BitVec.ofInt 64 va).ushiftRight 47 = BitVec.ofInt 64 131071 := by
        have := congrArg (BitVec.ofInt 64) h
        rw [taut_bv_ofInt_ushr] at this
        exact this
      have hbi := congrArg (fun bv => bv.getLsbD (i - 47)) hbv
      have hm17 : (BitVec.ofInt 64 131071).getLsbD (i - 47) = true := by
        rw [x64p_mask17]; exact decide_eq_true (by omega)
      simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                 show 47 + (i - 47) = i by omega, hm17] at hbi
      exact hbi
    · intro hall
      dsimp only [X64_CANONICAL_HIGH_TOP17]
      apply taut_bv_ushr_eq_int va 47 131071 (by omega)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                 show (47 : Int).toNat = 47 from rfl, x64p_mask17]
      by_cases hi17 : i < 17
      · simp only [hi17, decide_true]
        exact hall (47 + i) (by omega) (by omega)
      · simp only [hi17, decide_false]
        exact x64p_bv_ge64_getLsbD _ _ (by omega)

-- Pinned to `arch/x86_64.taut::x64_va_is_kernel_canonical`
theorem keel_x64_va_kernel_canonical_sound (va : Int) :
    x64_va_is_kernel_canonical va = ((tautUshr va 47) == X64_CANONICAL_HIGH_TOP17) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_raw_pfn`
theorem keel_x64_raw_pfn_sound (raw : Int) :
    x64_raw_pfn raw = tautBand (tautUshr raw 12) X64_PFN_MAX ∧
    0 ≤ x64_raw_pfn raw ∧ x64_raw_pfn raw ≤ X64_PFN_MAX := by
  refine ⟨rfl, ?_⟩
  dsimp only [x64_raw_pfn, X64_PFN_MAX]
  exact x64p_band_nonneg_le _ 1099511627775 (by omega)

-- Pinned to `arch/x86_64.taut::x64_raw_is_user`
theorem keel_x64_raw_is_user_sound (raw : Int) :
    x64_raw_is_user raw = ((tautBand raw X64_PTE_USER) != 0) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_cr3_pfn`
theorem keel_x64_cr3_pfn_sound (cr3 : Int) :
    x64_cr3_pfn cr3 = tautBand (tautUshr cr3 12) X64_PFN_MAX ∧
    0 ≤ x64_cr3_pfn cr3 ∧ x64_cr3_pfn cr3 ≤ X64_PFN_MAX := by
  refine ⟨rfl, ?_⟩
  dsimp only [x64_cr3_pfn, X64_PFN_MAX]
  exact x64p_band_nonneg_le _ 1099511627775 (by omega)

-- Pinned to `arch/x86_64.taut::x64_gdt_make_tss64_hi`
theorem keel_x64_gdt_tss64_hi_sound (base : Int) (h_can : x64_va_is_canonical base = true) :
    x64_gdt_make_tss64_hi base = tautBand (tautUshr base 32) 4294967295 ∧
    tautUshr (x64_gdt_make_tss64_hi base) 32 = 0 :=
  ⟨rfl, keel_discharge_x64_gdt_make_tss64_hi_ensures_0 base h_can⟩

-- Pinned to `arch/x86_64.taut::x64_idt_make_gate_hi`
theorem keel_x64_idt_gate_hi_sound (handler : Int) (h_can : x64_va_is_canonical handler = true) :
    x64_idt_make_gate_hi handler = tautBand (tautUshr handler 32) 4294967295 ∧
    tautUshr (x64_idt_make_gate_hi handler) 32 = 0 :=
  ⟨rfl, keel_discharge_x64_idt_make_gate_hi_ensures_0 handler h_can⟩

-- Pinned to `arch/x86_64.taut::x64_rflags_is_user_safe`
theorem keel_x64_rflags_is_user_safe_sound (rflags : Int) :
    x64_rflags_is_user_safe rflags =
      (((tautBand rflags X64_RFLAGS_MB1) == X64_RFLAGS_MB1) &&
        ((tautBand rflags X64_RFLAGS_PRIV_CLEAR_MASK) == 0)) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_seg_selector_is_ring3`
theorem keel_x64_seg_selector_is_ring3_sound (sel : Int) :
    x64_seg_selector_is_ring3 sel = (decide (sel ≥ 8) && ((tautBand sel 3) == 3)) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_seg_selector_is_ring0`
theorem keel_x64_seg_selector_is_ring0_sound (sel : Int) :
    x64_seg_selector_is_ring0 sel = (decide (sel ≥ 8) && ((tautBand sel 3) == 0)) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_vector_is_syscall`
theorem keel_x64_vector_is_syscall_sound (vec : Int) :
    x64_vector_is_syscall vec = (vec == X64_VEC_SYSCALL_INT80) :=
  keel_discharge_x64_vector_is_syscall_ensures_0 vec

-- Pinned to `arch/x86_64.taut::x64_cr0_has_pg_and_wp`
theorem keel_x64_cr0_has_pg_and_wp_sound (cr0 : Int) :
    x64_cr0_has_pg_and_wp cr0 =
      (((tautBand cr0 X64_CR0_PG) != 0) && ((tautBand cr0 X64_CR0_WP) != 0)) :=
  rfl

-- ============================================================================
-- 6. 4-Level PML4/PDPT/PD/PT Canonical VA & Index-Extraction Bijections
-- ============================================================================

theorem keel_discharge_x64_page_offset_ensures_0 :
    boot.taut_obl_prop_x64_page_offset_ensures_0 :=
  fun va => (x64p_band_nonneg_le va 4095 (by omega)).2

-- Pinned to `arch/x86_64_paging.taut::x64_page_offset`
theorem keel_x64_page_offset_sound (va : Int) :
    x64_page_offset va = tautBand va 4095 ∧
    0 ≤ x64_page_offset va ∧ x64_page_offset va ≤ 4095 :=
  ⟨rfl, x64p_band_nonneg_le va 4095 (by omega)⟩

-- Forward projection 1: `x64_pml4_idx (compose p4 p3 p2 p1 off) = p4`
theorem keel_x64_compose_pml4_idx (p4 p3 p2 p1 off : Int) (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) :
    x64_pml4_idx (x64_compose_canonical_va p4 p3 p2 p1 off) = p4 := by
  dsimp only [x64_pml4_idx]
  apply taut_bv_band_eq_int _ 511 p4 (by omega)
  rw [taut_bv_ofInt_ushr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             show (39 : Int).toNat = 39 from rfl, x64p_mask9]
  by_cases hi9 : i < 9
  · rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off (39 + i) (by omega)]
    simp only [hi9, decide_true, Bool.and_true,
               show ¬ (39 + i < 12) by omega, show ¬ (39 + i < 21) by omega,
               show ¬ (39 + i < 30) by omega, show ¬ (39 + i < 39) by omega,
               show 39 + i < 48 by omega, show 39 + i - 39 = i by omega,
               ite_false, ite_true]
  · simp only [hi9, decide_false, Bool.and_false]
    exact (taut_bv_getLsbD_ofInt_zero p4 9 i (by omega) (by omega) (by omega)).symm

-- Forward projection 2: `x64_pdpt_idx (compose p4 p3 p2 p1 off) = p3`
theorem keel_x64_compose_pdpt_idx (p4 p3 p2 p1 off : Int) (hp3 : 0 ≤ p3 ∧ p3 ≤ 511) :
    x64_pdpt_idx (x64_compose_canonical_va p4 p3 p2 p1 off) = p3 := by
  dsimp only [x64_pdpt_idx]
  apply taut_bv_band_eq_int _ 511 p3 (by omega)
  rw [taut_bv_ofInt_ushr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             show (30 : Int).toNat = 30 from rfl, x64p_mask9]
  by_cases hi9 : i < 9
  · rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off (30 + i) (by omega)]
    simp only [hi9, decide_true, Bool.and_true,
               show ¬ (30 + i < 12) by omega, show ¬ (30 + i < 21) by omega,
               show ¬ (30 + i < 30) by omega, show 30 + i < 39 by omega,
               show 30 + i - 30 = i by omega, ite_false, ite_true]
  · simp only [hi9, decide_false, Bool.and_false]
    exact (taut_bv_getLsbD_ofInt_zero p3 9 i (by omega) (by omega) (by omega)).symm

-- Forward projection 3: `x64_pd_idx (compose p4 p3 p2 p1 off) = p2`
theorem keel_x64_compose_pd_idx (p4 p3 p2 p1 off : Int) (hp2 : 0 ≤ p2 ∧ p2 ≤ 511) :
    x64_pd_idx (x64_compose_canonical_va p4 p3 p2 p1 off) = p2 := by
  dsimp only [x64_pd_idx]
  apply taut_bv_band_eq_int _ 511 p2 (by omega)
  rw [taut_bv_ofInt_ushr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             show (21 : Int).toNat = 21 from rfl, x64p_mask9]
  by_cases hi9 : i < 9
  · rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off (21 + i) (by omega)]
    simp only [hi9, decide_true, Bool.and_true,
               show ¬ (21 + i < 12) by omega, show ¬ (21 + i < 21) by omega,
               show 21 + i < 30 by omega, show 21 + i - 21 = i by omega,
               ite_false, ite_true]
  · simp only [hi9, decide_false, Bool.and_false]
    exact (taut_bv_getLsbD_ofInt_zero p2 9 i (by omega) (by omega) (by omega)).symm

-- Forward projection 4: `x64_pt_idx (compose p4 p3 p2 p1 off) = p1`
theorem keel_x64_compose_pt_idx (p4 p3 p2 p1 off : Int) (hp1 : 0 ≤ p1 ∧ p1 ≤ 511) :
    x64_pt_idx (x64_compose_canonical_va p4 p3 p2 p1 off) = p1 := by
  dsimp only [x64_pt_idx]
  apply taut_bv_band_eq_int _ 511 p1 (by omega)
  rw [taut_bv_ofInt_ushr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             show (12 : Int).toNat = 12 from rfl, x64p_mask9]
  by_cases hi9 : i < 9
  · rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off (12 + i) (by omega)]
    simp only [hi9, decide_true, Bool.and_true,
               show ¬ (12 + i < 12) by omega, show 12 + i < 21 by omega,
               show 12 + i - 12 = i by omega, ite_false, ite_true]
  · simp only [hi9, decide_false, Bool.and_false]
    exact (taut_bv_getLsbD_ofInt_zero p1 9 i (by omega) (by omega) (by omega)).symm

-- Forward projection 5: `x64_page_offset (compose p4 p3 p2 p1 off) = off`
theorem keel_x64_compose_page_offset (p4 p3 p2 p1 off : Int) (hoff : 0 ≤ off ∧ off ≤ 4095) :
    x64_page_offset (x64_compose_canonical_va p4 p3 p2 p1 off) = off := by
  dsimp only [x64_page_offset]
  apply taut_bv_band_eq_int _ 4095 off (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, x64p_mask12]
  by_cases hi12 : i < 12
  · rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off i hi]
    simp [hi12]
  · simp only [hi12, decide_false, Bool.and_false]
    exact (taut_bv_getLsbD_ofInt_zero off 12 i (by omega) (by omega) (by omega)).symm

-- Composed VA is ALWAYS 48-bit canonical (user-half iff `p4 < 256`, kernel-half iff `p4 ≥ 256`)!
theorem keel_x64_compose_user_iff (p4 p3 p2 p1 off : Int) (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) :
    x64_va_is_user_canonical (x64_compose_canonical_va p4 p3 p2 p1 off) = decide (p4 < 256) := by
  dsimp only [x64_va_is_user_canonical]
  by_cases h : p4 < 256
  · simp only [h, decide_true, beq_iff_eq]
    refine (x64p_ushr47_eq_iff_bits _).1.mpr ?_
    intro i hi47 hi64
    rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off i hi64]
    by_cases h48 : i < 48
    · have hi_eq : i = 47 := by omega
      subst hi_eq
      simp only [show ¬ (47 < 12) by omega, show ¬ (47 < 21) by omega,
                 show ¬ (47 < 30) by omega, show ¬ (47 < 39) by omega,
                 show 47 < 48 by omega, show 47 - 39 = 8 from rfl, ite_false, ite_true]
      rw [x64p_bit8_of_ge256 p4 hp4]; exact decide_eq_false (by omega)
    · simp only [show ¬ (i < 12) by omega, show ¬ (i < 21) by omega,
                 show ¬ (i < 30) by omega, show ¬ (i < 39) by omega,
                 h48, ite_false]
      exact decide_eq_false (by omega)
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro hz
    have h47 := (x64p_ushr47_eq_iff_bits _).1.mp hz 47 (by omega) (by omega)
    rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off 47 (by omega)] at h47
    simp only [show ¬ (47 < 12) by omega, show ¬ (47 < 21) by omega,
               show ¬ (47 < 30) by omega, show ¬ (47 < 39) by omega,
               show 47 < 48 by omega, show 47 - 39 = 8 from rfl, ite_false, ite_true] at h47
    rw [x64p_bit8_of_ge256 p4 hp4, decide_eq_true (by omega)] at h47
    cases h47

theorem keel_x64_compose_kernel_iff (p4 p3 p2 p1 off : Int) (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) :
    x64_va_is_kernel_canonical (x64_compose_canonical_va p4 p3 p2 p1 off) = decide (p4 ≥ 256) := by
  dsimp only [x64_va_is_kernel_canonical]
  by_cases h : p4 ≥ 256
  · simp only [h, decide_true, beq_iff_eq]
    refine (x64p_ushr47_eq_iff_bits _).2.mpr ?_
    intro i hi47 hi64
    rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off i hi64]
    by_cases h48 : i < 48
    · have hi_eq : i = 47 := by omega
      subst hi_eq
      simp only [show ¬ (47 < 12) by omega, show ¬ (47 < 21) by omega,
                 show ¬ (47 < 30) by omega, show ¬ (47 < 39) by omega,
                 show 47 < 48 by omega, show 47 - 39 = 8 from rfl, ite_false, ite_true]
      rw [x64p_bit8_of_ge256 p4 hp4]; exact decide_eq_true h
    · simp only [show ¬ (i < 12) by omega, show ¬ (i < 21) by omega,
                 show ¬ (i < 30) by omega, show ¬ (i < 39) by omega,
                 h48, ite_false]
      exact decide_eq_true h
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro hhi
    have h47 := (x64p_ushr47_eq_iff_bits _).2.mp hhi 47 (by omega) (by omega)
    rw [x64p_bv_compose_getLsbD p4 p3 p2 p1 off 47 (by omega)] at h47
    simp only [show ¬ (47 < 12) by omega, show ¬ (47 < 21) by omega,
               show ¬ (47 < 30) by omega, show ¬ (47 < 39) by omega,
               show 47 < 48 by omega, show 47 - 39 = 8 from rfl, ite_false, ite_true] at h47
    rw [x64p_bit8_of_ge256 p4 hp4, decide_eq_false h] at h47
    cases h47

theorem keel_x64_compose_is_canonical (p4 p3 p2 p1 off : Int) (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) :
    x64_va_is_canonical (x64_compose_canonical_va p4 p3 p2 p1 off) = true := by
  dsimp only [x64_va_is_canonical]
  by_cases h : p4 < 256
  · have hu := keel_x64_compose_user_iff p4 p3 p2 p1 off hp4
    dsimp only [x64_va_is_user_canonical] at hu
    rw [decide_eq_true h] at hu
    simp [hu]
  · have hk := keel_x64_compose_kernel_iff p4 p3 p2 p1 off hp4
    dsimp only [x64_va_is_kernel_canonical] at hk
    rw [decide_eq_true (by omega)] at hk
    simp [hk]

-- Pinned to `arch/x86_64_paging.taut::x64_compose_canonical_va`
theorem keel_x64_compose_canonical_va_sound (p4 p3 p2 p1 off : Int)
    (hp4 : 0 ≤ p4 ∧ p4 ≤ 511) (hp3 : 0 ≤ p3 ∧ p3 ≤ 511)
    (hp2 : 0 ≤ p2 ∧ p2 ≤ 511) (hp1 : 0 ≤ p1 ∧ p1 ≤ 511)
    (hoff : 0 ≤ off ∧ off ≤ 4095) :
    let va := x64_compose_canonical_va p4 p3 p2 p1 off
    x64_va_is_canonical va = true ∧
    x64_pml4_idx va = p4 ∧
    x64_pdpt_idx va = p3 ∧
    x64_pd_idx va = p2 ∧
    x64_pt_idx va = p1 ∧
    x64_page_offset va = off :=
  ⟨keel_x64_compose_is_canonical p4 p3 p2 p1 off hp4,
   keel_x64_compose_pml4_idx p4 p3 p2 p1 off hp4,
   keel_x64_compose_pdpt_idx p4 p3 p2 p1 off hp3,
   keel_x64_compose_pd_idx p4 p3 p2 p1 off hp2,
   keel_x64_compose_pt_idx p4 p3 p2 p1 off hp1,
   keel_x64_compose_page_offset p4 p3 p2 p1 off hoff⟩

-- Canonical partition: canonical iff user-canonical OR kernel-canonical.
theorem keel_x64_canonical_partition (va : Int) :
    x64_va_is_canonical va = true ↔
      (x64_va_is_user_canonical va = true ∨ x64_va_is_kernel_canonical va = true) := by
  dsimp only [x64_va_is_canonical, x64_va_is_user_canonical, x64_va_is_kernel_canonical]
  simp [Bool.or_eq_true]

-- User-canonical VAs occupy strictly PML4 entries `[0..255]`.
theorem keel_x64_user_canonical_pml4_lt_256 (va : Int) (hu : x64_va_is_user_canonical va = true) :
    0 ≤ x64_pml4_idx va ∧ x64_pml4_idx va < 256 := by
  dsimp only [x64_va_is_user_canonical] at hu
  have h0 : tautUshr va 47 = 0 := beq_iff_eq.mp hu
  have h47 := (x64p_ushr47_eq_iff_bits va).1.mp h0 47 (by omega) (by omega)
  have hb := x64p_band_nonneg_le (tautUshr va 39) 511 (by omega)
  have hp4_b : 0 ≤ x64_pml4_idx va ∧ x64_pml4_idx va ≤ 511 := hb
  have hbit8 : (BitVec.ofInt 64 (x64_pml4_idx va)).getLsbD 8 = false := by
    dsimp only [x64_pml4_idx]
    rw [taut_bv_ofInt_band, taut_bv_ofInt_ushr, BitVec.getLsbD_and, BitVec.ushiftRight_eq,
        BitVec.getLsbD_ushiftRight, show (39 : Int).toNat + 8 = 47 from rfl, h47, Bool.false_and]
  rw [x64p_bit8_of_ge256 (x64_pml4_idx va) hp4_b] at hbit8
  have hlt : ¬ (x64_pml4_idx va ≥ 256) := by
    intro hge; rw [decide_eq_true hge] at hbit8; cases hbit8
  omega

-- Kernel-canonical VAs occupy strictly PML4 entries `[256..511]`.
theorem keel_x64_kernel_canonical_pml4_ge_256 (va : Int) (hk : x64_va_is_kernel_canonical va = true) :
    256 ≤ x64_pml4_idx va ∧ x64_pml4_idx va ≤ 511 := by
  dsimp only [x64_va_is_kernel_canonical] at hk
  have hhi : tautUshr va 47 = X64_CANONICAL_HIGH_TOP17 := beq_iff_eq.mp hk
  have h47 := (x64p_ushr47_eq_iff_bits va).2.mp hhi 47 (by omega) (by omega)
  have hp4_b : 0 ≤ x64_pml4_idx va ∧ x64_pml4_idx va ≤ 511 :=
    x64p_band_nonneg_le (tautUshr va 39) 511 (by omega)
  have hbit8 : (BitVec.ofInt 64 (x64_pml4_idx va)).getLsbD 8 = true := by
    dsimp only [x64_pml4_idx]
    rw [taut_bv_ofInt_band, taut_bv_ofInt_ushr, BitVec.getLsbD_and, BitVec.ushiftRight_eq,
        BitVec.getLsbD_ushiftRight, show (39 : Int).toNat + 8 = 47 from rfl, h47]
    have hm9 : (BitVec.ofInt 64 511).getLsbD 8 = true := by decide
    simp only [hm9, Bool.true_and]
  rw [x64p_bit8_of_ge256 (x64_pml4_idx va) hp4_b] at hbit8
  have hge : x64_pml4_idx va ≥ 256 := of_decide_eq_true hbit8
  omega

-- Inverse bijection: decomposing ANY 48-bit canonical VA into `(pml4, pdpt, pd, pt, offset)`
-- and recomposing reproduces the EXACT 64-bit canonical bit pattern!
theorem keel_x64_canonical_va_decompose_compose (va : Int) (hcan : x64_va_is_canonical va = true) :
    BitVec.ofInt 64
      (x64_compose_canonical_va (x64_pml4_idx va) (x64_pdpt_idx va) (x64_pd_idx va)
        (x64_pt_idx va) (x64_page_offset va)) =
    BitVec.ofInt 64 va := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [x64p_bv_compose_getLsbD _ _ _ _ _ i hi]
  by_cases h12 : i < 12
  · simp only [h12, ite_true, x64_page_offset, taut_bv_ofInt_band, BitVec.getLsbD_and, x64p_mask12,
               decide_true, Bool.and_true]
  · by_cases h21 : i < 21
    · simp only [h12, h21, ite_false, ite_true, x64_pt_idx, taut_bv_ofInt_band, taut_bv_ofInt_ushr,
                 BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                 show (12 : Int).toNat + (i - 12) = i by omega, x64p_mask9,
                 show i - 12 < 9 by omega, decide_true, Bool.and_true]
    · by_cases h30 : i < 30
      · simp only [h12, h21, h30, ite_false, ite_true, x64_pd_idx, taut_bv_ofInt_band, taut_bv_ofInt_ushr,
                   BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                   show (21 : Int).toNat + (i - 21) = i by omega, x64p_mask9,
                   show i - 21 < 9 by omega, decide_true, Bool.and_true]
      · by_cases h39 : i < 39
        · simp only [h12, h21, h30, h39, ite_false, ite_true, x64_pdpt_idx, taut_bv_ofInt_band, taut_bv_ofInt_ushr,
                     BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                     show (30 : Int).toNat + (i - 30) = i by omega, x64p_mask9,
                     show i - 30 < 9 by omega, decide_true, Bool.and_true]
        · by_cases h48 : i < 48
          · simp only [h12, h21, h30, h39, h48, ite_false, ite_true, x64_pml4_idx, taut_bv_ofInt_band, taut_bv_ofInt_ushr,
                       BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
                       show (39 : Int).toNat + (i - 39) = i by omega, x64p_mask9,
                       show i - 39 < 9 by omega, decide_true, Bool.and_true]
          · simp only [h12, h21, h30, h39, h48, ite_false]
            rcases (keel_x64_canonical_partition va).mp hcan with hu | hk
            · have hp4 := keel_x64_user_canonical_pml4_lt_256 va hu
              dsimp only [x64_va_is_user_canonical] at hu
              have hbi := (x64p_ushr47_eq_iff_bits va).1.mp (beq_iff_eq.mp hu) i (by omega) hi
              rw [hbi, decide_eq_false (by omega)]
            · have hp4 := keel_x64_kernel_canonical_pml4_ge_256 va hk
              dsimp only [x64_va_is_kernel_canonical] at hk
              have hbi := (x64p_ushr47_eq_iff_bits va).2.mp (beq_iff_eq.mp hk) i (by omega) hi
              rw [hbi, decide_eq_true hp4.1]

-- Exact signed-Int inverse bijection for canonical 64-bit signed values `[-2^63, 2^63)`.
theorem keel_x64_canonical_va_roundtrip_int (va : Int)
    (h64 : -((2^63 : Nat) : Int) ≤ va ∧ va < ((2^63 : Nat) : Int))
    (hcan : x64_va_is_canonical va = true) :
    x64_compose_canonical_va (x64_pml4_idx va) (x64_pdpt_idx va) (x64_pd_idx va)
      (x64_pt_idx va) (x64_page_offset va) = va := by
  have hbv := keel_x64_canonical_va_decompose_compose va hcan
  have hto : (BitVec.ofInt 64 (x64_compose_canonical_va (x64_pml4_idx va) (x64_pdpt_idx va)
      (x64_pd_idx va) (x64_pt_idx va) (x64_page_offset va))).toInt = (BitVec.ofInt 64 va).toInt :=
    congrArg BitVec.toInt hbv
  rw [taut_ofInt_toInt_signed va h64] at hto
  have hcomp_range : (BitVec.ofInt 64 (x64_compose_canonical_va (x64_pml4_idx va) (x64_pdpt_idx va)
      (x64_pd_idx va) (x64_pt_idx va) (x64_page_offset va))).toInt =
      x64_compose_canonical_va (x64_pml4_idx va) (x64_pdpt_idx va) (x64_pd_idx va)
        (x64_pt_idx va) (x64_page_offset va) := by
    dsimp only [x64_compose_canonical_va, tautBor]
    rw [BitVec.ofInt_toInt]
  rw [hcomp_range] at hto
  exact hto

-- Injectivity of 4-level canonical VA composition: equal VAs imply identical 5-tuples!
theorem keel_x64_compose_injective
    (a4 a3 a2 a1 a0 b4 b3 b2 b1 b0 : Int)
    (ha4 : 0 ≤ a4 ∧ a4 ≤ 511) (ha3 : 0 ≤ a3 ∧ a3 ≤ 511) (ha2 : 0 ≤ a2 ∧ a2 ≤ 511)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ 511) (ha0 : 0 ≤ a0 ∧ a0 ≤ 4095)
    (hb4 : 0 ≤ b4 ∧ b4 ≤ 511) (hb3 : 0 ≤ b3 ∧ b3 ≤ 511) (hb2 : 0 ≤ b2 ∧ b2 ≤ 511)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 511) (hb0 : 0 ≤ b0 ∧ b0 ≤ 4095)
    (heq : x64_compose_canonical_va a4 a3 a2 a1 a0 = x64_compose_canonical_va b4 b3 b2 b1 b0) :
    a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← keel_x64_compose_pml4_idx a4 a3 a2 a1 a0 ha4, heq, keel_x64_compose_pml4_idx b4 b3 b2 b1 b0 hb4]
  · rw [← keel_x64_compose_pdpt_idx a4 a3 a2 a1 a0 ha3, heq, keel_x64_compose_pdpt_idx b4 b3 b2 b1 b0 hb3]
  · rw [← keel_x64_compose_pd_idx a4 a3 a2 a1 a0 ha2, heq, keel_x64_compose_pd_idx b4 b3 b2 b1 b0 hb2]
  · rw [← keel_x64_compose_pt_idx a4 a3 a2 a1 a0 ha1, heq, keel_x64_compose_pt_idx b4 b3 b2 b1 b0 hb1]
  · rw [← keel_x64_compose_page_offset a4 a3 a2 a1 a0 ha0, heq, keel_x64_compose_page_offset b4 b3 b2 b1 b0 hb0]

-- Page alignment equals `x64_page_offset va == 0`.
theorem keel_x64_page_aligned_iff_offset_zero (va : Int) :
    is_page_aligned va = (x64_page_offset va == 0) :=
  rfl

theorem keel_x64_compose_page_aligned_iff (p4 p3 p2 p1 off : Int) (hoff : 0 ≤ off ∧ off ≤ 4095) :
    is_page_aligned (x64_compose_canonical_va p4 p3 p2 p1 off) = (off == 0) := by
  rw [keel_x64_page_aligned_iff_offset_zero, keel_x64_compose_page_offset p4 p3 p2 p1 off hoff]

-- Negative controls: non-canonical virtual addresses strictly fail all canonical & `iretq` checks!
theorem keel_x64_neg_noncanonical_any_top17 (va : Int)
    (h0 : tautUshr va 47 ≠ 0) (hhi : tautUshr va 47 ≠ X64_CANONICAL_HIGH_TOP17) :
    x64_va_is_canonical va = false := by
  dsimp only [x64_va_is_canonical]
  have hb0 : (tautUshr va 47 == 0) = false := beq_eq_false_iff_ne.mpr h0
  have hb1 : (tautUshr va 47 == X64_CANONICAL_HIGH_TOP17) = false := beq_eq_false_iff_ne.mpr hhi
  simp [hb0, hb1]

theorem keel_x64_neg_noncanonical_low_hole :
    x64_va_is_canonical 140737488355328 = false ∧
    x64_va_is_user_canonical 140737488355328 = false ∧
    x64_va_is_kernel_canonical 140737488355328 = false ∧
    x64_trapframe_iret_safe 140737488355328 X64_SEL_USER_CODE X64_RFLAGS_MB1 537452528 X64_SEL_USER_DATA = false := by
  decide

theorem keel_x64_neg_noncanonical_mid_hole :
    x64_va_is_canonical 4611686018427387904 = false ∧
    x64_va_is_canonical (-4611686018427387904) = false ∧
    x64_va_is_canonical (-9223372036854775808) = false := by
  decide

theorem keel_x64_neg_noncanonical_high_hole :
    x64_va_is_canonical (-140737488359424) = false ∧
    x64_va_is_user_canonical (-140737488359424) = false ∧
    x64_va_is_kernel_canonical (-140737488359424) = false := by
  decide

-- ============================================================================
-- 7. Hierarchical 4-Level Page-Table W^X Non-Interference & Ring-3 Boundary
-- ============================================================================

-- Pinned to `arch/x86_64_paging.taut::x64_walk_effective_user`
theorem keel_x64_walk_effective_user_sound (p4 p3 p2 p1 : Int) :
    x64_walk_effective_user p4 p3 p2 p1 = true ↔
      (tautBand p4 X64_PTE_PRESENT ≠ 0 ∧ tautBand p3 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p2 X64_PTE_PRESENT ≠ 0 ∧ tautBand p1 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p4 X64_PTE_USER ≠ 0 ∧ tautBand p3 X64_PTE_USER ≠ 0 ∧
       tautBand p2 X64_PTE_USER ≠ 0 ∧ tautBand p1 X64_PTE_USER ≠ 0) := by
  dsimp only [x64_walk_effective_user]
  simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]

-- Pinned to `arch/x86_64_paging.taut::x64_walk_effective_writable`
theorem keel_x64_walk_effective_writable_sound (p4 p3 p2 p1 : Int) :
    x64_walk_effective_writable p4 p3 p2 p1 = true ↔
      (tautBand p4 X64_PTE_PRESENT ≠ 0 ∧ tautBand p3 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p2 X64_PTE_PRESENT ≠ 0 ∧ tautBand p1 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p4 X64_PTE_WRITABLE ≠ 0 ∧ tautBand p3 X64_PTE_WRITABLE ≠ 0 ∧
       tautBand p2 X64_PTE_WRITABLE ≠ 0 ∧ tautBand p1 X64_PTE_WRITABLE ≠ 0) := by
  dsimp only [x64_walk_effective_writable]
  simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]

-- Pinned to `arch/x86_64_paging.taut::x64_walk_effective_exec`
theorem keel_x64_walk_effective_exec_sound (p4 p3 p2 p1 : Int) :
    x64_walk_effective_exec p4 p3 p2 p1 = true ↔
      (tautBand p4 X64_PTE_PRESENT ≠ 0 ∧ tautBand p3 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p2 X64_PTE_PRESENT ≠ 0 ∧ tautBand p1 X64_PTE_PRESENT ≠ 0 ∧
       tautBand (tautUshr p4 63) 1 = 0 ∧ tautBand (tautUshr p3 63) 1 = 0 ∧
       tautBand (tautUshr p2 63) 1 = 0 ∧ tautBand (tautUshr p1 63) 1 = 0) := by
  dsimp only [x64_walk_effective_exec]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

-- Pinned to `arch/x86_64_paging.taut::x64_walk_is_wx_safe`
theorem keel_x64_walk_wx_safe_sound (p4 p3 p2 p1 : Int) :
    x64_walk_is_wx_safe p4 p3 p2 p1 =
      !(x64_walk_effective_writable p4 p3 p2 p1 && x64_walk_effective_exec p4 p3 p2 p1) :=
  rfl

-- Pinned to `arch/x86_64_paging.taut::x64_ring3_access_allowed`
theorem keel_x64_ring3_access_allowed_sound
    (cpl : X64Cpl) (p4 p3 p2 p1 : Int) (is_w is_x : Bool) :
    x64_ring3_access_allowed cpl p4 p3 p2 p1 is_w is_x = true →
      (tautBand p4 X64_PTE_PRESENT ≠ 0 ∧ tautBand p3 X64_PTE_PRESENT ≠ 0 ∧
       tautBand p2 X64_PTE_PRESENT ≠ 0 ∧ tautBand p1 X64_PTE_PRESENT ≠ 0) ∧
      (cpl = X64Cpl.Ring3 → x64_walk_effective_user p4 p3 p2 p1 = true) ∧
      (is_w = true → x64_walk_effective_writable p4 p3 p2 p1 = true) ∧
      (is_x = true → x64_walk_effective_exec p4 p3 p2 p1 = true) := by
  intro h
  dsimp only [x64_ring3_access_allowed] at h
  split at h
  · cases h
  · next hall =>
    have hp : ((((tautBand p4 X64_PTE_PRESENT != 0) && (tautBand p3 X64_PTE_PRESENT != 0)) &&
        (tautBand p2 X64_PTE_PRESENT != 0)) && (tautBand p1 X64_PTE_PRESENT != 0)) = true := by
      cases hb : ((((tautBand p4 X64_PTE_PRESENT != 0) && (tautBand p3 X64_PTE_PRESENT != 0)) &&
          (tautBand p2 X64_PTE_PRESENT != 0)) && (tautBand p1 X64_PTE_PRESENT != 0))
      · exfalso; exact hall (by simp [hb])
      · rfl
    simp only [Bool.and_eq_true, bne_iff_ne] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩, ?_, ?_, ?_⟩
    · intro hcpl; subst hcpl; exact h.1.1
    · intro hw; subst hw; simpa using h.1.2
    · intro hx; subst hx; simpa using h.2

-- Pinned to `arch/x86_64_paging.taut::x64_kernel_mapping_isolated`
theorem keel_x64_kernel_mapping_isolated_sound (va p4 p3 p2 p1 : Int) :
    x64_kernel_mapping_isolated va p4 p3 p2 p1 =
      ((x64_va_is_canonical va && !x64_walk_effective_user p4 p3 p2 p1) &&
        x64_walk_is_wx_safe p4 p3 p2 p1) :=
  rfl

-- Hierarchical W^X Non-Interference: ANY W^X-safe leaf guarantees the entire 4-level walk is W^X-safe!
theorem keel_x64_walk_wx_from_leaf (p4 p3 p2 p1 : Int)
    (hleaf : x64_raw_is_wx_safe p1 = true) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_raw_is_wx_safe] at hleaf
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_writable, x64_walk_effective_exec, X64_PTE_WRITABLE]
  rw [show tautShl 1 1 = 2 from rfl]
  simp only [Bool.or_eq_true, beq_iff_eq] at hleaf
  rcases hleaf with hro | hnx
  · simp [hro]
  · have hne : (tautBand (tautUshr p1 63) 1 == 0) = false := by rw [hnx]; decide
    simp [hne]

-- Upper-level NX=1 enforces W^X across the entire 512 GiB / 1 GiB / 2 MiB subtree!
theorem keel_x64_walk_wx_from_pml4_nx (p4 p3 p2 p1 : Int)
    (hnx : tautBand (tautUshr p4 63) 1 = 1) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_exec]
  have hne : (tautBand (tautUshr p4 63) 1 == 0) = false := by rw [hnx]; decide
  simp [hne]

theorem keel_x64_walk_wx_from_pdpt_nx (p4 p3 p2 p1 : Int)
    (hnx : tautBand (tautUshr p3 63) 1 = 1) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_exec]
  have hne : (tautBand (tautUshr p3 63) 1 == 0) = false := by rw [hnx]; decide
  simp [hne]

theorem keel_x64_walk_wx_from_pd_nx (p4 p3 p2 p1 : Int)
    (hnx : tautBand (tautUshr p2 63) 1 = 1) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_exec]
  have hne : (tautBand (tautUshr p2 63) 1 == 0) = false := by rw [hnx]; decide
  simp [hne]

-- Upper-level RW=0 enforces W^X across the entire subtree!
theorem keel_x64_walk_wx_from_pml4_ro (p4 p3 p2 p1 : Int)
    (hro : tautBand p4 X64_PTE_WRITABLE = 0) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_writable]
  simp [hro]

theorem keel_x64_walk_wx_from_pdpt_ro (p4 p3 p2 p1 : Int)
    (hro : tautBand p3 X64_PTE_WRITABLE = 0) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_writable]
  simp [hro]

theorem keel_x64_walk_wx_from_pd_ro (p4 p3 p2 p1 : Int)
    (hro : tautBand p2 X64_PTE_WRITABLE = 0) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = true := by
  dsimp only [x64_walk_is_wx_safe, x64_walk_effective_writable]
  simp [hro]

-- Absent (`P=0`) entry at ANY level completely denies user, writable, exec, and all Ring access!
theorem keel_x64_walk_absent_pml4_denies_all (cpl : X64Cpl) (p4 p3 p2 p1 : Int) (w x : Bool)
    (hnp : tautBand p4 X64_PTE_PRESENT = 0) :
    x64_walk_effective_user p4 p3 p2 p1 = false ∧
    x64_walk_effective_writable p4 p3 p2 p1 = false ∧
    x64_walk_effective_exec p4 p3 p2 p1 = false ∧
    x64_ring3_access_allowed cpl p4 p3 p2 p1 w x = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [x64_walk_effective_user]; simp [hnp]
  · dsimp only [x64_walk_effective_writable]; simp [hnp]
  · dsimp only [x64_walk_effective_exec]; simp [hnp]
  · dsimp only [x64_ring3_access_allowed]; simp [hnp]

theorem keel_x64_walk_absent_pdpt_denies_all (cpl : X64Cpl) (p4 p3 p2 p1 : Int) (w x : Bool)
    (hnp : tautBand p3 X64_PTE_PRESENT = 0) :
    x64_walk_effective_user p4 p3 p2 p1 = false ∧
    x64_ring3_access_allowed cpl p4 p3 p2 p1 w x = false := by
  constructor
  · dsimp only [x64_walk_effective_user]; simp [hnp]
  · dsimp only [x64_ring3_access_allowed]; simp [hnp]

theorem keel_x64_walk_absent_pd_denies_all (cpl : X64Cpl) (p4 p3 p2 p1 : Int) (w x : Bool)
    (hnp : tautBand p2 X64_PTE_PRESENT = 0) :
    x64_walk_effective_user p4 p3 p2 p1 = false ∧
    x64_ring3_access_allowed cpl p4 p3 p2 p1 w x = false := by
  constructor
  · dsimp only [x64_walk_effective_user]; simp [hnp]
  · dsimp only [x64_ring3_access_allowed]; simp [hnp]

theorem keel_x64_walk_absent_leaf_denies_all (cpl : X64Cpl) (p4 p3 p2 p1 : Int) (w x : Bool)
    (hnp : tautBand p1 X64_PTE_PRESENT = 0) :
    x64_walk_effective_user p4 p3 p2 p1 = false ∧
    x64_walk_effective_writable p4 p3 p2 p1 = false ∧
    x64_walk_effective_exec p4 p3 p2 p1 = false ∧
    x64_ring3_access_allowed cpl p4 p3 p2 p1 w x = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [x64_walk_effective_user]; simp [hnp]
  · dsimp only [x64_walk_effective_writable]; simp [hnp]
  · dsimp only [x64_walk_effective_exec]; simp [hnp]
  · dsimp only [x64_ring3_access_allowed]; simp [hnp]

-- W^X Non-Interference: Under a W^X-safe 4-level walk, NO privilege level can both write and execute!
theorem keel_x64_walk_wx_no_write_and_exec (cpl : X64Cpl) (p4 p3 p2 p1 : Int)
    (hwx : x64_walk_is_wx_safe p4 p3 p2 p1 = true) :
    ¬ (x64_ring3_access_allowed cpl p4 p3 p2 p1 true false = true ∧
       x64_ring3_access_allowed cpl p4 p3 p2 p1 false true = true) := by
  rintro ⟨hw, hx⟩
  have h1 := (keel_x64_ring3_access_allowed_sound cpl p4 p3 p2 p1 true false hw).2.2.1 rfl
  have h2 := (keel_x64_ring3_access_allowed_sound cpl p4 p3 p2 p1 false true hx).2.2.2 rfl
  dsimp only [x64_walk_is_wx_safe] at hwx
  rw [h1, h2] at hwx
  cases hwx

-- Boot 4-level page-table composition theorem: `x64_make_table_raw` + `x64_make_leaf_raw` is ALWAYS W^X-safe!
theorem keel_x64_walk_boot_table_wx_safe
    (pa_pdpt pa_pd pa_pt pfn : Int) (w x u : Bool)
    (hpfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (w ∧ x)) :
    x64_walk_is_wx_safe
      (x64_make_table_raw pa_pdpt true)
      (x64_make_table_raw pa_pd true)
      (x64_make_table_raw pa_pt true)
      (x64_make_leaf_raw pfn w x u) = true :=
  keel_x64_walk_wx_from_leaf _ _ _ _ (keel_x64_make_leaf_passes_wx_check pfn w x u hpfn hwx).1

-- Ring-3 Privilege Boundary: CPL=3 NEVER accesses ANY page whose leaf or intermediate entry has US=0!
theorem keel_x64_cpl3_denies_supervisor_leaf (p4 p3 p2 p1 : Int) (is_w is_x : Bool)
    (hsup : tautBand p1 X64_PTE_USER = 0) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x = false := by
  cases h : x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x
  · rfl
  · exfalso
    have hu := (keel_x64_ring3_access_allowed_sound X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x h).2.1 rfl
    exact ((keel_x64_walk_effective_user_sound p4 p3 p2 p1).mp hu).2.2.2.2.2.2.2 hsup

theorem keel_x64_cpl3_denies_supervisor_pml4 (p4 p3 p2 p1 : Int) (is_w is_x : Bool)
    (hsup : tautBand p4 X64_PTE_USER = 0) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x = false := by
  cases h : x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x
  · rfl
  · exfalso
    have hu := (keel_x64_ring3_access_allowed_sound X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x h).2.1 rfl
    exact ((keel_x64_walk_effective_user_sound p4 p3 p2 p1).mp hu).2.2.2.2.1 hsup

theorem keel_x64_cpl3_denies_supervisor_pdpt (p4 p3 p2 p1 : Int) (is_w is_x : Bool)
    (hsup : tautBand p3 X64_PTE_USER = 0) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x = false := by
  cases h : x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x
  · rfl
  · exfalso
    have hu := (keel_x64_ring3_access_allowed_sound X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x h).2.1 rfl
    exact ((keel_x64_walk_effective_user_sound p4 p3 p2 p1).mp hu).2.2.2.2.2.1 hsup

theorem keel_x64_cpl3_denies_supervisor_pd (p4 p3 p2 p1 : Int) (is_w is_x : Bool)
    (hsup : tautBand p2 X64_PTE_USER = 0) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x = false := by
  cases h : x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x
  · rfl
  · exfalso
    have hu := (keel_x64_ring3_access_allowed_sound X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x h).2.1 rfl
    exact ((keel_x64_walk_effective_user_sound p4 p3 p2 p1).mp hu).2.2.2.2.2.2.1 hsup

-- Keel never uses Ring 1 or Ring 2: both are unconditionally denied!
theorem keel_x64_rings12_always_denied (p4 p3 p2 p1 : Int) (is_w is_x : Bool) :
    x64_ring3_access_allowed X64Cpl.Ring1 p4 p3 p2 p1 is_w is_x = false ∧
    x64_ring3_access_allowed X64Cpl.Ring2 p4 p3 p2 p1 is_w is_x = false := by
  constructor <;> (dsimp only [x64_ring3_access_allowed]; split <;> simp)

-- Hardware SMEP Shield: Ring-0 (`CPL=0`) NEVER executes a user-accessible (`US=1`) page!
theorem keel_x64_cpl0_smep_denies_user_exec (p4 p3 p2 p1 : Int) (is_w : Bool)
    (huser : x64_walk_effective_user p4 p3 p2 p1 = true) :
    x64_ring3_access_allowed X64Cpl.Ring0 p4 p3 p2 p1 is_w true = false := by
  dsimp only [x64_ring3_access_allowed]
  split
  · rfl
  · simp [huser]

-- Isolated kernel mapping unconditionally blocks Ring-3 access (read, write, and exec)!
theorem keel_x64_kernel_mapping_denies_ring3 (va p4 p3 p2 p1 : Int) (is_w is_x : Bool)
    (hiso : x64_kernel_mapping_isolated va p4 p3 p2 p1 = true) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 p1 is_w is_x = false := by
  dsimp only [x64_kernel_mapping_isolated] at hiso
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hiso
  dsimp only [x64_ring3_access_allowed]
  split
  · rfl
  · simp [hiso.1.2]

-- Any canonical kernel VA mapped with a supervisor `x64_make_leaf_raw` (`user=false`) is isolated!
theorem keel_x64_kernel_leaf_isolated
    (va p4 p3 p2 pfn : Int) (w x : Bool)
    (hcan : x64_va_is_canonical va = true)
    (hpfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (w ∧ x)) :
    x64_kernel_mapping_isolated va p4 p3 p2 (x64_make_leaf_raw pfn w x false) = true := by
  dsimp only [x64_kernel_mapping_isolated]
  have hnouser : x64_walk_effective_user p4 p3 p2 (x64_make_leaf_raw pfn w x false) = false := by
    have hu := keel_discharge_x64_make_leaf_raw_ensures_2 pfn w x false hpfn hwx
    dsimp only at hu
    have h4 : tautBand (x64_make_leaf_raw pfn w x false) X64_PTE_USER = 0 := by
      dsimp only [X64_PTE_USER]
      rw [show tautShl 1 2 = 4 from rfl]
      exact bne_eq_false_iff_eq.mp hu
    dsimp only [x64_walk_effective_user]
    simp [h4]
  have hwx_walk := keel_x64_walk_wx_from_leaf p4 p3 p2 _
    (keel_x64_make_leaf_passes_wx_check pfn w x false hpfn hwx).1
  simp [hcan, hnouser, hwx_walk]

-- Negative controls: RWX forged mappings & user-accessible kernel pages are strictly rejected!
theorem keel_x64_neg_rwx_user_pte_rejected :
    let tbl := x64_make_table_raw 537518080 true
    let rwx_leaf := tautBor (x64_make_leaf_raw 131200 false true true) X64_PTE_WRITABLE
    x64_raw_is_wx_safe rwx_leaf = false ∧
    x64_walk_is_wx_safe tbl tbl tbl rwx_leaf = false := by
  decide

theorem keel_x64_neg_rwx_kernel_pte_rejected :
    let tbl := x64_make_table_raw 537518080 false
    let rwx_kleaf := tautBor (x64_make_leaf_raw 131200 false true false) X64_PTE_WRITABLE
    x64_raw_is_wx_safe rwx_kleaf = false ∧
    x64_walk_is_wx_safe tbl tbl tbl rwx_kleaf = false ∧
    x64_kernel_mapping_isolated X64_CANONICAL_HIGH_MIN tbl tbl tbl rwx_kleaf = false := by
  decide

theorem keel_x64_neg_user_accessible_kernel_page_rejected :
    let tbl := x64_make_table_raw 537518080 true
    let user_leaf := x64_make_leaf_raw 131200 false true true
    x64_walk_effective_user tbl tbl tbl user_leaf = true ∧
    x64_kernel_mapping_isolated X64_CANONICAL_HIGH_MIN tbl tbl tbl user_leaf = false := by
  decide

theorem keel_x64_neg_ring3_access_kernel_leaf_denied :
    let tbl := x64_make_table_raw 537518080 true
    let kleaf_rw := x64_make_leaf_raw 131200 true false false
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl kleaf_rw false false = false ∧
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl kleaf_rw true false = false ∧
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl kleaf_rw false true = false := by
  decide

theorem keel_x64_neg_ring3_write_ro_user_denied :
    let tbl := x64_make_table_raw 537518080 true
    let urx := x64_make_leaf_raw 131200 false true true
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl urx false true = true ∧
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl urx true false = false := by
  decide

theorem keel_x64_neg_ring3_exec_rw_user_denied :
    let tbl := x64_make_table_raw 537518080 true
    let urw := x64_make_leaf_raw 131200 true false true
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl urw true false = true ∧
    x64_ring3_access_allowed X64Cpl.Ring3 tbl tbl tbl urw false true = false := by
  decide

theorem keel_x64_neg_smep_ring0_exec_user_denied :
    let tbl := x64_make_table_raw 537518080 true
    let urx := x64_make_leaf_raw 131200 false true true
    x64_ring3_access_allowed X64Cpl.Ring0 tbl tbl tbl urx false true = false := by
  decide

-- ============================================================================
-- 8. GDT/IDT Descriptor Alignment, Limit & Kernel Trap-Frame Guard Proofs
-- ============================================================================

theorem keel_discharge_x64_gdt_table_valid_ensures_0 :
    boot.taut_obl_prop_x64_gdt_table_valid_ensures_0 := by
  intro base limit num_entries
  dsimp only [x64_gdt_table_valid]
  split
  · left; simp
  · next h =>
    right
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h0; exact h (Or.inl (Or.inl (Or.inl (Or.inl h0))))
    · exact Classical.byContradiction fun hne => h (Or.inl (Or.inl (Or.inl (Or.inr hne))))
    · exact Classical.byContradiction fun hnc => h (Or.inl (Or.inl (Or.inr hnc)))
    · exact Classical.byContradiction fun hlt => h (Or.inl (Or.inr (by omega)))
    · exact Classical.byContradiction fun hgt => h (Or.inr (by omega))

theorem keel_discharge_x64_idt_table_valid_ensures_0 :
    boot.taut_obl_prop_x64_idt_table_valid_ensures_0 := by
  intro base limit num_gates
  dsimp only [x64_idt_table_valid]
  split
  · left; simp
  · next h =>
    right
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h0; exact h (Or.inl (Or.inl (Or.inl (Or.inl h0))))
    · exact Classical.byContradiction fun hne => h (Or.inl (Or.inl (Or.inl (Or.inr hne))))
    · exact Classical.byContradiction fun hnc => h (Or.inl (Or.inl (Or.inr hnc)))
    · exact Classical.byContradiction fun hlt => h (Or.inl (Or.inr (by omega)))
    · exact Classical.byContradiction fun hgt => h (Or.inr (by omega))

-- Pinned to `arch/x86_64_paging.taut::x64_gdt_table_valid`
theorem keel_x64_gdt_table_valid_sound (base limit num_entries : Int) :
    x64_gdt_table_valid base limit num_entries = true ↔
      (base ≠ 0 ∧ tautBand base 7 = 0 ∧ x64_va_is_canonical base = true ∧
       num_entries ≥ X64_GDT_MIN_ENTRIES ∧ num_entries ≤ X64_GDT_MAX_ENTRIES ∧
       limit = num_entries * 8 - 1) := by
  dsimp only [x64_gdt_table_valid]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      have hlim : limit = num_entries * 8 - 1 := beq_iff_eq.mp h
      refine ⟨?_, ?_, ?_, ?_, ?_, hlim⟩
      · intro h0; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl h0))))
      · exact Classical.byContradiction fun hne => hnot (Or.inl (Or.inl (Or.inl (Or.inr hne))))
      · exact Classical.byContradiction fun hnc => hnot (Or.inl (Or.inl (Or.inr hnc)))
      · exact Classical.byContradiction fun hlt => hnot (Or.inl (Or.inr (by omega)))
      · exact Classical.byContradiction fun hgt => hnot (Or.inr (by omega))
  · rintro ⟨hb0, hal, hcan, hmin, hmax, hlim⟩
    have hnot : ¬ (((((base = 0) ∨ (tautBand base 7 ≠ 0)) ∨ (¬ (x64_va_is_canonical base = true))) ∨
        (num_entries < X64_GDT_MIN_ENTRIES)) ∨ (num_entries > X64_GDT_MAX_ENTRIES)) := by
      rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact hb0 h1
      · exact h2 hal
      · exact h3 hcan
      · omega
      · omega
    simp only [hnot, ite_false, hlim, beq_self_eq_true]

-- GDT limit invariants: valid GDT ALWAYS has `limit ≥ 47`, `limit ≤ 65535`, and `limit % 8 = 7`!
theorem keel_x64_gdt_limit_bounds_and_mod8 (base limit num_entries : Int)
    (h : x64_gdt_table_valid base limit num_entries = true) :
    limit ≥ 47 ∧ limit ≤ 65535 ∧ limit % 8 = 7 := by
  rcases (keel_x64_gdt_table_valid_sound base limit num_entries).mp h with ⟨_, _, _, hmin, hmax, hlim⟩
  dsimp only [X64_GDT_MIN_ENTRIES, X64_GDT_MAX_ENTRIES] at hmin hmax
  omega

-- Pinned to `arch/x86_64_paging.taut::x64_idt_table_valid`
theorem keel_x64_idt_table_valid_sound (base limit num_gates : Int) :
    x64_idt_table_valid base limit num_gates = true ↔
      (base ≠ 0 ∧ tautBand base 15 = 0 ∧ x64_va_is_canonical base = true ∧
       num_gates ≥ X64_IDT_MIN_GATES ∧ num_gates ≤ X64_IDT_MAX_GATES ∧
       limit = num_gates * 16 - 1) := by
  dsimp only [x64_idt_table_valid]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      have hlim : limit = num_gates * 16 - 1 := beq_iff_eq.mp h
      refine ⟨?_, ?_, ?_, ?_, ?_, hlim⟩
      · intro h0; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl h0))))
      · exact Classical.byContradiction fun hne => hnot (Or.inl (Or.inl (Or.inl (Or.inr hne))))
      · exact Classical.byContradiction fun hnc => hnot (Or.inl (Or.inl (Or.inr hnc)))
      · exact Classical.byContradiction fun hlt => hnot (Or.inl (Or.inr (by omega)))
      · exact Classical.byContradiction fun hgt => hnot (Or.inr (by omega))
  · rintro ⟨hb0, hal, hcan, hmin, hmax, hlim⟩
    have hnot : ¬ (((((base = 0) ∨ (tautBand base 15 ≠ 0)) ∨ (¬ (x64_va_is_canonical base = true))) ∨
        (num_gates < X64_IDT_MIN_GATES)) ∨ (num_gates > X64_IDT_MAX_GATES)) := by
      rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact hb0 h1
      · exact h2 hal
      · exact h3 hcan
      · omega
      · omega
    simp only [hnot, ite_false, hlim, beq_self_eq_true]

-- IDT limit invariants: valid IDT ALWAYS has `limit ≥ 2063`, `limit ≤ 4095`, and `limit % 16 = 15`!
theorem keel_x64_idt_limit_bounds_and_mod16 (base limit num_gates : Int)
    (h : x64_idt_table_valid base limit num_gates = true) :
    limit ≥ 2063 ∧ limit ≤ 4095 ∧ limit % 16 = 15 := by
  rcases (keel_x64_idt_table_valid_sound base limit num_gates).mp h with ⟨_, _, _, hmin, hmax, hlim⟩
  dsimp only [X64_IDT_MIN_GATES, X64_IDT_MAX_GATES] at hmin hmax
  omega

-- Pinned to `arch/x86_64_paging.taut::x64_gdt_desc_dpl_matches_sel`
theorem keel_x64_gdt_desc_dpl_matches_sel_sound (desc sel : Int) :
    x64_gdt_desc_dpl_matches_sel desc sel = true ↔
      (tautBand (tautUshr desc 47) 1 = 1 ∧ sel ≥ 8 ∧
       tautBand (tautUshr desc 45) 3 = tautBand sel 3) := by
  dsimp only [x64_gdt_desc_dpl_matches_sel]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

-- Canonical Keel GDT descriptors satisfy exact DPL/RPL privilege congruence!
theorem keel_x64_gdt_kernel_user_dpl_congruent :
    x64_gdt_desc_dpl_matches_sel X64_GDT_KERNEL_CODE64 X64_SEL_KERNEL_CODE = true ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_KERNEL_DATA64 X64_SEL_KERNEL_DATA = true ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_USER_CODE64 X64_SEL_USER_CODE = true ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_USER_DATA64 X64_SEL_USER_DATA = true := by
  decide

-- Negative controls: cross-ring GDT/selector mismatch & null selector strictly rejected!
theorem keel_x64_neg_gdt_dpl_mismatch_rejected :
    x64_gdt_desc_dpl_matches_sel X64_GDT_KERNEL_CODE64 X64_SEL_USER_CODE = false ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_USER_CODE64 X64_SEL_KERNEL_CODE = false ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_KERNEL_DATA64 X64_SEL_USER_DATA = false ∧
    x64_gdt_desc_dpl_matches_sel X64_GDT_KERNEL_CODE64 0 = false := by
  decide

theorem keel_x64_seg_ring0_ring3_disjoint (sel : Int) :
    ¬ (x64_seg_selector_is_ring0 sel = true ∧ x64_seg_selector_is_ring3 sel = true) := by
  rintro ⟨h0, h3⟩
  dsimp only [x64_seg_selector_is_ring0, x64_seg_selector_is_ring3] at h0 h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h3
  omega

theorem keel_x64_neg_gdt_unaligned_or_bad_limit :
    x64_gdt_table_valid 0 47 6 = false ∧
    x64_gdt_table_valid 537518084 47 6 = false ∧
    x64_gdt_table_valid 140737488355328 47 6 = false ∧
    x64_gdt_table_valid 537518080 46 6 = false ∧
    x64_gdt_table_valid 537518080 39 5 = false := by
  decide

theorem keel_x64_neg_idt_unaligned_or_bad_limit :
    x64_idt_table_valid 0 4095 256 = false ∧
    x64_idt_table_valid 537518088 4095 256 = false ∧
    x64_idt_table_valid 140737488355328 4095 256 = false ∧
    x64_idt_table_valid 537518080 4094 256 = false ∧
    x64_idt_table_valid 537518080 2047 128 = false ∧
    x64_idt_table_valid 537518080 4111 257 = false := by
  decide

-- Pinned to `arch/x86_64_paging.taut::x64_idt_gate_entry_safe`
theorem keel_x64_idt_gate_entry_safe_sound (gate_lo gate_hi vec : Int) :
    x64_idt_gate_entry_safe gate_lo gate_hi vec = true →
      tautBand (tautUshr gate_lo 47) 1 = 1 ∧
      tautBand (tautUshr gate_lo 16) 65535 ≥ 8 ∧
      tautBand (tautBand (tautUshr gate_lo 16) 65535) 3 = 0 ∧
      (tautBand (tautUshr gate_lo 40) 15 = 14 ∨ tautBand (tautUshr gate_lo 40) 15 = 15) ∧
      tautUshr gate_hi 32 = 0 ∧
      (vec = 128 → tautBand (tautUshr gate_lo 45) 3 = 3) ∧
      (vec ≠ 128 → tautBand (tautUshr gate_lo 45) 3 = 0) := by
  intro h
  dsimp only [x64_idt_gate_entry_safe] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2, h.1.1.1.2, h.1.1.2, ?_, ?_⟩
  · intro h128; have hd := h.2; simp only [h128, ite_true] at hd; exact beq_iff_eq.mp hd
  · intro hne; have hd := h.2; simp only [hne, ite_false] at hd; exact beq_iff_eq.mp hd

-- IDT privilege boundary: ANY non-syscall vector with `DPL ≠ 0` is strictly rejected!
theorem keel_x64_idt_rejects_dpl3_on_non_syscall (gate_lo gate_hi vec : Int)
    (hne : vec ≠ 128) (hdpl : tautBand (tautUshr gate_lo 45) 3 = 3) :
    x64_idt_gate_entry_safe gate_lo gate_hi vec = false := by
  cases h : x64_idt_gate_entry_safe gate_lo gate_hi vec
  · rfl
  · exfalso
    have h0 := (keel_x64_idt_gate_entry_safe_sound gate_lo gate_hi vec h).2.2.2.2.2.2 hne
    omega

-- IDT privilege boundary: ANY gate targeting a Ring-3 CS selector (`(cs & 3) = 3`) is strictly rejected!
theorem keel_x64_idt_rejects_user_cs (gate_lo gate_hi vec : Int)
    (hcs3 : tautBand (tautBand (tautUshr gate_lo 16) 65535) 3 ≠ 0) :
    x64_idt_gate_entry_safe gate_lo gate_hi vec = false := by
  cases h : x64_idt_gate_entry_safe gate_lo gate_hi vec
  · rfl
  · exfalso
    exact hcs3 (keel_x64_idt_gate_entry_safe_sound gate_lo gate_hi vec h).2.2.1

-- Concrete positive & negative IDT gate controls (syscall `int $0x80` vs `#PF` / `#GP` / APIC timer).
theorem keel_x64_idt_syscall_and_exception_gates_valid :
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396480 X64_SEL_KERNEL_CODE 0 3 false)
      (x64_idt_make_gate_hi 537396480) 128 = true ∧
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396736 X64_SEL_KERNEL_CODE 1 0 true)
      (x64_idt_make_gate_hi 537396736) 14 = true ∧
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396992 X64_SEL_KERNEL_CODE 0 0 false)
      (x64_idt_make_gate_hi 537396992) 32 = true := by
  decide

theorem keel_x64_neg_idt_dpl3_exception_and_noncanon_rejected :
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396736 X64_SEL_KERNEL_CODE 0 3 false)
      (x64_idt_make_gate_hi 537396736) 14 = false ∧
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396992 X64_SEL_KERNEL_CODE 0 3 false)
      (x64_idt_make_gate_hi 537396992) 32 = false ∧
    x64_idt_gate_entry_safe (x64_idt_make_gate_lo 537396480 X64_SEL_KERNEL_CODE 0 0 false)
      (x64_idt_make_gate_hi 537396480) 128 = false := by
  decide

-- Pinned to `arch/x86_64_paging.taut::x64_tss_rsp0_valid`
theorem keel_x64_tss_rsp0_valid_sound (rsp0 kstack_lo kstack_hi : Int) :
    x64_tss_rsp0_valid rsp0 kstack_lo kstack_hi = true ↔
      (kstack_lo ≤ X64_CANONICAL_LOW_MAX - 4096 ∧ kstack_hi ≤ X64_CANONICAL_LOW_MAX ∧
       kstack_lo + 4096 ≤ kstack_hi ∧ rsp0 ≠ 0 ∧ tautBand rsp0 15 = 0 ∧
       x64_va_is_canonical rsp0 = true ∧ rsp0 ≥ kstack_lo + 4096 ∧ rsp0 ≤ kstack_hi) := by
  dsimp only [x64_tss_rsp0_valid]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
      refine ⟨by omega, by omega, by omega, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hnot : ¬ (((kstack_lo > X64_CANONICAL_LOW_MAX - 4096) ∨ (kstack_hi > X64_CANONICAL_LOW_MAX)) ∨
        ((kstack_lo + 4096) > kstack_hi)) := by omega
    simp [hnot, h4, h5, h6, h7, h8]

-- Pinned to `arch/x86_64_paging.taut::x64_trapframe_bounds_valid`
theorem keel_x64_trapframe_bounds_valid_sound (tf_addr kstack_lo kstack_hi : Int) :
    x64_trapframe_bounds_valid tf_addr kstack_lo kstack_hi = true ↔
      (kstack_lo ≤ X64_CANONICAL_LOW_MAX - 4096 ∧ kstack_hi ≤ X64_CANONICAL_LOW_MAX ∧
       kstack_lo + 4096 ≤ kstack_hi ∧ tf_addr ≤ X64_CANONICAL_LOW_MAX - 208 ∧
       tf_addr ≠ 0 ∧ tautBand tf_addr 15 = 0 ∧ x64_va_is_canonical tf_addr = true ∧
       tf_addr ≥ kstack_lo + 4096 ∧ tf_addr + 208 ≤ kstack_hi) := by
  dsimp only [x64_trapframe_bounds_valid]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
      refine ⟨by omega, by omega, by omega, by omega, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hnot : ¬ ((((kstack_lo > X64_CANONICAL_LOW_MAX - 4096) ∨ (kstack_hi > X64_CANONICAL_LOW_MAX)) ∨
        ((kstack_lo + 4096) > kstack_hi)) ∨ (tf_addr > X64_CANONICAL_LOW_MAX - 208)) := by omega
    simp [hnot, h5, h6, h7, h8, h9]

-- Trap-frame guard-page isolation: every valid 208-byte `X64TrapFrameAbi` is strictly disjoint
-- from the unmapped 4 KiB kernel stack guard page `[kstack_lo, kstack_lo + 4096)`!
theorem keel_x64_trapframe_disjoint_from_guard (tf_addr kstack_lo kstack_hi : Int)
    (h : x64_trapframe_bounds_valid tf_addr kstack_lo kstack_hi = true) :
    addr_ranges_disjoint tf_addr (tf_addr + 208) kstack_lo (kstack_lo + 4096) = true := by
  rcases (keel_x64_trapframe_bounds_valid_sound tf_addr kstack_lo kstack_hi).mp h with
    ⟨_, _, _, _, _, _, _, hge, _⟩
  dsimp only [addr_ranges_disjoint]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩

-- Negative controls: TSS.RSP0 & TrapFrame inside guard page, misaligned, or overflowing stack fail closed!
theorem keel_x64_neg_tss_rsp0_and_trapframe_rejected :
    x64_tss_rsp0_valid 537432064 537432064 537444352 = false ∧
    x64_tss_rsp0_valid 537436168 537432064 537444352 = false ∧
    x64_tss_rsp0_valid 537448448 537432064 537444352 = false ∧
    x64_trapframe_bounds_valid 537432064 537432064 537444352 = false ∧
    x64_trapframe_bounds_valid 537444256 537432064 537444352 = false ∧
    x64_trapframe_bounds_valid 537436168 537432064 537444352 = false := by
  decide

-- Additional `iretq` hardware-frame privilege negative controls: kernel RSP, IOPL=3, IF=1, MB1=0!
theorem keel_x64_iret_rejects_kernel_rsp (rip cs rflags ss : Int) :
    x64_trapframe_iret_safe rip cs rflags X64_CANONICAL_HIGH_MIN ss = false := by
  dsimp only [x64_trapframe_iret_safe]
  have h : x64_va_is_user_canonical X64_CANONICAL_HIGH_MIN = false := by decide
  simp [h]

theorem keel_x64_iret_rejects_iopl3_rflags (rip cs rsp ss : Int) :
    x64_trapframe_iret_safe rip cs 12290 rsp ss = false := by
  dsimp only [x64_trapframe_iret_safe]
  have h : x64_rflags_is_user_safe 12290 = false := by decide
  simp [h]

theorem keel_x64_iret_rejects_if_rflags (rip cs rsp ss : Int) :
    x64_trapframe_iret_safe rip cs 514 rsp ss = false := by
  dsimp only [x64_trapframe_iret_safe]
  have h : x64_rflags_is_user_safe 514 = false := by decide
  simp [h]

theorem keel_x64_iret_rejects_missing_mb1 (rip cs rsp ss : Int) :
    x64_trapframe_iret_safe rip cs 0 rsp ss = false := by
  dsimp only [x64_trapframe_iret_safe]
  have h : x64_rflags_is_user_safe 0 = false := by decide
  simp [h]

-- Validated `x64_tss_rsp0_valid` + sanitized `iretq` frame composes directly into `x64_context_switch_safe`!
theorem keel_x64_tss_and_iret_compose_context_switch
    (pml4_pa pcid rsp0 kstack_lo kstack_hi rip rsp saved_rf : Int)
    (hpml4_nz : tautBand (tautUshr pml4_pa 12) X64_PFN_MAX ≠ 0)
    (hpml4_al : tautBand pml4_pa 4095 = 0) (hpml4_max : pml4_pa ≤ X64_PA_MAX) (hpcid : pcid ≤ 4095)
    (hrsp0 : x64_tss_rsp0_valid rsp0 kstack_lo kstack_hi = true)
    (hrip : x64_va_is_user_canonical rip = true)
    (hrsp : x64_va_is_user_canonical rsp = true) :
    x64_context_switch_safe true (x64_cr3_make pml4_pa pcid) rsp0 rip
      X64_SEL_USER_CODE (x64_rflags_sanitize_user saved_rf) rsp X64_SEL_USER_DATA = true := by
  have hcr3 := keel_x64_cr3_make_sound pml4_pa pcid hpml4_al hpml4_max hpcid
  rcases (keel_x64_tss_rsp0_valid_sound rsp0 kstack_lo kstack_hi).mp hrsp0 with
    ⟨_, _, _, hr0_nz, hr0_al, hr0_can, _, _⟩
  have hrf := (keel_x64_rflags_sanitize_user_safe saved_rf).2.2
  dsimp only [x64_context_switch_safe, x64_trapframe_iret_safe]
  simp [hcr3.2.1, hcr3.2.2, hpml4_nz, hr0_nz, hr0_al, hr0_can, hrip, hrsp, hrf]

-- ============================================================================
-- 9. Compositional 4-Level Walk Symmetry, Universal Permission & CR3 Theorems
-- ============================================================================

theorem keel_x64_walk_effective_user_swap_upper (p4 p3 p2 p1 : Int) :
    x64_walk_effective_user p4 p3 p2 p1 = x64_walk_effective_user p3 p4 p2 p1 := by
  apply Bool.eq_iff_iff.mpr
  rw [keel_x64_walk_effective_user_sound, keel_x64_walk_effective_user_sound]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩

theorem keel_x64_walk_effective_writable_swap_upper (p4 p3 p2 p1 : Int) :
    x64_walk_effective_writable p4 p3 p2 p1 = x64_walk_effective_writable p3 p4 p2 p1 := by
  apply Bool.eq_iff_iff.mpr
  rw [keel_x64_walk_effective_writable_sound, keel_x64_walk_effective_writable_sound]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩

theorem keel_x64_walk_effective_exec_swap_upper (p4 p3 p2 p1 : Int) :
    x64_walk_effective_exec p4 p3 p2 p1 = x64_walk_effective_exec p3 p4 p2 p1 := by
  apply Bool.eq_iff_iff.mpr
  rw [keel_x64_walk_effective_exec_sound, keel_x64_walk_effective_exec_sound]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, f, e, g, h⟩

theorem keel_x64_walk_wx_safe_swap_upper (p4 p3 p2 p1 : Int) :
    x64_walk_is_wx_safe p4 p3 p2 p1 = x64_walk_is_wx_safe p3 p4 p2 p1 := by
  dsimp only [x64_walk_is_wx_safe]
  rw [keel_x64_walk_effective_writable_swap_upper, keel_x64_walk_effective_exec_swap_upper]

private theorem x64p_table_present_rw (pa : Int) (u : Bool)
    (hal : tautBand pa 4095 = 0) (hmax : pa ≤ X64_PA_MAX) :
    tautBand (x64_make_table_raw pa u) X64_PTE_PRESENT ≠ 0 ∧
    tautBand (x64_make_table_raw pa u) X64_PTE_WRITABLE ≠ 0 := by
  have h3 := (keel_x64_table_desc_valid pa u hal hmax).1
  have hbv3 : BitVec.ofInt 64 (x64_make_table_raw pa u) &&& BitVec.ofInt 64 3 = BitVec.ofInt 64 3 := by
    have := congrArg (BitVec.ofInt 64) h3
    rw [taut_bv_ofInt_band] at this; exact this
  constructor
  · intro hz
    have hbv1 : BitVec.ofInt 64 (x64_make_table_raw pa u) &&& BitVec.ofInt 64 1 = 0#64 := by
      have := congrArg (BitVec.ofInt 64) hz
      rw [taut_bv_ofInt_band] at this; exact this
    have hb0 := congrArg (fun bv => bv.getLsbD 0) hbv3
    have hb0' := congrArg (fun bv => bv.getLsbD 0) hbv1
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb0 hb0'
    have h30 : (BitVec.ofInt 64 3).getLsbD 0 = true := by decide
    have h10 : (BitVec.ofInt 64 1).getLsbD 0 = true := by decide
    rw [h30, Bool.and_true] at hb0
    rw [h10, Bool.and_true, hb0] at hb0'
    cases hb0'
  · intro hz
    dsimp only [X64_PTE_WRITABLE] at hz
    rw [show tautShl 1 1 = 2 from rfl] at hz
    have hbv2 : BitVec.ofInt 64 (x64_make_table_raw pa u) &&& BitVec.ofInt 64 2 = 0#64 := by
      have := congrArg (BitVec.ofInt 64) hz
      rw [taut_bv_ofInt_band] at this; exact this
    have hb1 := congrArg (fun bv => bv.getLsbD 1) hbv3
    have hb1' := congrArg (fun bv => bv.getLsbD 1) hbv2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb1 hb1'
    have h31 : (BitVec.ofInt 64 3).getLsbD 1 = true := by decide
    have h21 : (BitVec.ofInt 64 2).getLsbD 1 = true := by decide
    rw [h31, Bool.and_true] at hb1
    rw [h21, Bool.and_true, hb1] at hb1'
    cases hb1'

-- Universal positive check: 4-level user boot walk with any valid user leaf allows Ring-3 read!
theorem keel_x64_walk_user_leaf_allows_ring3_read
    (pa4 pa3 pa2 pfn : Int) (w x : Bool)
    (ha4 : tautBand pa4 4095 = 0) (hm4 : pa4 ≤ X64_PA_MAX)
    (ha3 : tautBand pa3 4095 = 0) (hm3 : pa3 ≤ X64_PA_MAX)
    (ha2 : tautBand pa2 4095 = 0) (hm2 : pa2 ≤ X64_PA_MAX)
    (hpfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (w ∧ x)) :
    x64_ring3_access_allowed X64Cpl.Ring3
      (x64_make_table_raw pa4 true)
      (x64_make_table_raw pa3 true)
      (x64_make_table_raw pa2 true)
      (x64_make_leaf_raw pfn w x true) false false = true := by
  have hp4 := (x64p_table_present_rw pa4 true ha4 hm4).1
  have hp3 := (x64p_table_present_rw pa3 true ha3 hm3).1
  have hp2 := (x64p_table_present_rw pa2 true ha2 hm2).1
  have hp1 : tautBand (x64_make_leaf_raw pfn w x true) X64_PTE_PRESENT ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn w x true hpfn hwx
    dsimp only [X64_PTE_PRESENT]; omega
  have hu4 : tautBand (x64_make_table_raw pa4 true) X64_PTE_USER ≠ 0 :=
    bne_iff_ne.mp (keel_x64_table_desc_valid pa4 true ha4 hm4).2.1
  have hu3 : tautBand (x64_make_table_raw pa3 true) X64_PTE_USER ≠ 0 :=
    bne_iff_ne.mp (keel_x64_table_desc_valid pa3 true ha3 hm3).2.1
  have hu2 : tautBand (x64_make_table_raw pa2 true) X64_PTE_USER ≠ 0 :=
    bne_iff_ne.mp (keel_x64_table_desc_valid pa2 true ha2 hm2).2.1
  have hu1 : tautBand (x64_make_leaf_raw pfn w x true) X64_PTE_USER ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_2 pfn w x true hpfn hwx
    dsimp only [X64_PTE_USER] at h ⊢
    rw [show tautShl 1 2 = 4 from rfl]
    exact bne_iff_ne.mp h
  have heff_u : x64_walk_effective_user
      (x64_make_table_raw pa4 true) (x64_make_table_raw pa3 true)
      (x64_make_table_raw pa2 true) (x64_make_leaf_raw pfn w x true) = true :=
    (keel_x64_walk_effective_user_sound _ _ _ _).mpr ⟨hp4, hp3, hp2, hp1, hu4, hu3, hu2, hu1⟩
  dsimp only [x64_ring3_access_allowed]
  simp [hp4, hp3, hp2, hp1, heff_u]

-- Universal Ring-3 RX leaf theorem: allows Ring-3 execute AND strictly denies Ring-3 write!
theorem keel_x64_walk_user_rx_allows_exec_denies_write
    (pa4 pa3 pa2 pfn : Int)
    (ha4 : tautBand pa4 4095 = 0) (hm4 : pa4 ≤ X64_PA_MAX)
    (ha3 : tautBand pa3 4095 = 0) (hm3 : pa3 ≤ X64_PA_MAX)
    (ha2 : tautBand pa2 4095 = 0) (hm2 : pa2 ≤ X64_PA_MAX)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    let t4 := x64_make_table_raw pa4 true
    let t3 := x64_make_table_raw pa3 true
    let t2 := x64_make_table_raw pa2 true
    let leaf := x64_make_leaf_raw pfn false true true
    x64_ring3_access_allowed X64Cpl.Ring3 t4 t3 t2 leaf false true = true ∧
    x64_ring3_access_allowed X64Cpl.Ring3 t4 t3 t2 leaf true false = false := by
  have hp4 := (x64p_table_present_rw pa4 true ha4 hm4).1
  have hp3 := (x64p_table_present_rw pa3 true ha3 hm3).1
  have hp2 := (x64p_table_present_rw pa2 true ha2 hm2).1
  have hp1 : tautBand (x64_make_leaf_raw pfn false true true) X64_PTE_PRESENT ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn false true true hpfn (by simp)
    dsimp only [X64_PTE_PRESENT]; omega
  have hu4 := bne_iff_ne.mp (keel_x64_table_desc_valid pa4 true ha4 hm4).2.1
  have hu3 := bne_iff_ne.mp (keel_x64_table_desc_valid pa3 true ha3 hm3).2.1
  have hu2 := bne_iff_ne.mp (keel_x64_table_desc_valid pa2 true ha2 hm2).2.1
  have hu1 : tautBand (x64_make_leaf_raw pfn false true true) X64_PTE_USER ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_2 pfn false true true hpfn (by simp)
    dsimp only [X64_PTE_USER]; rw [show tautShl 1 2 = 4 from rfl]; exact bne_iff_ne.mp h
  have hx4 := (keel_x64_table_desc_valid pa4 true ha4 hm4).2.2.2.1
  have hx3 := (keel_x64_table_desc_valid pa3 true ha3 hm3).2.2.2.1
  have hx2 := (keel_x64_table_desc_valid pa2 true ha2 hm2).2.2.2.1
  have hx1 : tautBand (tautUshr (x64_make_leaf_raw pfn false true true) 63) 1 = 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_3 pfn false true true hpfn (by simp)
    dsimp only at h
    exact beq_iff_eq.mp h
  have hw1 : tautBand (x64_make_leaf_raw pfn false true true) X64_PTE_WRITABLE = 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_1 pfn false true true hpfn (by simp)
    dsimp only [X64_PTE_WRITABLE]; rw [show tautShl 1 1 = 2 from rfl]; exact bne_eq_false_iff_eq.mp h
  have heff_u := (keel_x64_walk_effective_user_sound _ _ _ _).mpr ⟨hp4, hp3, hp2, hp1, hu4, hu3, hu2, hu1⟩
  have heff_x := (keel_x64_walk_effective_exec_sound _ _ _ _).mpr ⟨hp4, hp3, hp2, hp1, hx4, hx3, hx2, hx1⟩
  have heff_w : x64_walk_effective_writable
      (x64_make_table_raw pa4 true) (x64_make_table_raw pa3 true)
      (x64_make_table_raw pa2 true) (x64_make_leaf_raw pfn false true true) = false := by
    dsimp only [x64_walk_effective_writable]; simp [hw1]
  constructor
  · dsimp only [x64_ring3_access_allowed]; simp [hp4, hp3, hp2, hp1, heff_u, heff_x]
  · dsimp only [x64_ring3_access_allowed]; simp [hp4, hp3, hp2, hp1, heff_w]

-- Universal Ring-3 RW+NX leaf theorem: allows Ring-3 write AND strictly denies Ring-3 execute!
theorem keel_x64_walk_user_rw_allows_write_denies_exec
    (pa4 pa3 pa2 pfn : Int)
    (ha4 : tautBand pa4 4095 = 0) (hm4 : pa4 ≤ X64_PA_MAX)
    (ha3 : tautBand pa3 4095 = 0) (hm3 : pa3 ≤ X64_PA_MAX)
    (ha2 : tautBand pa2 4095 = 0) (hm2 : pa2 ≤ X64_PA_MAX)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    let t4 := x64_make_table_raw pa4 true
    let t3 := x64_make_table_raw pa3 true
    let t2 := x64_make_table_raw pa2 true
    let leaf := x64_make_leaf_raw pfn true false true
    x64_ring3_access_allowed X64Cpl.Ring3 t4 t3 t2 leaf true false = true ∧
    x64_ring3_access_allowed X64Cpl.Ring3 t4 t3 t2 leaf false true = false := by
  have hp4 := (x64p_table_present_rw pa4 true ha4 hm4).1
  have hp3 := (x64p_table_present_rw pa3 true ha3 hm3).1
  have hp2 := (x64p_table_present_rw pa2 true ha2 hm2).1
  have hw4 := (x64p_table_present_rw pa4 true ha4 hm4).2
  have hw3 := (x64p_table_present_rw pa3 true ha3 hm3).2
  have hw2 := (x64p_table_present_rw pa2 true ha2 hm2).2
  have hp1 : tautBand (x64_make_leaf_raw pfn true false true) X64_PTE_PRESENT ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn true false true hpfn (by simp)
    dsimp only [X64_PTE_PRESENT]; omega
  have hu4 := bne_iff_ne.mp (keel_x64_table_desc_valid pa4 true ha4 hm4).2.1
  have hu3 := bne_iff_ne.mp (keel_x64_table_desc_valid pa3 true ha3 hm3).2.1
  have hu2 := bne_iff_ne.mp (keel_x64_table_desc_valid pa2 true ha2 hm2).2.1
  have hu1 : tautBand (x64_make_leaf_raw pfn true false true) X64_PTE_USER ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_2 pfn true false true hpfn (by simp)
    dsimp only [X64_PTE_USER]; rw [show tautShl 1 2 = 4 from rfl]; exact bne_iff_ne.mp h
  have hw1 : tautBand (x64_make_leaf_raw pfn true false true) X64_PTE_WRITABLE ≠ 0 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_1 pfn true false true hpfn (by simp)
    dsimp only [X64_PTE_WRITABLE]; rw [show tautShl 1 1 = 2 from rfl]; exact bne_iff_ne.mp h
  have hnx1 : tautBand (tautUshr (x64_make_leaf_raw pfn true false true) 63) 1 = 1 := by
    have h := keel_discharge_x64_make_leaf_raw_ensures_3 pfn true false true hpfn (by simp)
    dsimp only at h
    have hb := x64p_band_nonneg_le (tautUshr (x64_make_leaf_raw pfn true false true) 63) 1 (by omega)
    have hne0 : tautBand (tautUshr (x64_make_leaf_raw pfn true false true) 63) 1 ≠ 0 :=
      beq_eq_false_iff_ne.mp h
    omega
  have heff_u := (keel_x64_walk_effective_user_sound _ _ _ _).mpr ⟨hp4, hp3, hp2, hp1, hu4, hu3, hu2, hu1⟩
  have heff_w := (keel_x64_walk_effective_writable_sound _ _ _ _).mpr ⟨hp4, hp3, hp2, hp1, hw4, hw3, hw2, hw1⟩
  have heff_x : x64_walk_effective_exec
      (x64_make_table_raw pa4 true) (x64_make_table_raw pa3 true)
      (x64_make_table_raw pa2 true) (x64_make_leaf_raw pfn true false true) = false := by
    dsimp only [x64_walk_effective_exec]
    have hne : (tautBand (tautUshr (x64_make_leaf_raw pfn true false true) 63) 1 == 0) = false := by
      rw [hnx1]; decide
    simp [hne]
  constructor
  · dsimp only [x64_ring3_access_allowed]; simp [hp4, hp3, hp2, hp1, heff_u, heff_w]
  · dsimp only [x64_ring3_access_allowed]; simp [hp4, hp3, hp2, hp1, heff_x]

-- Supervisor upper-directory table (`allow_user = false`) unconditionally blocks Ring-3 even on user leaf!
theorem keel_x64_walk_kernel_table_blocks_ring3_even_if_user_leaf
    (pa_sup p3 p2 p1 : Int) (is_w is_x : Bool)
    (hal : tautBand pa_sup 4095 = 0) (hmax : pa_sup ≤ X64_PA_MAX) :
    x64_ring3_access_allowed X64Cpl.Ring3 (x64_make_table_raw pa_sup false) p3 p2 p1 is_w is_x = false := by
  have hu0 : tautBand (x64_make_table_raw pa_sup false) X64_PTE_USER = 0 :=
    bne_eq_false_iff_eq.mp (keel_x64_table_desc_valid pa_sup false hal hmax).2.1
  exact keel_x64_cpl3_denies_supervisor_pml4 _ p3 p2 p1 is_w is_x hu0

-- Hardware CR3 isolation: distinct 4 KiB-aligned PML4 PFNs ALWAYS isolate address spaces (even with PCID off)!
theorem keel_x64_cr3_distinct_pml4_implies_as_isolated
    (pa_a pcid_a pa_b pcid_b : Int) (pcid_en : Bool)
    (ha_al : tautBand pa_a 4095 = 0) (ha_max : pa_a ≤ X64_PA_MAX) (ha_pc : pcid_a ≤ 4095)
    (hb_al : tautBand pa_b 4095 = 0) (hb_max : pa_b ≤ X64_PA_MAX) (hb_pc : pcid_b ≤ 4095)
    (hne : tautBand (tautUshr pa_a 12) X64_PFN_MAX ≠ tautBand (tautUshr pa_b 12) X64_PFN_MAX) :
    x64_cr3_as_isolated (x64_cr3_make pa_a pcid_a) (x64_cr3_make pa_b pcid_b) pcid_en = true := by
  have ha := (keel_x64_cr3_make_sound pa_a pcid_a ha_al ha_max ha_pc).2.1
  have hb := (keel_x64_cr3_make_sound pa_b pcid_b hb_al hb_max hb_pc).2.1
  dsimp only [x64_cr3_as_isolated]
  rw [ha, hb]
  have hne_b : (tautBand (tautUshr pa_a 12) X64_PFN_MAX != tautBand (tautUshr pa_b 12) X64_PFN_MAX) = true :=
    bne_iff_ne.mpr hne
  simp [hne_b]

-- Hardware CR3 isolation: distinct non-zero PCIDs isolate address spaces when `pcid_enabled = true`!
theorem keel_x64_cr3_distinct_pcid_implies_as_isolated
    (pa_a pcid_a pa_b pcid_b : Int)
    (ha_al : tautBand pa_a 4095 = 0) (ha_max : pa_a ≤ X64_PA_MAX) (ha_pc : 1 ≤ pcid_a ∧ pcid_a ≤ 4095)
    (hb_al : tautBand pa_b 4095 = 0) (hb_max : pa_b ≤ X64_PA_MAX) (hb_pc : 1 ≤ pcid_b ∧ pcid_b ≤ 4095)
    (hne : pcid_a ≠ pcid_b) :
    x64_cr3_as_isolated (x64_cr3_make pa_a pcid_a) (x64_cr3_make pa_b pcid_b) true = true := by
  have ha := (keel_x64_cr3_make_sound pa_a pcid_a ha_al ha_max ha_pc.2).1
  have hb := (keel_x64_cr3_make_sound pa_b pcid_b hb_al hb_max hb_pc.2).1
  have hpa : tautBand pcid_a 4095 = pcid_a := x64p_band_exact_of_nonneg pcid_a 12 (by omega) (by omega)
  have hpb : tautBand pcid_b 4095 = pcid_b := x64p_band_exact_of_nonneg pcid_b 12 (by omega) (by omega)
  dsimp only [x64_cr3_as_isolated]
  rw [ha, hb, hpa, hpb]
  have h1 : (pcid_a != 0) = true := bne_iff_ne.mpr (by omega)
  have h2 : (pcid_b != 0) = true := bne_iff_ne.mpr (by omega)
  have h3 : (pcid_a != pcid_b) = true := bne_iff_ne.mpr hne
  simp [h1, h2, h3]

-- Code64 and Data64 GDT descriptors are strictly disjoint across both privilege rings!
theorem keel_x64_gdt_code64_data64_disjoint (u1 u2 : Bool) :
    x64_gdt_make_code64 u1 ≠ x64_gdt_make_data64 u2 := by
  cases u1 <;> cases u2 <;> decide

-- Ring-3 RFLAGS sanitization is strictly idempotent!
theorem keel_x64_rflags_sanitize_idempotent (saved : Int) :
    x64_rflags_sanitize_user (x64_rflags_sanitize_user saved) = x64_rflags_sanitize_user saved := by
  dsimp only [x64_rflags_sanitize_user, X64_RFLAGS_USER_ALLOWED_MASK, X64_RFLAGS_MB1, tautBor, tautBand]
  congr 1
  simp only [BitVec.ofInt_toInt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 saved).getLsbD i <;>
    cases (BitVec.ofInt 64 2100439).getLsbD i <;>
    cases (BitVec.ofInt 64 2).getLsbD i <;> rfl

-- ============================================================================
-- 10. OOP Bitfield Wrappers, Checked Builders & Unmapping Isolation Theorems
-- ============================================================================

-- Pinned to `arch/x86_64.taut::X64Pte::is_wx_safe`
theorem keel_x64_pte_obj_wx_safe_exact (pte : X64Pte) :
    X64Pte_is_wx_safe pte = x64_raw_is_wx_safe pte.raw :=
  rfl

-- Pinned to `arch/x86_64.taut::SegSelector::is_ring3`
theorem keel_x64_seg_sel_is_ring3_exact (sel : Int) :
    SegSelector_is_ring3 sel = x64_seg_selector_is_ring3 sel ∧
    (SegSelector_is_ring3 sel = true ↔ sel ≥ 8 ∧ tautBand sel 3 = 3) := by
  refine ⟨rfl, ?_⟩
  dsimp only [SegSelector_is_ring3, x64_seg_selector_is_ring3]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

-- Pinned to `arch/x86_64.taut::SegSelector::is_ring0`
theorem keel_x64_seg_sel_is_ring0_exact (sel : Int) :
    SegSelector_is_ring0 sel = x64_seg_selector_is_ring0 sel ∧
    (SegSelector_is_ring0 sel = true ↔ sel ≥ 8 ∧ tautBand sel 3 = 0) := by
  refine ⟨rfl, ?_⟩
  dsimp only [SegSelector_is_ring0, x64_seg_selector_is_ring0]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

-- Pinned to `arch/x86_64.taut::X64GdtEntry::kernel_code64`
theorem keel_x64_gdt_entry_kcode_exact :
    X64GdtEntry_kernel_code64 = X64_GDT_KERNEL_CODE64 ∧
    x64_gdt_desc_dpl_matches_sel X64GdtEntry_kernel_code64 X64_SEL_KERNEL_CODE = true := by
  decide

-- Pinned to `arch/x86_64.taut::X64Rflags::user_default`
theorem keel_x64_rflags_obj_user_default_exact :
    X64Rflags_user_default = X64_RFLAGS_MB1 ∧
    x64_rflags_is_user_safe X64Rflags_user_default = true := by
  decide

-- Mutual exclusion of Ring-0 and Ring-3 on OOP `SegSelector`!
theorem keel_x64_seg_sel_ring0_ring3_disjoint (sel : Int) :
    ¬ (SegSelector_is_ring0 sel = true ∧ SegSelector_is_ring3 sel = true) :=
  keel_x64_seg_ring0_ring3_disjoint sel

-- Fail-closed `x64_make_leaf_checked`: RWX request ALWAYS returns 0 (unmapped)!
theorem keel_x64_make_leaf_checked_rejects_wx (pfn : Int) (u : Bool) :
    x64_make_leaf_checked pfn true true u = 0 := by
  dsimp only [x64_make_leaf_checked]
  simp

-- On all W^X-valid requests, `x64_make_leaf_checked` is bit-identical to `x64_make_leaf_raw`!
theorem keel_x64_make_leaf_checked_eq_raw (pfn : Int) (w x u : Bool) (hwx : ¬ (w ∧ x)) :
    x64_make_leaf_checked pfn w x u = x64_make_leaf_raw pfn w x u := by
  dsimp only [x64_make_leaf_checked, x64_make_leaf_raw]
  cases w <;> cases x
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hwx

-- Unconditional W^X safety of `x64_make_leaf_checked` for ALL inputs (including `w=true, x=true`)!
theorem keel_x64_make_leaf_checked_always_wx_safe (pfn : Int) (w x u : Bool)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    x64_raw_is_wx_safe (x64_make_leaf_checked pfn w x u) = true := by
  cases w <;> cases x
  · rw [keel_x64_make_leaf_checked_eq_raw pfn false false u (by simp)]
    exact (keel_x64_make_leaf_passes_wx_check pfn false false u hpfn (by simp)).1
  · rw [keel_x64_make_leaf_checked_eq_raw pfn false true u (by simp)]
    exact (keel_x64_make_leaf_passes_wx_check pfn false true u hpfn (by simp)).1
  · rw [keel_x64_make_leaf_checked_eq_raw pfn true false u (by simp)]
    exact (keel_x64_make_leaf_passes_wx_check pfn true false u hpfn (by simp)).1
  · rw [keel_x64_make_leaf_checked_rejects_wx pfn u]; decide

-- Present bit of `x64_make_leaf_checked` is set IFF `¬ (w ∧ x)`!
theorem keel_x64_make_leaf_checked_present_iff (pfn : Int) (w x u : Bool)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    (tautBand (x64_make_leaf_checked pfn w x u) X64_PTE_PRESENT ≠ 0) ↔ ¬ (w = true ∧ x = true) := by
  cases w <;> cases x
  · rw [keel_x64_make_leaf_checked_eq_raw pfn false false u (by simp)]
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn false false u hpfn (by simp)
    dsimp only [X64_PTE_PRESENT] at h ⊢
    exact ⟨fun _ => by simp, fun _ => by omega⟩
  · rw [keel_x64_make_leaf_checked_eq_raw pfn false true u (by simp)]
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn false true u hpfn (by simp)
    dsimp only [X64_PTE_PRESENT] at h ⊢
    exact ⟨fun _ => by simp, fun _ => by omega⟩
  · rw [keel_x64_make_leaf_checked_eq_raw pfn true false u (by simp)]
    have h := keel_discharge_x64_make_leaf_raw_ensures_0 pfn true false u hpfn (by simp)
    dsimp only [X64_PTE_PRESENT] at h ⊢
    exact ⟨fun _ => by simp, fun _ => by omega⟩
  · rw [keel_x64_make_leaf_checked_rejects_wx pfn u]
    dsimp only [X64_PTE_PRESENT]; simp [show tautBand 0 1 = 0 by decide]

-- Any 4-level walk ending in `x64_make_leaf_checked` is ALWAYS W^X-safe!
theorem keel_x64_make_leaf_checked_walk_wx_safe (p4 p3 p2 pfn : Int) (w x u : Bool)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    x64_walk_is_wx_safe p4 p3 p2 (x64_make_leaf_checked pfn w x u) = true :=
  keel_x64_walk_wx_from_leaf p4 p3 p2 _ (keel_x64_make_leaf_checked_always_wx_safe pfn w x u hpfn)

-- On RWX request, `x64_make_leaf_checked` unmaps the leaf and denies ALL access at ALL privilege rings!
theorem keel_x64_make_leaf_checked_unmaps_on_wx (cpl : X64Cpl) (p4 p3 p2 pfn : Int)
    (u is_w is_x : Bool) :
    x64_ring3_access_allowed cpl p4 p3 p2 (x64_make_leaf_checked pfn true true u) is_w is_x = false := by
  rw [keel_x64_make_leaf_checked_rejects_wx pfn u]
  exact (keel_x64_walk_absent_leaf_denies_all cpl p4 p3 p2 0 is_w is_x (by decide)).2.2.2

-- Unconditional kernel mapping isolation for `x64_make_leaf_checked` with `user=false`!
theorem keel_x64_make_leaf_checked_kernel_isolated
    (va p4 p3 p2 pfn : Int) (w x : Bool)
    (hcan : x64_va_is_canonical va = true) (hpfn : pfn ≤ X64_PFN_MAX) :
    x64_kernel_mapping_isolated va p4 p3 p2 (x64_make_leaf_checked pfn w x false) = true := by
  by_cases hwx : w = true ∧ x = true
  · rcases hwx with ⟨hw, hx⟩; subst hw; subst hx
    rw [keel_x64_make_leaf_checked_rejects_wx pfn false]
    dsimp only [x64_kernel_mapping_isolated]
    have hnu : x64_walk_effective_user p4 p3 p2 0 = false :=
      (keel_x64_walk_absent_leaf_denies_all X64Cpl.Ring3 p4 p3 p2 0 false false (by decide)).1
    have hwx0 : x64_walk_is_wx_safe p4 p3 p2 0 = true :=
      keel_x64_walk_wx_from_leaf p4 p3 p2 0 (by decide)
    simp [hcan, hnu, hwx0]
  · rw [keel_x64_make_leaf_checked_eq_raw pfn w x false hwx]
    exact keel_x64_kernel_leaf_isolated va p4 p3 p2 pfn w x hcan hpfn hwx

-- Exact PFN recovery on `x64_make_leaf_checked` whenever `¬ (w ∧ x)` and `0 ≤ pfn ≤ X64_PFN_MAX`!
theorem keel_x64_make_leaf_checked_pfn_roundtrip (pfn : Int) (w x u : Bool)
    (hlo : 0 ≤ pfn) (hpfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (w ∧ x)) :
    x64_raw_pfn (x64_make_leaf_checked pfn w x u) = pfn := by
  rw [keel_x64_make_leaf_checked_eq_raw pfn w x u hwx]
  have h5 := (keel_x64_make_leaf_passes_wx_check pfn w x u hpfn hwx).2
  rw [h5]
  dsimp only [X64_PFN_MAX] at hpfn ⊢
  exact keel_tautBand_mask_identity pfn 40 (by omega) hlo (by omega)

-- OOP `X64Pte.leaf` exact field & W^X invariants!
theorem keel_x64_pte_leaf_fields_exact (ppn : Int) (w x u : Bool) :
    let pte := X64Pte_leaf ppn w x u
    pte.present = 1 ∧ pte.pfn = ppn ∧
    pte.writable = (if w then 1 else 0) ∧
    pte.user = (if u then 1 else 0) ∧
    pte.nx = (if x then 0 else 1) ∧
    (¬ (w = true ∧ x = true) → pte.writable = 0 ∨ pte.nx = 1) := by
  cases w <;> cases x <;> cases u <;> simp [X64Pte_leaf]

-- OOP `X64Cr3.from_root` exact field & PCID/PFN bounds!
theorem keel_x64_cr3_from_root_fields_exact (root_pml4 pcid : Int) :
    let cr3 := X64Cr3_from_root root_pml4 pcid
    cr3.rsv = 0 ∧
    0 ≤ cr3.pcid ∧ cr3.pcid ≤ 4095 ∧
    0 ≤ cr3.pfn ∧ cr3.pfn ≤ X64_PFN_MAX := by
  dsimp only [X64Cr3_from_root, X64_PFN_MAX]
  have h1 := x64p_band_nonneg_le pcid 4095 (by omega)
  have h2 := x64p_band_nonneg_le (tautUshr root_pml4 12) 1099511627775 (by omega)
  exact ⟨rfl, h1.1, h1.2, h2.1, h2.2⟩

-- Fail-closed `x64_idt_make_gate_lo_checked`: rejects out-of-range IST, DPL, null CS, non-Ring0 CS, and non-canonical RIP!
theorem keel_x64_idt_checked_rejects_ist (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (hist : ist > 7) :
    x64_idt_make_gate_lo_checked handler cs_sel ist dpl is_trap = 0 := by
  dsimp only [x64_idt_make_gate_lo_checked]; simp [hist]

theorem keel_x64_idt_checked_rejects_dpl (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (hdpl : dpl > 3) :
    x64_idt_make_gate_lo_checked handler cs_sel ist dpl is_trap = 0 := by
  dsimp only [x64_idt_make_gate_lo_checked]; simp [hdpl]

theorem keel_x64_idt_checked_rejects_null_cs (handler ist dpl : Int) (is_trap : Bool) :
    x64_idt_make_gate_lo_checked handler 0 ist dpl is_trap = 0 := by
  dsimp only [x64_idt_make_gate_lo_checked]; simp

theorem keel_x64_idt_checked_rejects_non_ring0_cs (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (hrpl : tautBand cs_sel 3 ≠ 0) :
    x64_idt_make_gate_lo_checked handler cs_sel ist dpl is_trap = 0 := by
  dsimp only [x64_idt_make_gate_lo_checked]; simp [hrpl]

theorem keel_x64_idt_checked_rejects_noncanonical (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (hnc : x64_va_is_canonical handler = false) :
    x64_idt_make_gate_lo_checked handler cs_sel ist dpl is_trap = 0 := by
  dsimp only [x64_idt_make_gate_lo_checked]; simp [hnc]

-- On valid inputs, `x64_idt_make_gate_lo_checked` equals `x64_idt_make_gate_lo` identically!
theorem keel_x64_idt_checked_eq_unchecked (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (hist : ist ≤ 7) (hdpl : dpl ≤ 3) (hcs : cs_sel ≠ 0) (hr0 : tautBand cs_sel 3 = 0)
    (hcan : x64_va_is_canonical handler = true) :
    x64_idt_make_gate_lo_checked handler cs_sel ist dpl is_trap =
      x64_idt_make_gate_lo handler cs_sel ist dpl is_trap := by
  dsimp only [x64_idt_make_gate_lo_checked, x64_idt_make_gate_lo]
  have hnot : ¬ (((((ist > 7) ∨ (dpl > 3)) ∨ (cs_sel = 0)) ∨ (tautBand cs_sel 3 ≠ 0)) ∨
      ¬ (x64_va_is_canonical handler = true)) := by
    rintro ((((h1 | h2) | h3) | h4) | h5)
    · omega
    · omega
    · exact hcs h3
    · exact h4 hr0
    · exact h5 hcan
  simp only [hnot, ite_false]
  rfl

-- Page-Table Unmapping Isolation: clearing leaf PTE to `0` blocks ALL CPL read/write/exec AND clears effective permissions!
theorem keel_x64_unmap_zero_leaf_denies_all_rings (cpl : X64Cpl) (p4 p3 p2 : Int) (is_w is_x : Bool) :
    x64_walk_effective_user p4 p3 p2 0 = false ∧
    x64_walk_effective_writable p4 p3 p2 0 = false ∧
    x64_walk_effective_exec p4 p3 p2 0 = false ∧
    x64_ring3_access_allowed cpl p4 p3 p2 0 is_w is_x = false :=
  keel_x64_walk_absent_leaf_denies_all cpl p4 p3 p2 0 is_w is_x (by decide)

-- Page-Table Unmapping Isolation: clearing PML4 entry to `0` unmaps the ENTIRE 512 GiB subtree for ALL rings!
theorem keel_x64_unmap_zero_pml4_denies_entire_subtree (cpl : X64Cpl) (p3 p2 p1 : Int) (is_w is_x : Bool) :
    x64_walk_effective_user 0 p3 p2 p1 = false ∧
    x64_walk_effective_writable 0 p3 p2 p1 = false ∧
    x64_walk_effective_exec 0 p3 p2 p1 = false ∧
    x64_ring3_access_allowed cpl 0 p3 p2 p1 is_w is_x = false :=
  keel_x64_walk_absent_pml4_denies_all cpl 0 p3 p2 p1 is_w is_x (by decide)

-- Unmapping a previously valid Ring-3 page strictly revokes ALL Ring-3 access (read, write, exec)!
theorem keel_x64_unmap_revokes_ring3_access (p4 p3 p2 : Int) :
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 0 false false = false ∧
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 0 true false = false ∧
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 0 false true = false ∧
    x64_ring3_access_allowed X64Cpl.Ring3 p4 p3 p2 0 true true = false :=
  ⟨(keel_x64_unmap_zero_leaf_denies_all_rings X64Cpl.Ring3 p4 p3 p2 false false).2.2.2,
   (keel_x64_unmap_zero_leaf_denies_all_rings X64Cpl.Ring3 p4 p3 p2 true false).2.2.2,
   (keel_x64_unmap_zero_leaf_denies_all_rings X64Cpl.Ring3 p4 p3 p2 false true).2.2.2,
   (keel_x64_unmap_zero_leaf_denies_all_rings X64Cpl.Ring3 p4 p3 p2 true true).2.2.2⟩



