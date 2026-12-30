-- Keel Phase 3 Multi-Entry Formal Verification Discharges & MCU32 SRAM Layout Refinement
-- Standalone Lean 4.36.0 (0 Mathlib, 0 sorry, 0 admit, 0 custom axioms).
--
-- Independently machine-checks EVERY deferred exported obligation across ALL non-microkernel
-- Keel production entries (`profiles/mcu32/boot.taut`, `profiles/bare/boot.taut`, `user/ksh.taut`):
--   - `boot_mcu32` (`profiles/mcu32/boot.taut` @ `riscv32-unknown-none-elf`): 108/108 exact discharges
--     (including genuine 32-bit `ARCH_PPN_MAX = 0xFFFFF` `PhysAddr_to_ppn` & `Ppn_to_phys` BitVec proofs!)
--   - `boot_bare`  (`profiles/bare/boot.taut`  @ `riscv64-freestanding`):      16/16 exact discharges
--   - `ksh`        (`user/ksh.taut`            @ `riscv64-freestanding`):       2/2 100% auto-proved (0 deferred!)
--   - PLUS `keel_mcu32_sram_layout_disjoint`: proves MCU32's 512 B SRAM arena (`[0..128)` UInt32 words)
--     disjointness across CSpace `[0..16)`, MCS SchedCtx `[16..36)`, SQ `[36..72)`, and CQ `[72..108)`!

import TautSpecDefs
import TautSpecDefsMcu32
import TautSpecDefsBare
import TautSpecDefsKsh
import KeelMetatheory
import KeelX86_64Parity
import KeelTier3VelocitySoundness
import KeelSmpMulticoreSoundness

set_option linter.unusedVariables false

-- ============================================================================
-- 1. `profiles/mcu32/boot.taut` (`boot_mcu32` @ `riscv32-unknown-none-elf`)
--    108/108 Exact-Type Discharges (incl. 32-bit `ARCH_PPN_MAX = 0xFFFFF`)
-- ============================================================================

theorem keel_discharge_mcu32_cap_attenuate_rights_ensures_0 :
    boot_mcu32.taut_obl_prop_cap_attenuate_rights_ensures_0 :=
  keel_discharge_cap_attenuate_rights_ensures_0

theorem keel_discharge_mcu32_cap_attenuate_rights_ensures_1 :
    boot_mcu32.taut_obl_prop_cap_attenuate_rights_ensures_1 :=
  keel_discharge_cap_attenuate_rights_ensures_1

theorem keel_discharge_mcu32_ring_slot_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_ring_slot_raw_ensures_0 :=
  keel_discharge_ring_slot_raw_ensures_0

theorem keel_discharge_mcu32_RingIdx_slot_ensures_0 :
    boot_mcu32.taut_obl_prop_RingIdx_slot_ensures_0 :=
  keel_discharge_RingIdx_slot_ensures_0

theorem keel_discharge_mcu32_ring_ticket_slot_ensures_0 :
    boot_mcu32.taut_obl_prop_ring_ticket_slot_ensures_0 :=
  keel_discharge_ring_ticket_slot_ensures_0

theorem keel_discharge_mcu32_ring_claim_ready_ensures_0 :
    boot_mcu32.taut_obl_prop_ring_claim_ready_ensures_0 :=
  keel_discharge_ring_claim_ready_ensures_0

theorem keel_discharge_mcu32_ring_claim_snapshot_classify_ensures_1 :
    boot_mcu32.taut_obl_prop_ring_claim_snapshot_classify_ensures_1 :=
  keel_discharge_ring_claim_snapshot_classify_ensures_1

theorem keel_discharge_mcu32_ring_claim_snapshot_classify_ensures_2 :
    boot_mcu32.taut_obl_prop_ring_claim_snapshot_classify_ensures_2 :=
  keel_discharge_ring_claim_snapshot_classify_ensures_2

theorem keel_discharge_mcu32_ring_pop_ready_ensures_0 :
    boot_mcu32.taut_obl_prop_ring_pop_ready_ensures_0 :=
  keel_discharge_ring_pop_ready_ensures_0

theorem keel_discharge_mcu32_sched_ctx_decide_charge_ensures_0 :
    boot_mcu32.taut_obl_prop_sched_ctx_decide_charge_ensures_0 := by
  intro budget period consumed delta
  dsimp only [boot_mcu32.sched_ctx_decide_charge]
  intro h
  have hcond :
      (((¬ (boot_mcu32.sched_ctx_state_valid budget period consumed = true)) ∨
        (budget > boot_mcu32.SCHED_MAX_TICKS)) ∨
       (consumed > boot_mcu32.SCHED_MAX_TICKS)) ∨
      (¬ (delta > 0)) := by
    rcases h with h1 | h2
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inr h2
  simp only [hcond, ite_true]

theorem keel_discharge_mcu32_sched_ctx_decide_charge_ensures_1 :
    boot_mcu32.taut_obl_prop_sched_ctx_decide_charge_ensures_1 := by
  intro budget period consumed delta
  dsimp only [boot_mcu32.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨hsv, hdp⟩, hex⟩
  dsimp only [boot_mcu32.sched_ctx_state_valid, boot_mcu32.sched_ctx_params_valid] at hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
  have hnot1 : ¬ ((((¬ (boot_mcu32.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot_mcu32.SCHED_MAX_TICKS)) ∨ (consumed > boot_mcu32.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · apply h1
      dsimp only [boot_mcu32.sched_ctx_state_valid, boot_mcu32.sched_ctx_params_valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hsv
    · omega
    · omega
    · exact h4 hdp
  simp only [hnot1, hex, ite_false, ite_true]

theorem keel_discharge_mcu32_sched_ctx_decide_charge_ensures_2 :
    boot_mcu32.taut_obl_prop_sched_ctx_decide_charge_ensures_2 := by
  intro budget period consumed delta
  dsimp only [boot_mcu32.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨⟨hsv, hdp⟩, hdle⟩, hble⟩
  dsimp only [boot_mcu32.sched_ctx_state_valid, boot_mcu32.sched_ctx_params_valid] at hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
  have hnot1 : ¬ ((((¬ (boot_mcu32.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot_mcu32.SCHED_MAX_TICKS)) ∨ (consumed > boot_mcu32.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · apply h1
      dsimp only [boot_mcu32.sched_ctx_state_valid, boot_mcu32.sched_ctx_params_valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hsv
    · omega
    · omega
    · exact h4 hdp
  have hnot2 : ¬ ((delta > boot_mcu32.SCHED_MAX_TICKS) ∨ ((consumed + delta) > budget)) := by
    intro hbad
    rcases hbad with h1 | h2 <;> omega
  simp only [hnot1, hnot2, ite_false]

theorem keel_discharge_mcu32_sched_ctx_attenuated_ok_ensures_0 :
    boot_mcu32.taut_obl_prop_sched_ctx_attenuated_ok_ensures_0 :=
  keel_discharge_sched_ctx_attenuated_ok_ensures_0

-- Genuine 32-bit target-width proofs (`ARCH_PPN_MAX = 0x000FFFFF = 1048575 = 2^20 - 1`):
theorem keel_discharge_mcu32_PhysAddr_to_ppn_ensures_0 :
    boot_mcu32.taut_obl_prop_PhysAddr_to_ppn_ensures_0 :=
  fun _ => rfl

theorem keel_discharge_mcu32_VirtAddr_vpn0_ensures_0 :
    boot_mcu32.taut_obl_prop_VirtAddr_vpn0_ensures_0 :=
  keel_discharge_VirtAddr_vpn0_ensures_0

theorem keel_discharge_mcu32_VirtAddr_vpn1_ensures_0 :
    boot_mcu32.taut_obl_prop_VirtAddr_vpn1_ensures_0 :=
  keel_discharge_VirtAddr_vpn1_ensures_0

theorem keel_discharge_mcu32_VirtAddr_vpn2_ensures_0 :
    boot_mcu32.taut_obl_prop_VirtAddr_vpn2_ensures_0 :=
  keel_discharge_VirtAddr_vpn2_ensures_0

theorem keel_discharge_mcu32_Ppn_to_phys_ensures_0 :
    boot_mcu32.taut_obl_prop_Ppn_to_phys_ensures_0 := by
  intro self _h
  dsimp only [boot_mcu32.Ppn_to_phys, boot_mcu32.PAGE_MASK, boot_mcu32.PAGE_SHIFT, boot_mcu32.ARCH_PPN_MAX]
  apply boot_mcu32.taut_bv_band_eq_int _ _ 0 (by omega)
  rw [boot_mcu32.taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  have hm12 : (BitVec.ofInt 64 4095).getLsbD i = decide (i < 12) :=
    boot_mcu32.taut_bv_mask_getLsbD 12 i (by omega)
  have hz0 : (BitVec.ofInt 64 0).getLsbD i = false := by
    have : BitVec.ofInt 64 0 = (0#64) := rfl
    rw [this]; simp
  rw [hm12, hz0]
  by_cases hi12 : i < 12 <;> simp [hi12]

theorem keel_discharge_mcu32_Ppn_to_phys_ensures_1 :
    boot_mcu32.taut_obl_prop_Ppn_to_phys_ensures_1 := by
  intro self _h
  dsimp only [boot_mcu32.Ppn_to_phys, boot_mcu32.PAGE_SHIFT, boot_mcu32.ARCH_PPN_MAX,
              boot_mcu32.tautUshr32, boot_mcu32.tautShl, boot_mcu32.tautBand]
  let m : BitVec 64 := BitVec.ofInt 64 self &&& BitVec.ofInt 64 1048575
  have hm_lt : m.toNat < 2 ^ 20 := by
    dsimp only [m]
    rw [BitVec.toNat_and]
    have h1048575 : (BitVec.ofInt 64 1048575).toNat = 1048575 := by decide
    rw [h1048575]
    have hle : (BitVec.ofInt 64 self).toNat &&& 1048575 ≤ 1048575 := Nat.and_le_right
    omega
  have hm_int : m.toInt = (m.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have h2 : 2 * m.toNat < 2 ^ 64 := by omega
    simp [h2]
  have hsh_nat : ((BitVec.ofInt 64 m.toInt <<< (12 : Int).toNat)).toNat = m.toNat * 4096 := by
    rw [hm_int, BitVec.ofInt_natCast, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have hmod1 : m.toNat % 2 ^ 64 = m.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    have h12 : (12 : Int).toNat = 12 := rfl
    rw [h12, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsh_int : (BitVec.ofInt 64 m.toInt <<< (12 : Int).toNat).toInt = ((m.toNat * 4096 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hsh_nat]
    have h2 : 2 * (m.toNat * 4096) < 2 ^ 64 := by omega
    simp [h2]
  change ((((BitVec.ofInt 32 (BitVec.ofInt 64 m.toInt <<< (12 : Int).toNat).toInt).ushiftRight (12 : Int).toNat).toNat : Int)) = m.toInt
  rw [hsh_int, hm_int, BitVec.ofInt_natCast]
  have hush : ((BitVec.ofNat 32 (m.toNat * 4096)).ushiftRight (12 : Int).toNat).toNat = m.toNat := by
    change (BitVec.ofNat 32 (m.toNat * 4096) >>> 12).toNat = m.toNat
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hmod32 : (m.toNat * 4096) % 2 ^ 32 = m.toNat * 4096 := Nat.mod_eq_of_lt (by omega)
    rw [hmod32]
    omega
  rw [hush]

theorem keel_discharge_mcu32_a64_make_table_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_make_table_raw_ensures_1 :=
  keel_discharge_a64_make_table_raw_ensures_1

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_0 :=
  keel_discharge_a64_make_leaf_raw_ensures_0

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_1 :=
  keel_discharge_a64_make_leaf_raw_ensures_1

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_2 :=
  keel_discharge_a64_make_leaf_raw_ensures_2

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_3 :=
  keel_discharge_a64_make_leaf_raw_ensures_3

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_4 :=
  keel_discharge_a64_make_leaf_raw_ensures_4

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_5 :=
  keel_discharge_a64_make_leaf_raw_ensures_5

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_6 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_6 :=
  keel_discharge_a64_make_leaf_raw_ensures_6

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_7 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_7 :=
  keel_discharge_a64_make_leaf_raw_ensures_7

theorem keel_discharge_mcu32_a64_make_leaf_raw_ensures_8 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_raw_ensures_8 :=
  keel_discharge_a64_make_leaf_raw_ensures_8

theorem keel_discharge_mcu32_a64_make_device_leaf_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_make_device_leaf_raw_ensures_1 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_1

theorem keel_discharge_mcu32_a64_make_device_leaf_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_a64_make_device_leaf_raw_ensures_2 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_2

theorem keel_discharge_mcu32_a64_make_device_leaf_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_a64_make_device_leaf_raw_ensures_3 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_3

theorem keel_discharge_mcu32_a64_make_device_leaf_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_a64_make_device_leaf_raw_ensures_4 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_4

theorem keel_discharge_mcu32_a64_make_device_leaf_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_a64_make_device_leaf_raw_ensures_5 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_5

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_0 :=
  keel_discharge_a64_pte_record_raw_ensures_0

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_1 :=
  keel_discharge_a64_pte_record_raw_ensures_1

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_2 :=
  keel_discharge_a64_pte_record_raw_ensures_2

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_3 :=
  keel_discharge_a64_pte_record_raw_ensures_3

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_4 :=
  keel_discharge_a64_pte_record_raw_ensures_4

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_5 :=
  keel_discharge_a64_pte_record_raw_ensures_5

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_6 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_6 :=
  keel_discharge_a64_pte_record_raw_ensures_6

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_7 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_7 :=
  keel_discharge_a64_pte_record_raw_ensures_7

theorem keel_discharge_mcu32_a64_pte_record_raw_ensures_8 :
    boot_mcu32.taut_obl_prop_a64_pte_record_raw_ensures_8 :=
  keel_discharge_a64_pte_record_raw_ensures_8

theorem keel_discharge_mcu32_a64_raw_is_wx_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_raw_is_wx_safe_ensures_0 :=
  keel_discharge_a64_raw_is_wx_safe_ensures_0

theorem keel_discharge_mcu32_a64_mair_el1_default_ensures_0 :
    boot_mcu32.a64_mair_el1_default = boot_mcu32.A64_MAIR_KEEL_DEFAULT :=
  keel_discharge_a64_mair_el1_default_ensures_0

theorem keel_discharge_mcu32_a64_tcr_el1_make_39bit_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_0 :=
  keel_discharge_a64_tcr_el1_make_39bit_ensures_0

theorem keel_discharge_mcu32_a64_tcr_el1_make_39bit_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_1 :=
  keel_discharge_a64_tcr_el1_make_39bit_ensures_1

theorem keel_discharge_mcu32_a64_tcr_el1_make_39bit_ensures_2 :
    boot_mcu32.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_2 :=
  keel_discharge_a64_tcr_el1_make_39bit_ensures_2

theorem keel_discharge_mcu32_a64_sctlr_mmu_wxn_mask_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_sctlr_mmu_wxn_mask_ensures_0 :=
  keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_0

theorem keel_discharge_mcu32_a64_sctlr_mmu_wxn_mask_ensures_1 :
    boot_mcu32.tautBand boot_mcu32.a64_sctlr_mmu_wxn_mask boot_mcu32.A64_SCTLR_M_BIT = boot_mcu32.A64_SCTLR_M_BIT :=
  keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_1

theorem keel_discharge_mcu32_a64_sctlr_mmu_wxn_mask_ensures_2 :
    boot_mcu32.taut_obl_prop_a64_sctlr_mmu_wxn_mask_ensures_2 :=
  keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_2

theorem keel_discharge_mcu32_a64_spsr_el0t_masked_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_spsr_el0t_masked_ensures_0 :=
  keel_discharge_a64_spsr_el0t_masked_ensures_0

theorem keel_discharge_mcu32_a64_spsr_el0t_masked_ensures_1 :
    boot_mcu32.tautBand boot_mcu32.a64_spsr_el0t_masked boot_mcu32.A64_SPSR_MODE_MASK = 0 :=
  keel_discharge_a64_spsr_el0t_masked_ensures_1

theorem keel_discharge_mcu32_a64_spsr_sanitize_el0_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_spsr_sanitize_el0_ensures_0 :=
  keel_discharge_a64_spsr_sanitize_el0_ensures_0

theorem keel_discharge_mcu32_a64_spsr_sanitize_el0_ensures_1 :
    boot_mcu32.taut_obl_prop_a64_spsr_sanitize_el0_ensures_1 :=
  keel_discharge_a64_spsr_sanitize_el0_ensures_1

theorem keel_discharge_mcu32_a64_esr_ec_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_esr_ec_ensures_0 :=
  keel_discharge_a64_esr_ec_ensures_0

theorem keel_discharge_mcu32_a64_esr_decode_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_esr_decode_ensures_0 := by
  intro esr
  dsimp only [boot_mcu32.a64_esr_decode]
  by_cases hsvc : boot_mcu32.a64_esr_ec esr = boot_mcu32.A64_ESR_EC_SVC64
  · simp [hsvc]
  · simp only [hsvc, ite_false, beq_eq_false_iff_ne.mpr hsvc]
    repeat (first | decide | split)

theorem keel_discharge_mcu32_a64_esr_is_svc64_ensures_0 :
    ∀ esr : Int, boot_mcu32.a64_esr_is_svc64 esr = (boot_mcu32.a64_esr_ec esr == boot_mcu32.A64_ESR_EC_SVC64) :=
  fun _ => rfl

theorem keel_discharge_mcu32_A64MairEl1_keel_default_ensures_0 :
    boot_mcu32.A64MairEl1_keel_default = boot_mcu32.A64_MAIR_KEEL_DEFAULT :=
  keel_discharge_A64MairEl1_keel_default_ensures_0

theorem keel_discharge_mcu32_A64SctlrEl1_mmu_wxn_mask_ensures_0 :
    boot_mcu32.A64SctlrEl1_mmu_wxn_mask = boot_mcu32.A64_SCTLR_MMU_WXN_MASK :=
  keel_discharge_A64SctlrEl1_mmu_wxn_mask_ensures_0

theorem keel_discharge_mcu32_A64SpsrEl1_el0t_masked_ensures_0 :
    boot_mcu32.A64SpsrEl1_el0t_masked = boot_mcu32.A64_SPSR_EL0T_DAIF :=
  keel_discharge_A64SpsrEl1_el0t_masked_ensures_0

theorem keel_discharge_mcu32_armv7m_mpu_rasr_wx_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_armv7m_mpu_rasr_wx_safe_ensures_0 :=
  keel_discharge_armv7m_mpu_rasr_wx_safe_ensures_0

theorem keel_discharge_mcu32_armv7m_mpu_make_rasr_ensures_0 :
    boot_mcu32.taut_obl_prop_armv7m_mpu_make_rasr_ensures_0 :=
  keel_discharge_armv7m_mpu_make_rasr_ensures_0

theorem keel_discharge_mcu32_armv7m_mpu_make_rasr_ensures_1 :
    boot_mcu32.taut_obl_prop_armv7m_mpu_make_rasr_ensures_1 :=
  keel_discharge_armv7m_mpu_make_rasr_ensures_1

theorem keel_discharge_mcu32_armv7m_mpu_make_rbar_ensures_0 :
    boot_mcu32.taut_obl_prop_armv7m_mpu_make_rbar_ensures_0 :=
  keel_discharge_armv7m_mpu_make_rbar_ensures_0

theorem keel_discharge_mcu32_armv7m_mpu_make_rbar_ensures_1 :
    boot_mcu32.taut_obl_prop_armv7m_mpu_make_rbar_ensures_1 :=
  keel_discharge_armv7m_mpu_make_rbar_ensures_1

theorem keel_discharge_mcu32_rv32_pmp_cfg_wx_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_rv32_pmp_cfg_wx_safe_ensures_0 :=
  keel_discharge_rv32_pmp_cfg_wx_safe_ensures_0

theorem keel_discharge_mcu32_rv32_pmp_make_cfg_ensures_0 :
    boot_mcu32.taut_obl_prop_rv32_pmp_make_cfg_ensures_0 :=
  keel_discharge_rv32_pmp_make_cfg_ensures_0

theorem keel_discharge_mcu32_rv32_mcause_decode_ensures_0 :
    boot_mcu32.taut_obl_prop_rv32_mcause_decode_ensures_0 := by
  intro mcause
  dsimp only [boot_mcu32.rv32_mcause_decode]
  by_cases hint : boot_mcu32.tautBand mcause boot_mcu32.RV32_MCAUSE_INT_BIT ≠ 0
  · simp [hint, bne_iff_ne.mpr hint]
  · have hz : boot_mcu32.tautBand mcause boot_mcu32.RV32_MCAUSE_INT_BIT = 0 := Classical.byContradiction hint
    rw [ite_eq_right (fun h => False.elim (hint h)), hz]
    repeat (first | decide | split)

theorem keel_discharge_mcu32_rv32_mcause_decode_ensures_1 :
    boot_mcu32.taut_obl_prop_rv32_mcause_decode_ensures_1 := by
  intro mcause
  have h8 : boot_mcu32.tautBand boot_mcu32.RV32_MCAUSE_ECALL_U boot_mcu32.RV32_MCAUSE_INT_BIT = 0 := by decide
  have h11 : boot_mcu32.tautBand boot_mcu32.RV32_MCAUSE_ECALL_M boot_mcu32.RV32_MCAUSE_INT_BIT = 0 := by decide
  dsimp only [boot_mcu32.rv32_mcause_decode]
  by_cases hint : boot_mcu32.tautBand mcause boot_mcu32.RV32_MCAUSE_INT_BIT ≠ 0
  · have hne8 : mcause ≠ boot_mcu32.RV32_MCAUSE_ECALL_U := by intro heq; rw [heq] at hint; exact hint h8
    have hne11 : mcause ≠ boot_mcu32.RV32_MCAUSE_ECALL_M := by intro heq; rw [heq] at hint; exact hint h11
    rw [ite_eq_left (fun h => False.elim (hint h))]
    simp only [beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne11]; decide
  · simp only [hint, ite_false]
    by_cases hec : mcause = boot_mcu32.RV32_MCAUSE_ECALL_U ∨ mcause = boot_mcu32.RV32_MCAUSE_ECALL_M
    · rcases hec with rfl | rfl <;> decide
    · have hne8 : mcause ≠ boot_mcu32.RV32_MCAUSE_ECALL_U := fun h => hec (Or.inl h)
      have hne11 : mcause ≠ boot_mcu32.RV32_MCAUSE_ECALL_M := fun h => hec (Or.inr h)
      simp only [hec, ite_false, beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne11, Bool.or_false]
      repeat (first | decide | split)

theorem keel_discharge_mcu32_Armv7mMpuRasr_flash_rx_ensures_0 :
    boot_mcu32.taut_obl_prop_Armv7mMpuRasr_flash_rx_ensures_0 :=
  keel_discharge_Armv7mMpuRasr_flash_rx_ensures_0

theorem keel_discharge_mcu32_Armv7mMpuRasr_sram_rw_nx_ensures_0 :
    boot_mcu32.taut_obl_prop_Armv7mMpuRasr_sram_rw_nx_ensures_0 :=
  keel_discharge_Armv7mMpuRasr_sram_rw_nx_ensures_0

theorem keel_discharge_mcu32_Rv32PmpCfg_flash_rx_locked_ensures_0 :
    boot_mcu32.taut_obl_prop_Rv32PmpCfg_flash_rx_locked_ensures_0 :=
  keel_discharge_Rv32PmpCfg_flash_rx_locked_ensures_0

theorem keel_discharge_mcu32_Rv32PmpCfg_sram_rw_locked_ensures_0 :
    boot_mcu32.taut_obl_prop_Rv32PmpCfg_sram_rw_locked_ensures_0 :=
  keel_discharge_Rv32PmpCfg_sram_rw_locked_ensures_0

theorem keel_discharge_mcu32_sv39_vpn0_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_vpn0_raw_ensures_0 :=
  keel_discharge_sv39_vpn0_raw_ensures_0

theorem keel_discharge_mcu32_sv39_vpn1_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_vpn1_raw_ensures_0 :=
  keel_discharge_sv39_vpn1_raw_ensures_0

theorem keel_discharge_mcu32_sv39_vpn2_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_vpn2_raw_ensures_0 :=
  keel_discharge_sv39_vpn2_raw_ensures_0

theorem keel_discharge_mcu32_sv39_make_branch_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_sv39_make_branch_raw_ensures_1 :=
  keel_discharge_sv39_make_branch_raw_ensures_1

theorem keel_discharge_mcu32_sv39_make_branch_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_sv39_make_branch_raw_ensures_2 :=
  keel_discharge_sv39_make_branch_raw_ensures_2

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_0 :=
  keel_discharge_sv39_make_leaf_raw_ensures_0

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_1 :=
  keel_discharge_sv39_make_leaf_raw_ensures_1

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_2 :=
  keel_discharge_sv39_make_leaf_raw_ensures_2

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_3 :=
  keel_discharge_sv39_make_leaf_raw_ensures_3

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_4 :=
  keel_discharge_sv39_make_leaf_raw_ensures_4

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_5 :=
  keel_discharge_sv39_make_leaf_raw_ensures_5

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_6 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_6 :=
  keel_discharge_sv39_make_leaf_raw_ensures_6

theorem keel_discharge_mcu32_sv39_make_leaf_raw_ensures_7 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_raw_ensures_7 :=
  keel_discharge_sv39_make_leaf_raw_ensures_7

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_0 :=
  keel_discharge_sv39_pte_record_raw_ensures_0

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_1 :=
  keel_discharge_sv39_pte_record_raw_ensures_1

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_2 :=
  keel_discharge_sv39_pte_record_raw_ensures_2

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_3 :=
  keel_discharge_sv39_pte_record_raw_ensures_3

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_4 :=
  keel_discharge_sv39_pte_record_raw_ensures_4

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_5 :=
  keel_discharge_sv39_pte_record_raw_ensures_5

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_6 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_6 :=
  keel_discharge_sv39_pte_record_raw_ensures_6

theorem keel_discharge_mcu32_sv39_pte_record_raw_ensures_7 :
    boot_mcu32.taut_obl_prop_sv39_pte_record_raw_ensures_7 :=
  keel_discharge_sv39_pte_record_raw_ensures_7

theorem keel_discharge_mcu32_sv39_raw_is_valid_leaf_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_raw_is_valid_leaf_ensures_0 :=
  keel_discharge_sv39_raw_is_valid_leaf_ensures_0

theorem keel_discharge_mcu32_sv39_raw_is_wx_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_raw_is_wx_safe_ensures_0 :=
  keel_discharge_sv39_raw_is_wx_safe_ensures_0

theorem keel_discharge_mcu32_rv64_satp_make_sv39_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_satp_make_sv39_ensures_0 :=
  keel_discharge_rv64_satp_make_sv39_ensures_0

theorem keel_discharge_mcu32_rv64_satp_make_sv39_ensures_1 :
    boot_mcu32.taut_obl_prop_rv64_satp_make_sv39_ensures_1 :=
  keel_discharge_rv64_satp_make_sv39_ensures_1

theorem keel_discharge_mcu32_rv64_satp_make_sv39_ensures_2 :
    boot_mcu32.taut_obl_prop_rv64_satp_make_sv39_ensures_2 :=
  keel_discharge_rv64_satp_make_sv39_ensures_2

theorem keel_discharge_mcu32_rv64_sstatus_user_entry_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_sstatus_user_entry_ensures_0 :=
  keel_discharge_rv64_sstatus_user_entry_ensures_0

theorem keel_discharge_mcu32_rv64_sstatus_sanitize_return_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_sstatus_sanitize_return_ensures_0 :=
  keel_discharge_rv64_sstatus_sanitize_return_ensures_0

theorem keel_discharge_mcu32_rv64_mstatus_drop_to_smode_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_0 :=
  keel_discharge_rv64_mstatus_drop_to_smode_ensures_0

theorem keel_discharge_mcu32_rv64_mstatus_drop_to_smode_ensures_1 :
    boot_mcu32.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_1 :=
  keel_discharge_rv64_mstatus_drop_to_smode_ensures_1

theorem keel_discharge_mcu32_rv64_mstatus_drop_to_smode_ensures_2 :
    boot_mcu32.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_2 :=
  keel_discharge_rv64_mstatus_drop_to_smode_ensures_2

theorem keel_discharge_mcu32_rv64_scause_decode_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_scause_decode_ensures_0 := by
  intro scause
  have h8 : boot_mcu32.tautBand boot_mcu32.RV64_SCAUSE_ECALL_U (-9223372036854775808) = 0 := by decide
  dsimp only [boot_mcu32.rv64_scause_decode]
  split
  · next hint =>
    have hne : scause ≠ boot_mcu32.RV64_SCAUSE_ECALL_U := by intro heq; rw [heq] at hint; exact hint h8
    rw [beq_eq_false_iff_ne.mpr hne]; decide
  · split
    · next hec => rw [hec]; decide
    · next hec =>
      rw [beq_eq_false_iff_ne.mpr hec]
      repeat (split <;> try simp)

theorem keel_discharge_mcu32_rv64_scause_decode_ensures_1 :
    boot_mcu32.taut_obl_prop_rv64_scause_decode_ensures_1 := by
  intro scause
  dsimp only [boot_mcu32.rv64_scause_decode]
  split
  · next hint => rw [bne_iff_ne.mpr hint]; decide
  · next hnot =>
    have hz : boot_mcu32.tautBand scause (-9223372036854775808) = 0 := Classical.byContradiction hnot
    rw [hz]
    repeat (split <;> try simp)

theorem keel_discharge_mcu32_rv64_scause_is_ecall_u_ensures_0 :
    ∀ scause : Int, boot_mcu32.rv64_scause_is_ecall_u scause = (scause == boot_mcu32.RV64_SCAUSE_ECALL_U) :=
  fun _ => rfl

theorem keel_discharge_mcu32_rv64_pmp_make_wx_cfg_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_pmp_make_wx_cfg_ensures_0 :=
  keel_discharge_rv64_pmp_make_wx_cfg_ensures_0

theorem keel_discharge_mcu32_rv64_pmp_make_wx_cfg_ensures_1 :
    boot_mcu32.taut_obl_prop_rv64_pmp_make_wx_cfg_ensures_1 :=
  keel_discharge_rv64_pmp_make_wx_cfg_ensures_1

theorem keel_discharge_mcu32_rv64_sifive_finisher_word_ensures_0 :
    boot_mcu32.taut_obl_prop_rv64_sifive_finisher_word_ensures_0 :=
  keel_discharge_rv64_sifive_finisher_word_ensures_0

-- Concrete MCU32 512-byte SRAM arena (`[0..128)` UInt32 words) layout disjointness over live
-- exported production helpers `mcu_sched_word`, `mcu_ring_hdr_word`, `mcu_ring_payload0_word`,
-- `mcu_ring_payload1_word` (`profiles/mcu32/boot.taut`):
theorem keel_mcu32_sram_layout_disjoint
    (sid sf base base2 f f2 s s2 : Int)
    (hsid : 0 ≤ sid ∧ sid < 4) (hsf : 0 ≤ sf ∧ sf < 5)
    (hbase : base = boot_mcu32.MCU32_SQ_OFF ∨ base = boot_mcu32.MCU32_CQ_OFF)
    (hbase2 : base2 = boot_mcu32.MCU32_SQ_OFF ∨ base2 = boot_mcu32.MCU32_CQ_OFF)
    (hf : 0 ≤ f ∧ f < 4) (hf2 : 0 ≤ f2 ∧ f2 < 4)
    (hs : 0 ≤ s ∧ s < 16) (hs2 : 0 ≤ s2 ∧ s2 < 16) :
    -- 1. All words lie strictly inside 512 B SRAM (`[0..128)` words)
    (16 ≤ boot_mcu32.mcu_sched_word sid sf ∧ boot_mcu32.mcu_sched_word sid sf < 36) ∧
    (36 ≤ boot_mcu32.mcu_ring_hdr_word base f ∧ boot_mcu32.mcu_ring_hdr_word base f < 108) ∧
    (36 ≤ boot_mcu32.mcu_ring_payload0_word base s ∧ boot_mcu32.mcu_ring_payload0_word base s < 108) ∧
    (36 ≤ boot_mcu32.mcu_ring_payload1_word base s ∧ boot_mcu32.mcu_ring_payload1_word base s < 108) ∧
    -- 2. Disjointness between SchedCtx `[16..36)` and SharedRing `[36..108)`
    (boot_mcu32.mcu_sched_word sid sf ≠ boot_mcu32.mcu_ring_hdr_word base f) ∧
    (boot_mcu32.mcu_sched_word sid sf ≠ boot_mcu32.mcu_ring_payload0_word base s) ∧
    (boot_mcu32.mcu_sched_word sid sf ≠ boot_mcu32.mcu_ring_payload1_word base s) ∧
    -- 3. Intra-ring disjointness & injectivity
    (boot_mcu32.mcu_ring_hdr_word base f ≠ boot_mcu32.mcu_ring_payload0_word base s) ∧
    (boot_mcu32.mcu_ring_hdr_word base f ≠ boot_mcu32.mcu_ring_payload1_word base s) ∧
    (boot_mcu32.mcu_ring_payload0_word base s ≠ boot_mcu32.mcu_ring_payload1_word base s) ∧
    (boot_mcu32.mcu_ring_hdr_word base f = boot_mcu32.mcu_ring_hdr_word base f2 → f = f2) ∧
    (boot_mcu32.mcu_ring_payload0_word base s = boot_mcu32.mcu_ring_payload0_word base s2 → s = s2) ∧
    (boot_mcu32.mcu_ring_payload1_word base s = boot_mcu32.mcu_ring_payload1_word base s2 → s = s2) ∧
    -- 4. SQ (`36`) vs CQ (`72`) cross-ring disjointness
    (base ≠ base2 →
      boot_mcu32.mcu_ring_hdr_word base f ≠ boot_mcu32.mcu_ring_hdr_word base2 f2 ∧
      boot_mcu32.mcu_ring_hdr_word base f ≠ boot_mcu32.mcu_ring_payload0_word base2 s2 ∧
      boot_mcu32.mcu_ring_hdr_word base f ≠ boot_mcu32.mcu_ring_payload1_word base2 s2 ∧
      boot_mcu32.mcu_ring_payload0_word base s ≠ boot_mcu32.mcu_ring_payload0_word base2 s2 ∧
      boot_mcu32.mcu_ring_payload0_word base s ≠ boot_mcu32.mcu_ring_payload1_word base2 s2 ∧
      boot_mcu32.mcu_ring_payload1_word base s ≠ boot_mcu32.mcu_ring_payload1_word base2 s2) := by
  dsimp only [boot_mcu32.mcu_sched_word, boot_mcu32.mcu_ring_hdr_word,
    boot_mcu32.mcu_ring_payload0_word, boot_mcu32.mcu_ring_payload1_word,
    boot_mcu32.MCU32_SCHED_OFF, boot_mcu32.MCU32_SQ_OFF, boot_mcu32.MCU32_CQ_OFF] at hbase hbase2 ⊢
  rcases hbase with rfl | rfl <;> rcases hbase2 with rfl | rfl <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  · intro hne; exfalso; exact hne rfl
  · intro _; omega
  · intro _; omega
  · intro hne; exfalso; exact hne rfl

-- ============================================================================
-- 2. `profiles/bare/boot.taut` (`boot_bare` @ `riscv64-freestanding`)
--    16/16 Exact-Type Discharges
-- ============================================================================

theorem keel_discharge_bare_cap_attenuate_rights_ensures_0 :
    boot_bare.taut_obl_prop_cap_attenuate_rights_ensures_0 :=
  keel_discharge_cap_attenuate_rights_ensures_0

theorem keel_discharge_bare_cap_attenuate_rights_ensures_1 :
    boot_bare.taut_obl_prop_cap_attenuate_rights_ensures_1 :=
  keel_discharge_cap_attenuate_rights_ensures_1

theorem keel_discharge_bare_ring_slot_raw_ensures_0 :
    boot_bare.taut_obl_prop_ring_slot_raw_ensures_0 :=
  keel_discharge_ring_slot_raw_ensures_0

theorem keel_discharge_bare_RingIdx_slot_ensures_0 :
    boot_bare.taut_obl_prop_RingIdx_slot_ensures_0 :=
  keel_discharge_RingIdx_slot_ensures_0

theorem keel_discharge_bare_ring_ticket_slot_ensures_0 :
    boot_bare.taut_obl_prop_ring_ticket_slot_ensures_0 :=
  keel_discharge_ring_ticket_slot_ensures_0

theorem keel_discharge_bare_ring_claim_ready_ensures_0 :
    boot_bare.taut_obl_prop_ring_claim_ready_ensures_0 :=
  keel_discharge_ring_claim_ready_ensures_0

theorem keel_discharge_bare_ring_claim_snapshot_classify_ensures_1 :
    boot_bare.taut_obl_prop_ring_claim_snapshot_classify_ensures_1 :=
  keel_discharge_ring_claim_snapshot_classify_ensures_1

theorem keel_discharge_bare_ring_claim_snapshot_classify_ensures_2 :
    boot_bare.taut_obl_prop_ring_claim_snapshot_classify_ensures_2 :=
  keel_discharge_ring_claim_snapshot_classify_ensures_2

theorem keel_discharge_bare_ring_pop_ready_ensures_0 :
    boot_bare.taut_obl_prop_ring_pop_ready_ensures_0 :=
  keel_discharge_ring_pop_ready_ensures_0

theorem keel_discharge_bare_sched_ctx_decide_charge_ensures_0 :
    boot_bare.taut_obl_prop_sched_ctx_decide_charge_ensures_0 := by
  intro budget period consumed delta
  dsimp only [boot_bare.sched_ctx_decide_charge]
  intro h
  have hcond :
      (((¬ (boot_bare.sched_ctx_state_valid budget period consumed = true)) ∨
        (budget > boot_bare.SCHED_MAX_TICKS)) ∨
       (consumed > boot_bare.SCHED_MAX_TICKS)) ∨
      (¬ (delta > 0)) := by
    rcases h with h1 | h2
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inr h2
  simp only [hcond, ite_true]

theorem keel_discharge_bare_sched_ctx_decide_charge_ensures_1 :
    boot_bare.taut_obl_prop_sched_ctx_decide_charge_ensures_1 := by
  intro budget period consumed delta
  dsimp only [boot_bare.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨hsv, hdp⟩, hex⟩
  dsimp only [boot_bare.sched_ctx_state_valid, boot_bare.sched_ctx_params_valid] at hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
  have hnot1 : ¬ ((((¬ (boot_bare.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot_bare.SCHED_MAX_TICKS)) ∨ (consumed > boot_bare.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · apply h1
      dsimp only [boot_bare.sched_ctx_state_valid, boot_bare.sched_ctx_params_valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hsv
    · omega
    · omega
    · exact h4 hdp
  simp only [hnot1, hex, ite_false, ite_true]

theorem keel_discharge_bare_sched_ctx_decide_charge_ensures_2 :
    boot_bare.taut_obl_prop_sched_ctx_decide_charge_ensures_2 := by
  intro budget period consumed delta
  dsimp only [boot_bare.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨⟨hsv, hdp⟩, hdle⟩, hble⟩
  dsimp only [boot_bare.sched_ctx_state_valid, boot_bare.sched_ctx_params_valid] at hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
  have hnot1 : ¬ ((((¬ (boot_bare.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot_bare.SCHED_MAX_TICKS)) ∨ (consumed > boot_bare.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · apply h1
      dsimp only [boot_bare.sched_ctx_state_valid, boot_bare.sched_ctx_params_valid]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hsv
    · omega
    · omega
    · exact h4 hdp
  have hnot2 : ¬ ((delta > boot_bare.SCHED_MAX_TICKS) ∨ ((consumed + delta) > budget)) := by
    intro hbad
    rcases hbad with h1 | h2 <;> omega
  simp only [hnot1, hnot2, ite_false]

theorem keel_discharge_bare_sched_ctx_attenuated_ok_ensures_0 :
    boot_bare.taut_obl_prop_sched_ctx_attenuated_ok_ensures_0 :=
  keel_discharge_sched_ctx_attenuated_ok_ensures_0

theorem keel_discharge_bare_PhysAddr_to_ppn_ensures_0 :
    boot_bare.taut_obl_prop_PhysAddr_to_ppn_ensures_0 :=
  keel_discharge_PhysAddr_to_ppn_ensures_0

theorem keel_discharge_bare_VirtAddr_vpn0_ensures_0 :
    boot_bare.taut_obl_prop_VirtAddr_vpn0_ensures_0 :=
  keel_discharge_VirtAddr_vpn0_ensures_0

theorem keel_discharge_bare_VirtAddr_vpn1_ensures_0 :
    boot_bare.taut_obl_prop_VirtAddr_vpn1_ensures_0 :=
  keel_discharge_VirtAddr_vpn1_ensures_0

theorem keel_discharge_bare_VirtAddr_vpn2_ensures_0 :
    boot_bare.taut_obl_prop_VirtAddr_vpn2_ensures_0 :=
  keel_discharge_VirtAddr_vpn2_ensures_0

theorem keel_discharge_bare_Ppn_to_phys_ensures_0 :
    boot_bare.taut_obl_prop_Ppn_to_phys_ensures_0 :=
  keel_discharge_Ppn_to_phys_ensures_0

theorem keel_discharge_bare_Ppn_to_phys_ensures_1 :
    boot_bare.taut_obl_prop_Ppn_to_phys_ensures_1 :=
  keel_discharge_Ppn_to_phys_ensures_1

-- ============================================================================
-- 3. `user/ksh.taut` (`ksh` @ `riscv64-freestanding` & `aarch64-freestanding`)
--    2/2 Auto-Proved (0 Deferred) — Explicit End-to-End Bounds Witness
-- ============================================================================

theorem keel_ksh_shell_bounds_sound (raw_len start slice_len line_len : Int) :
    (ksh.ksh_clamp_line raw_len ≤ 128 ∧ ksh.ksh_clamp_line raw_len ≤ raw_len) ∧
    (ksh.ksh_slice_in_bounds start slice_len line_len = true →
      line_len ≤ 128 ∧ start ≤ line_len ∧ slice_len ≤ line_len ∧ start + slice_len ≤ line_len) := by
  refine ⟨ksh.taut_obl_ksh_clamp_line_ensures_0 raw_len, ?_⟩
  intro hok
  have h := ksh.taut_obl_ksh_slice_in_bounds_ensures_0 start slice_len line_len
  dsimp only at h
  rcases h with hfalse | hbounds
  · rw [hok] at hfalse; exact False.elim (hfalse rfl)
  · exact ⟨hbounds.1.1.1, hbounds.1.1.2, hbounds.1.2, hbounds.2⟩

-- ============================================================================
-- 4. M5 `core/driver_cap.taut` Multi-Entry Exact Discharges (`boot_mcu32` & `boot_bare`)
--    14/14 MCU32 + 14/14 Bare = 28 Exact-Type Discharges (0 sorry, 0 stripped)
-- ============================================================================

theorem keel_discharge_mcu32_driver_irq_delegate_allowed_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_irq_delegate_allowed_ensures_0 := by
  intro parent_state parent_owner caller_tid parent_rights child_rights
  dsimp only [boot_mcu32.driver_irq_delegate_allowed]
  cases parent_state with
  | Unbound => left; simp
  | Revoked => left; simp
  | Armed =>
    by_cases h : (((((true && boot_mcu32.cap_owner_matches parent_owner caller_tid) &&
        boot_mcu32.cap_has_rights parent_rights 16) && boot_mcu32.cap_has_rights child_rights 4) &&
        (boot_mcu32.tautBand child_rights (-parent_rights - 1) == 0)) &&
        (boot_mcu32.tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inl rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h
  | PendingAck =>
    by_cases h : (((((true && boot_mcu32.cap_owner_matches parent_owner caller_tid) &&
        boot_mcu32.cap_has_rights parent_rights 16) && boot_mcu32.cap_has_rights child_rights 4) &&
        (boot_mcu32.tautBand child_rights (-parent_rights - 1) == 0)) &&
        (boot_mcu32.tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inr rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h

theorem keel_discharge_mcu32_driver_mmio_range_valid_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_mmio_range_valid_ensures_0 :=
  keel_discharge_driver_mmio_range_valid_ensures_0

theorem keel_discharge_mcu32_driver_mmio_access_allowed_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_mmio_access_allowed_ensures_0 :=
  keel_discharge_driver_mmio_access_allowed_ensures_0

theorem keel_discharge_mcu32_driver_rights_attenuate_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_rights_attenuate_ensures_0 :=
  keel_discharge_driver_rights_attenuate_ensures_0

theorem keel_discharge_mcu32_driver_rights_attenuate_ensures_1 :
    boot_mcu32.taut_obl_prop_driver_rights_attenuate_ensures_1 :=
  keel_discharge_driver_rights_attenuate_ensures_1

theorem keel_discharge_mcu32_driver_irq_step_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_0 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with rfl | rfl <;> rfl

theorem keel_discharge_mcu32_driver_irq_step_ensures_1 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_1 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_mcu32_driver_irq_step_ensures_2 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_2 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_mcu32_driver_irq_step_ensures_3 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_3 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_mcu32_driver_irq_step_ensures_4 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_4 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_mcu32_driver_irq_step_ensures_5 :
    boot_mcu32.taut_obl_prop_driver_irq_step_ensures_5 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_mcu32.driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_mcu32_driver_irq_next_state_ensures_0 :
    boot_mcu32.taut_obl_prop_driver_irq_next_state_ensures_0 := by
  intro state action
  dsimp only [boot_mcu32.driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_mcu32_driver_irq_next_state_ensures_1 :
    boot_mcu32.taut_obl_prop_driver_irq_next_state_ensures_1 := by
  intro state action
  dsimp only [boot_mcu32.driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_mcu32_driver_irq_next_state_ensures_2 :
    boot_mcu32.taut_obl_prop_driver_irq_next_state_ensures_2 := by
  intro state action
  dsimp only [boot_mcu32.driver_irq_next_state]
  intro h
  rcases h with rfl | rfl <;> rfl

theorem keel_discharge_bare_driver_irq_delegate_allowed_ensures_0 :
    boot_bare.taut_obl_prop_driver_irq_delegate_allowed_ensures_0 := by
  intro parent_state parent_owner caller_tid parent_rights child_rights
  dsimp only [boot_bare.driver_irq_delegate_allowed]
  cases parent_state with
  | Unbound => left; simp
  | Revoked => left; simp
  | Armed =>
    by_cases h : (((((true && boot_bare.cap_owner_matches parent_owner caller_tid) &&
        boot_bare.cap_has_rights parent_rights 16) && boot_bare.cap_has_rights child_rights 4) &&
        (boot_bare.tautBand child_rights (-parent_rights - 1) == 0)) &&
        (boot_bare.tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inl rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h
  | PendingAck =>
    by_cases h : (((((true && boot_bare.cap_owner_matches parent_owner caller_tid) &&
        boot_bare.cap_has_rights parent_rights 16) && boot_bare.cap_has_rights child_rights 4) &&
        (boot_bare.tautBand child_rights (-parent_rights - 1) == 0)) &&
        (boot_bare.tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inr rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h

theorem keel_discharge_bare_driver_mmio_range_valid_ensures_0 :
    boot_bare.taut_obl_prop_driver_mmio_range_valid_ensures_0 :=
  keel_discharge_driver_mmio_range_valid_ensures_0

theorem keel_discharge_bare_driver_mmio_access_allowed_ensures_0 :
    boot_bare.taut_obl_prop_driver_mmio_access_allowed_ensures_0 :=
  keel_discharge_driver_mmio_access_allowed_ensures_0

theorem keel_discharge_bare_driver_rights_attenuate_ensures_0 :
    boot_bare.taut_obl_prop_driver_rights_attenuate_ensures_0 :=
  keel_discharge_driver_rights_attenuate_ensures_0

theorem keel_discharge_bare_driver_rights_attenuate_ensures_1 :
    boot_bare.taut_obl_prop_driver_rights_attenuate_ensures_1 :=
  keel_discharge_driver_rights_attenuate_ensures_1

theorem keel_discharge_bare_driver_irq_step_ensures_0 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_0 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with rfl | rfl <;> rfl

theorem keel_discharge_bare_driver_irq_step_ensures_1 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_1 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_bare_driver_irq_step_ensures_2 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_2 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_bare_driver_irq_step_ensures_3 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_3 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_bare_driver_irq_step_ensures_4 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_4 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_bare_driver_irq_step_ensures_5 :
    boot_bare.taut_obl_prop_driver_irq_step_ensures_5 := by
  intro state event_is_raise has_ack_right
  dsimp only [boot_bare.driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_bare_driver_irq_next_state_ensures_0 :
    boot_bare.taut_obl_prop_driver_irq_next_state_ensures_0 := by
  intro state action
  dsimp only [boot_bare.driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_bare_driver_irq_next_state_ensures_1 :
    boot_bare.taut_obl_prop_driver_irq_next_state_ensures_1 := by
  intro state action
  dsimp only [boot_bare.driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_bare_driver_irq_next_state_ensures_2 :
    boot_bare.taut_obl_prop_driver_irq_next_state_ensures_2 := by
  intro state action
  dsimp only [boot_bare.driver_irq_next_state]
  intro h
  rcases h with rfl | rfl <;> rfl

-- ============================================================================
-- 5. M6 `core/smp.taut` & `core/cdt.taut` Multi-Entry Exact Discharges
--    38/38 MCU32 (`boot_mcu32`) + 38/38 Bare (`boot_bare`) = 76 Discharges
-- ============================================================================

-- --- 5a. `boot_mcu32` (38 exact-type discharges) ---

theorem keel_discharge_mcu32_cdt_pack_meta_ensures_0 :
    boot_mcu32.taut_obl_prop_cdt_pack_meta_ensures_0 := by
  intro state depth rights _hreq
  dsimp only [boot_mcu32.cdt_pack_meta]
  cases state
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Free depth rights _hreq
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Active depth rights _hreq
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Revoked depth rights _hreq

theorem keel_discharge_mcu32_cdt_derive_child_rights_ensures_0 :
    boot_mcu32.taut_obl_prop_cdt_derive_child_rights_ensures_0 :=
  keel_discharge_cdt_derive_child_rights_ensures_0

theorem keel_discharge_mcu32_cdt_derive_child_rights_ensures_1 :
    boot_mcu32.taut_obl_prop_cdt_derive_child_rights_ensures_1 :=
  keel_discharge_cdt_derive_child_rights_ensures_1

theorem keel_discharge_mcu32_cdt_revoke_classify_ensures_0 :
    boot_mcu32.taut_obl_prop_cdt_revoke_classify_ensures_0 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_mcu32.cdt_revoke_classify]
  intro hne
  cases node_state with
  | Free => rfl
  | Revoked => rfl
  | Active => exact False.elim (hne rfl)

theorem keel_discharge_mcu32_cdt_revoke_classify_ensures_1 :
    boot_mcu32.taut_obl_prop_cdt_revoke_classify_ensures_1 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_mcu32.cdt_revoke_classify]
  rintro ⟨⟨rfl, htr⟩, hpeq⟩
  simp [htr, hpeq]

theorem keel_discharge_mcu32_cdt_revoke_classify_ensures_2 :
    boot_mcu32.taut_obl_prop_cdt_revoke_classify_ensures_2 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_mcu32.cdt_revoke_classify]
  rintro ⟨⟨⟨rfl, hplt⟩, hpne⟩, hpinact⟩
  simp [hplt, hpne, hpinact]

theorem keel_discharge_mcu32_cdt_revoke_classify_ensures_3 :
    boot_mcu32.taut_obl_prop_cdt_revoke_classify_ensures_3 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_mcu32.cdt_revoke_classify]
  rintro ⟨rfl, hcond⟩
  rcases hcond with hge | ⟨hne, hact⟩
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := by omega
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := by omega
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := fun hc => hne hc.2
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := fun hc => hc.2 hact
    simp only [h1, h2, ↓reduceIte]

theorem keel_discharge_mcu32_ticket_lock_acquire_step_ensures_0 :
    boot_mcu32.taut_obl_prop_ticket_lock_acquire_step_ensures_0 := by
  intro serving next_ticket
  dsimp only [boot_mcu32.ticket_lock_acquire_step]
  intro h
  by_cases hbad : serving > boot_mcu32.TICKET_MAX ∨ next_ticket > boot_mcu32.TICKET_MAX
  · simp [hbad]
  · rcases h with h1 | hw
    · exact False.elim (hbad h1)
    · have hne0 : ¬ (boot_mcu32.ticket_waiters_count serving next_ticket = 0) := by omega
      have hnotlt : ¬ (boot_mcu32.ticket_waiters_count serving next_ticket < 8) := by omega
      simp [hbad, hne0, hnotlt]

theorem keel_discharge_mcu32_ticket_lock_acquire_step_ensures_1 :
    boot_mcu32.taut_obl_prop_ticket_lock_acquire_step_ensures_1 := by
  intro serving next_ticket
  dsimp only [boot_mcu32.ticket_lock_acquire_step]
  rintro ⟨⟨hs, hn⟩, hw0⟩
  have hok : ¬ (serving > boot_mcu32.TICKET_MAX ∨ next_ticket > boot_mcu32.TICKET_MAX) := by omega
  simp [hok, hw0]

theorem keel_discharge_mcu32_ticket_lock_acquire_step_ensures_2 :
    boot_mcu32.taut_obl_prop_ticket_lock_acquire_step_ensures_2 := by
  intro serving next_ticket
  dsimp only [boot_mcu32.ticket_lock_acquire_step]
  rintro ⟨⟨⟨hs, hn⟩, hwpos⟩, hwlt⟩
  have hok : ¬ (serving > boot_mcu32.TICKET_MAX ∨ next_ticket > boot_mcu32.TICKET_MAX) := by omega
  have hne0 : ¬ (boot_mcu32.ticket_waiters_count serving next_ticket = 0) := by omega
  simp [hok, hne0, hwlt]

theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_0 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_0 :=
  keel_discharge_tlb_mask_has_core_ensures_0
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_1 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_1 :=
  keel_discharge_tlb_mask_has_core_ensures_1
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_2 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_2 :=
  keel_discharge_tlb_mask_has_core_ensures_2
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_3 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_3 :=
  keel_discharge_tlb_mask_has_core_ensures_3
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_4 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_4 :=
  keel_discharge_tlb_mask_has_core_ensures_4
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_5 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_5 :=
  keel_discharge_tlb_mask_has_core_ensures_5
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_6 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_6 :=
  keel_discharge_tlb_mask_has_core_ensures_6
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_7 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_7 :=
  keel_discharge_tlb_mask_has_core_ensures_7
theorem keel_discharge_mcu32_tlb_mask_has_core_ensures_8 : boot_mcu32.taut_obl_prop_tlb_mask_has_core_ensures_8 :=
  keel_discharge_tlb_mask_has_core_ensures_8

theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_0 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_0 :=
  keel_discharge_tlb_mask_with_core_ensures_0
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_1 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_1 :=
  keel_discharge_tlb_mask_with_core_ensures_1
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_2 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_2 :=
  keel_discharge_tlb_mask_with_core_ensures_2
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_3 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_3 :=
  keel_discharge_tlb_mask_with_core_ensures_3
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_4 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_4 :=
  keel_discharge_tlb_mask_with_core_ensures_4
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_5 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_5 :=
  keel_discharge_tlb_mask_with_core_ensures_5
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_6 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_6 :=
  keel_discharge_tlb_mask_with_core_ensures_6
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_7 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_7 :=
  keel_discharge_tlb_mask_with_core_ensures_7
theorem keel_discharge_mcu32_tlb_mask_with_core_ensures_8 : boot_mcu32.taut_obl_prop_tlb_mask_with_core_ensures_8 :=
  keel_discharge_tlb_mask_with_core_ensures_8

theorem keel_discharge_mcu32_tlb_shootdown_begin_ensures_0 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_begin_ensures_0 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_mcu32.tlb_shootdown_begin]; intro hne; simp [hne]

theorem keel_discharge_mcu32_tlb_shootdown_begin_ensures_1 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_begin_ensures_1 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_mcu32.tlb_shootdown_begin]; rintro ⟨rfl, hbad⟩; simp [hbad]

theorem keel_discharge_mcu32_tlb_shootdown_begin_ensures_2 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_begin_ensures_2 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_mcu32.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hno⟩
  have hok : ¬ (((cur_gen ≥ boot_mcu32.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  simp [hok, hno]

theorem keel_discharge_mcu32_tlb_shootdown_begin_ensures_3 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_begin_ensures_3 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_mcu32.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, heq⟩
  have hne : ¬ (boot_mcu32.ShootdownPhase.Idle ≠ boot_mcu32.ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ boot_mcu32.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (boot_mcu32.tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [heq, ↓reduceIte]

theorem keel_discharge_mcu32_tlb_shootdown_begin_ensures_4 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_begin_ensures_4 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_mcu32.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, hne_eq⟩
  have hne : ¬ (boot_mcu32.ShootdownPhase.Idle ≠ boot_mcu32.ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ boot_mcu32.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (boot_mcu32.tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [hne_eq, ↓reduceIte]

theorem keel_discharge_mcu32_tlb_shootdown_core_ack_ensures_0 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_core_ack_ensures_0 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_mcu32.tlb_shootdown_core_ack]; intro h; simp only [h, ↓reduceIte]

theorem keel_discharge_mcu32_tlb_shootdown_core_ack_ensures_1 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_core_ack_ensures_1 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_mcu32.tlb_shootdown_core_ack]
  split
  · left; decide
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    split
    · left; decide
    · next htg =>
      split
      · left; decide
      · next hna =>
        split
        · next hcomp =>
          right
          exact ⟨⟨⟨⟨⟨⟨hok.1.1.1, by omega⟩, by omega⟩, hok.2⟩, by simpa using htg⟩, hna⟩, hcomp⟩
        · left; decide

theorem keel_discharge_mcu32_tlb_shootdown_core_ack_ensures_2 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_core_ack_ensures_2 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_mcu32.tlb_shootdown_core_ack]
  split
  · left; decide
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    split
    · left; decide
    · next htg =>
      split
      · left; decide
      · next hna =>
        split
        · left; decide
        · next hne =>
          right
          exact ⟨⟨⟨⟨⟨⟨hok.1.1.1, by omega⟩, by omega⟩, hok.2⟩, by simpa using htg⟩, hna⟩, hne⟩

theorem keel_discharge_mcu32_tlb_shootdown_complete_ensures_0 :
    boot_mcu32.taut_obl_prop_tlb_shootdown_complete_ensures_0 := by
  intro phase target_mask ack_mask
  cases phase <;> simp [boot_mcu32.tlb_shootdown_complete]

theorem keel_discharge_mcu32_tlb_frame_reclaim_allowed_ensures_1 :
    boot_mcu32.taut_obl_prop_tlb_frame_reclaim_allowed_ensures_1 := by
  intro phase target_mask ack_mask stale_tlb_mask
  dsimp only [boot_mcu32.tlb_frame_reclaim_allowed]
  by_cases h : ((((phase == boot_mcu32.ShootdownPhase.FlushedReady) && ((boot_mcu32.tautBand target_mask (-255 - 1)) == 0)) &&
      (ack_mask == target_mask)) && ((boot_mcu32.tautBand stale_tlb_mask 255) == 0)) = true
  · right
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.2, h.1.2⟩
  · left; exact h

-- --- 5b. `boot_bare` (38 exact-type discharges) ---

theorem keel_discharge_bare_cdt_pack_meta_ensures_0 :
    boot_bare.taut_obl_prop_cdt_pack_meta_ensures_0 := by
  intro state depth rights _hreq
  dsimp only [boot_bare.cdt_pack_meta]
  cases state
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Free depth rights _hreq
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Active depth rights _hreq
  · exact keel_discharge_cdt_pack_meta_ensures_0 boot.CdtNodeState.Revoked depth rights _hreq

theorem keel_discharge_bare_cdt_derive_child_rights_ensures_0 :
    boot_bare.taut_obl_prop_cdt_derive_child_rights_ensures_0 :=
  keel_discharge_cdt_derive_child_rights_ensures_0

theorem keel_discharge_bare_cdt_derive_child_rights_ensures_1 :
    boot_bare.taut_obl_prop_cdt_derive_child_rights_ensures_1 :=
  keel_discharge_cdt_derive_child_rights_ensures_1

theorem keel_discharge_bare_cdt_revoke_classify_ensures_0 :
    boot_bare.taut_obl_prop_cdt_revoke_classify_ensures_0 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_bare.cdt_revoke_classify]
  intro hne
  cases node_state with
  | Free => rfl
  | Revoked => rfl
  | Active => exact False.elim (hne rfl)

theorem keel_discharge_bare_cdt_revoke_classify_ensures_1 :
    boot_bare.taut_obl_prop_cdt_revoke_classify_ensures_1 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_bare.cdt_revoke_classify]
  rintro ⟨⟨rfl, htr⟩, hpeq⟩
  simp [htr, hpeq]

theorem keel_discharge_bare_cdt_revoke_classify_ensures_2 :
    boot_bare.taut_obl_prop_cdt_revoke_classify_ensures_2 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_bare.cdt_revoke_classify]
  rintro ⟨⟨⟨rfl, hplt⟩, hpne⟩, hpinact⟩
  simp [hplt, hpne, hpinact]

theorem keel_discharge_bare_cdt_revoke_classify_ensures_3 :
    boot_bare.taut_obl_prop_cdt_revoke_classify_ensures_3 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [boot_bare.cdt_revoke_classify]
  rintro ⟨rfl, hcond⟩
  rcases hcond with hge | ⟨hne, hact⟩
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := by omega
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := by omega
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := fun hc => hne hc.2
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := fun hc => hc.2 hact
    simp only [h1, h2, ↓reduceIte]

theorem keel_discharge_bare_ticket_lock_acquire_step_ensures_0 :
    boot_bare.taut_obl_prop_ticket_lock_acquire_step_ensures_0 := by
  intro serving next_ticket
  dsimp only [boot_bare.ticket_lock_acquire_step]
  intro h
  by_cases hbad : serving > boot_bare.TICKET_MAX ∨ next_ticket > boot_bare.TICKET_MAX
  · simp [hbad]
  · rcases h with h1 | hw
    · exact False.elim (hbad h1)
    · have hne0 : ¬ (boot_bare.ticket_waiters_count serving next_ticket = 0) := by omega
      have hnotlt : ¬ (boot_bare.ticket_waiters_count serving next_ticket < 8) := by omega
      simp [hbad, hne0, hnotlt]

theorem keel_discharge_bare_ticket_lock_acquire_step_ensures_1 :
    boot_bare.taut_obl_prop_ticket_lock_acquire_step_ensures_1 := by
  intro serving next_ticket
  dsimp only [boot_bare.ticket_lock_acquire_step]
  rintro ⟨⟨hs, hn⟩, hw0⟩
  have hok : ¬ (serving > boot_bare.TICKET_MAX ∨ next_ticket > boot_bare.TICKET_MAX) := by omega
  simp [hok, hw0]

theorem keel_discharge_bare_ticket_lock_acquire_step_ensures_2 :
    boot_bare.taut_obl_prop_ticket_lock_acquire_step_ensures_2 := by
  intro serving next_ticket
  dsimp only [boot_bare.ticket_lock_acquire_step]
  rintro ⟨⟨⟨hs, hn⟩, hwpos⟩, hwlt⟩
  have hok : ¬ (serving > boot_bare.TICKET_MAX ∨ next_ticket > boot_bare.TICKET_MAX) := by omega
  have hne0 : ¬ (boot_bare.ticket_waiters_count serving next_ticket = 0) := by omega
  simp [hok, hne0, hwlt]

theorem keel_discharge_bare_tlb_mask_has_core_ensures_0 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_0 :=
  keel_discharge_tlb_mask_has_core_ensures_0
theorem keel_discharge_bare_tlb_mask_has_core_ensures_1 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_1 :=
  keel_discharge_tlb_mask_has_core_ensures_1
theorem keel_discharge_bare_tlb_mask_has_core_ensures_2 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_2 :=
  keel_discharge_tlb_mask_has_core_ensures_2
theorem keel_discharge_bare_tlb_mask_has_core_ensures_3 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_3 :=
  keel_discharge_tlb_mask_has_core_ensures_3
theorem keel_discharge_bare_tlb_mask_has_core_ensures_4 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_4 :=
  keel_discharge_tlb_mask_has_core_ensures_4
theorem keel_discharge_bare_tlb_mask_has_core_ensures_5 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_5 :=
  keel_discharge_tlb_mask_has_core_ensures_5
theorem keel_discharge_bare_tlb_mask_has_core_ensures_6 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_6 :=
  keel_discharge_tlb_mask_has_core_ensures_6
theorem keel_discharge_bare_tlb_mask_has_core_ensures_7 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_7 :=
  keel_discharge_tlb_mask_has_core_ensures_7
theorem keel_discharge_bare_tlb_mask_has_core_ensures_8 : boot_bare.taut_obl_prop_tlb_mask_has_core_ensures_8 :=
  keel_discharge_tlb_mask_has_core_ensures_8

theorem keel_discharge_bare_tlb_mask_with_core_ensures_0 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_0 :=
  keel_discharge_tlb_mask_with_core_ensures_0
theorem keel_discharge_bare_tlb_mask_with_core_ensures_1 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_1 :=
  keel_discharge_tlb_mask_with_core_ensures_1
theorem keel_discharge_bare_tlb_mask_with_core_ensures_2 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_2 :=
  keel_discharge_tlb_mask_with_core_ensures_2
theorem keel_discharge_bare_tlb_mask_with_core_ensures_3 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_3 :=
  keel_discharge_tlb_mask_with_core_ensures_3
theorem keel_discharge_bare_tlb_mask_with_core_ensures_4 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_4 :=
  keel_discharge_tlb_mask_with_core_ensures_4
theorem keel_discharge_bare_tlb_mask_with_core_ensures_5 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_5 :=
  keel_discharge_tlb_mask_with_core_ensures_5
theorem keel_discharge_bare_tlb_mask_with_core_ensures_6 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_6 :=
  keel_discharge_tlb_mask_with_core_ensures_6
theorem keel_discharge_bare_tlb_mask_with_core_ensures_7 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_7 :=
  keel_discharge_tlb_mask_with_core_ensures_7
theorem keel_discharge_bare_tlb_mask_with_core_ensures_8 : boot_bare.taut_obl_prop_tlb_mask_with_core_ensures_8 :=
  keel_discharge_tlb_mask_with_core_ensures_8

theorem keel_discharge_bare_tlb_shootdown_begin_ensures_0 :
    boot_bare.taut_obl_prop_tlb_shootdown_begin_ensures_0 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_bare.tlb_shootdown_begin]; intro hne; simp [hne]

theorem keel_discharge_bare_tlb_shootdown_begin_ensures_1 :
    boot_bare.taut_obl_prop_tlb_shootdown_begin_ensures_1 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_bare.tlb_shootdown_begin]; rintro ⟨rfl, hbad⟩; simp [hbad]

theorem keel_discharge_bare_tlb_shootdown_begin_ensures_2 :
    boot_bare.taut_obl_prop_tlb_shootdown_begin_ensures_2 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_bare.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hno⟩
  have hok : ¬ (((cur_gen ≥ boot_bare.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  simp [hok, hno]

theorem keel_discharge_bare_tlb_shootdown_begin_ensures_3 :
    boot_bare.taut_obl_prop_tlb_shootdown_begin_ensures_3 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_bare.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, heq⟩
  have hne : ¬ (boot_bare.ShootdownPhase.Idle ≠ boot_bare.ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ boot_bare.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (boot_bare.tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [heq, ↓reduceIte]

theorem keel_discharge_bare_tlb_shootdown_begin_ensures_4 :
    boot_bare.taut_obl_prop_tlb_shootdown_begin_ensures_4 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [boot_bare.tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, hne_eq⟩
  have hne : ¬ (boot_bare.ShootdownPhase.Idle ≠ boot_bare.ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ boot_bare.TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (boot_bare.tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [hne_eq, ↓reduceIte]

theorem keel_discharge_bare_tlb_shootdown_core_ack_ensures_0 :
    boot_bare.taut_obl_prop_tlb_shootdown_core_ack_ensures_0 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_bare.tlb_shootdown_core_ack]; intro h; simp only [h, ↓reduceIte]

theorem keel_discharge_bare_tlb_shootdown_core_ack_ensures_1 :
    boot_bare.taut_obl_prop_tlb_shootdown_core_ack_ensures_1 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_bare.tlb_shootdown_core_ack]
  split
  · left; decide
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    split
    · left; decide
    · next htg =>
      split
      · left; decide
      · next hna =>
        split
        · next hcomp =>
          right
          exact ⟨⟨⟨⟨⟨⟨hok.1.1.1, by omega⟩, by omega⟩, hok.2⟩, by simpa using htg⟩, hna⟩, hcomp⟩
        · left; decide

theorem keel_discharge_bare_tlb_shootdown_core_ack_ensures_2 :
    boot_bare.taut_obl_prop_tlb_shootdown_core_ack_ensures_2 := by
  intro phase target_mask ack_mask core_id
  dsimp only [boot_bare.tlb_shootdown_core_ack]
  split
  · left; decide
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    split
    · left; decide
    · next htg =>
      split
      · left; decide
      · next hna =>
        split
        · left; decide
        · next hne =>
          right
          exact ⟨⟨⟨⟨⟨⟨hok.1.1.1, by omega⟩, by omega⟩, hok.2⟩, by simpa using htg⟩, hna⟩, hne⟩

theorem keel_discharge_bare_tlb_shootdown_complete_ensures_0 :
    boot_bare.taut_obl_prop_tlb_shootdown_complete_ensures_0 := by
  intro phase target_mask ack_mask
  cases phase <;> simp [boot_bare.tlb_shootdown_complete]

theorem keel_discharge_bare_tlb_frame_reclaim_allowed_ensures_1 :
    boot_bare.taut_obl_prop_tlb_frame_reclaim_allowed_ensures_1 := by
  intro phase target_mask ack_mask stale_tlb_mask
  dsimp only [boot_bare.tlb_frame_reclaim_allowed]
  by_cases h : ((((phase == boot_bare.ShootdownPhase.FlushedReady) && ((boot_bare.tautBand target_mask (-255 - 1)) == 0)) &&
      (ack_mask == target_mask)) && ((boot_bare.tautBand stale_tlb_mask 255) == 0)) = true
  · right
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.2, h.1.2⟩
  · left; exact h

-- ============================================================================
-- M7 Core Proof Coverage Multi-Entry Discharges (`boot_mcu32` + `boot_bare`, 42 total)
-- ============================================================================

theorem keel_discharge_mcu32_cap_meta_rights_ensures_0 :
    boot_mcu32.taut_obl_prop_cap_meta_rights_ensures_0 :=
  keel_discharge_cap_meta_rights_ensures_0

theorem keel_discharge_mcu32_cap_link_owner_ensures_0 :
    boot_mcu32.taut_obl_prop_cap_link_owner_ensures_0 :=
  keel_discharge_cap_link_owner_ensures_0

theorem keel_discharge_mcu32_cap_link_parent_ensures_0 :
    boot_mcu32.taut_obl_prop_cap_link_parent_ensures_0 :=
  keel_discharge_cap_link_parent_ensures_0

theorem keel_discharge_mcu32_cdt_meta_rights_ensures_0 :
    boot_mcu32.taut_obl_prop_cdt_meta_rights_ensures_0 :=
  keel_discharge_cdt_meta_rights_ensures_0

theorem keel_discharge_mcu32_cdt_meta_depth_ensures_0 :
    boot_mcu32.taut_obl_prop_cdt_meta_depth_ensures_0 :=
  keel_discharge_cdt_meta_depth_ensures_0

theorem keel_discharge_mcu32_IrqAckObligation_release_unfired_ensures_0 :
    boot_mcu32.taut_obl_prop_IrqAckObligation_release_unfired_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_IrqAckObligation_consume_acked_internal_ensures_0 :
    boot_mcu32.taut_obl_prop_IrqAckObligation_consume_acked_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_ring_pos32_ensures_0 :
    boot_mcu32.taut_obl_prop_ring_pos32_ensures_0 :=
  keel_discharge_ring_pos32_ensures_0

theorem keel_discharge_mcu32_RingIdx_pos32_ensures_0 :
    boot_mcu32.taut_obl_prop_RingIdx_pos32_ensures_0 :=
  keel_discharge_RingIdx_pos32_ensures_0

theorem keel_discharge_mcu32_RingClaimTicket_release_empty_ensures_0 :
    boot_mcu32.taut_obl_prop_RingClaimTicket_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_TlbShootdownToken_release_inactive_ensures_0 :
    boot_mcu32.taut_obl_prop_TlbShootdownToken_release_inactive_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_TlbShootdownToken_consume_completed_internal_ensures_0 :
    boot_mcu32.taut_obl_prop_TlbShootdownToken_consume_completed_internal_ensures_0 :=
  fun _ _ _ h => h

theorem keel_discharge_mcu32_TlbShootdownToken_consume_aborted_internal_ensures_0 :
    boot_mcu32.taut_obl_prop_TlbShootdownToken_consume_aborted_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_CoreMask_without_ensures_0 :
    boot_mcu32.taut_obl_prop_CoreMask_without_ensures_0 :=
  keel_discharge_CoreMask_without_ensures_0

theorem keel_discharge_mcu32_RingReservation_release_empty_ensures_0 :
    boot_mcu32.taut_obl_prop_RingReservation_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_WrittenReservation_finish_published_ensures_0 :
    boot_mcu32.taut_obl_prop_WrittenReservation_finish_published_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_WrittenReservation_finish_aborted_ensures_0 :
    boot_mcu32.taut_obl_prop_WrittenReservation_finish_aborted_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_WrittenReservation_finish_reset_internal_ensures_0 :
    boot_mcu32.taut_obl_prop_WrittenReservation_finish_reset_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_mcu32_KernelArena_from_addr_ensures_0 :
    ∀ addr : Int, boot_mcu32.KernelArena_from_addr addr = addr :=
  fun _ => rfl

theorem keel_discharge_mcu32_hex_nibble_ascii_ensures_0 :
    boot_mcu32.taut_obl_prop_hex_nibble_ascii_ensures_0 :=
  keel_discharge_hex_nibble_ascii_ensures_0

theorem keel_discharge_mcu32_hex_nibble_ascii_ensures_1 :
    boot_mcu32.taut_obl_prop_hex_nibble_ascii_ensures_1 :=
  keel_discharge_hex_nibble_ascii_ensures_1

theorem keel_discharge_bare_cap_meta_rights_ensures_0 :
    boot_bare.taut_obl_prop_cap_meta_rights_ensures_0 :=
  keel_discharge_cap_meta_rights_ensures_0

theorem keel_discharge_bare_cap_link_owner_ensures_0 :
    boot_bare.taut_obl_prop_cap_link_owner_ensures_0 :=
  keel_discharge_cap_link_owner_ensures_0

theorem keel_discharge_bare_cap_link_parent_ensures_0 :
    boot_bare.taut_obl_prop_cap_link_parent_ensures_0 :=
  keel_discharge_cap_link_parent_ensures_0

theorem keel_discharge_bare_cdt_meta_rights_ensures_0 :
    boot_bare.taut_obl_prop_cdt_meta_rights_ensures_0 :=
  keel_discharge_cdt_meta_rights_ensures_0

theorem keel_discharge_bare_cdt_meta_depth_ensures_0 :
    boot_bare.taut_obl_prop_cdt_meta_depth_ensures_0 :=
  keel_discharge_cdt_meta_depth_ensures_0

theorem keel_discharge_bare_IrqAckObligation_release_unfired_ensures_0 :
    boot_bare.taut_obl_prop_IrqAckObligation_release_unfired_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_IrqAckObligation_consume_acked_internal_ensures_0 :
    boot_bare.taut_obl_prop_IrqAckObligation_consume_acked_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_ring_pos32_ensures_0 :
    boot_bare.taut_obl_prop_ring_pos32_ensures_0 :=
  keel_discharge_ring_pos32_ensures_0

theorem keel_discharge_bare_RingIdx_pos32_ensures_0 :
    boot_bare.taut_obl_prop_RingIdx_pos32_ensures_0 :=
  keel_discharge_RingIdx_pos32_ensures_0

theorem keel_discharge_bare_RingClaimTicket_release_empty_ensures_0 :
    boot_bare.taut_obl_prop_RingClaimTicket_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_TlbShootdownToken_release_inactive_ensures_0 :
    boot_bare.taut_obl_prop_TlbShootdownToken_release_inactive_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_TlbShootdownToken_consume_completed_internal_ensures_0 :
    boot_bare.taut_obl_prop_TlbShootdownToken_consume_completed_internal_ensures_0 :=
  fun _ _ _ h => h

theorem keel_discharge_bare_TlbShootdownToken_consume_aborted_internal_ensures_0 :
    boot_bare.taut_obl_prop_TlbShootdownToken_consume_aborted_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_CoreMask_without_ensures_0 :
    boot_bare.taut_obl_prop_CoreMask_without_ensures_0 :=
  keel_discharge_CoreMask_without_ensures_0

theorem keel_discharge_bare_RingReservation_release_empty_ensures_0 :
    boot_bare.taut_obl_prop_RingReservation_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_WrittenReservation_finish_published_ensures_0 :
    boot_bare.taut_obl_prop_WrittenReservation_finish_published_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_WrittenReservation_finish_aborted_ensures_0 :
    boot_bare.taut_obl_prop_WrittenReservation_finish_aborted_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_WrittenReservation_finish_reset_internal_ensures_0 :
    boot_bare.taut_obl_prop_WrittenReservation_finish_reset_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_bare_KernelArena_from_addr_ensures_0 :
    ∀ addr : Int, boot_bare.KernelArena_from_addr addr = addr :=
  fun _ => rfl

theorem keel_discharge_bare_hex_nibble_ascii_ensures_0 :
    boot_bare.taut_obl_prop_hex_nibble_ascii_ensures_0 :=
  keel_discharge_hex_nibble_ascii_ensures_0

theorem keel_discharge_bare_hex_nibble_ascii_ensures_1 :
    boot_bare.taut_obl_prop_hex_nibble_ascii_ensures_1 :=
  keel_discharge_hex_nibble_ascii_ensures_1

-- ============================================================================
-- M8 x86_64 Multi-Entry Exact-Type Discharges for `boot_mcu32` (58/58)
-- ============================================================================

theorem keel_discharge_mcu32_x64_va_is_canonical_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_va_is_canonical_ensures_0 :=
  keel_discharge_x64_va_is_canonical_ensures_0

theorem keel_discharge_mcu32_x64_pml4_idx_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pml4_idx_ensures_0 :=
  keel_discharge_x64_pml4_idx_ensures_0

theorem keel_discharge_mcu32_x64_pdpt_idx_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pdpt_idx_ensures_0 :=
  keel_discharge_x64_pdpt_idx_ensures_0

theorem keel_discharge_mcu32_x64_pd_idx_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pd_idx_ensures_0 :=
  keel_discharge_x64_pd_idx_ensures_0

theorem keel_discharge_mcu32_x64_pt_idx_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pt_idx_ensures_0 :=
  keel_discharge_x64_pt_idx_ensures_0

theorem keel_discharge_mcu32_x64_make_table_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_make_table_raw_ensures_0 :=
  keel_discharge_x64_make_table_raw_ensures_0

theorem keel_discharge_mcu32_x64_make_table_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_make_table_raw_ensures_1 :=
  keel_discharge_x64_make_table_raw_ensures_1

theorem keel_discharge_mcu32_x64_make_table_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_make_table_raw_ensures_2 :=
  keel_discharge_x64_make_table_raw_ensures_2

theorem keel_discharge_mcu32_x64_make_table_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_x64_make_table_raw_ensures_3 :=
  keel_discharge_x64_make_table_raw_ensures_3

theorem keel_discharge_mcu32_x64_make_table_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_x64_make_table_raw_ensures_4 :=
  keel_discharge_x64_make_table_raw_ensures_4

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_0 :=
  keel_discharge_x64_make_leaf_raw_ensures_0

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_1 :=
  keel_discharge_x64_make_leaf_raw_ensures_1

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_2 :=
  keel_discharge_x64_make_leaf_raw_ensures_2

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_3 :=
  keel_discharge_x64_make_leaf_raw_ensures_3

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_4 :=
  keel_discharge_x64_make_leaf_raw_ensures_4

theorem keel_discharge_mcu32_x64_make_leaf_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_raw_ensures_5 :=
  keel_discharge_x64_make_leaf_raw_ensures_5

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_0 :=
  keel_discharge_x64_pte_record_raw_ensures_0

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_1 :=
  keel_discharge_x64_pte_record_raw_ensures_1

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_2 :=
  keel_discharge_x64_pte_record_raw_ensures_2

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_3 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_3 :=
  keel_discharge_x64_pte_record_raw_ensures_3

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_4 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_4 :=
  keel_discharge_x64_pte_record_raw_ensures_4

theorem keel_discharge_mcu32_x64_pte_record_raw_ensures_5 :
    boot_mcu32.taut_obl_prop_x64_pte_record_raw_ensures_5 :=
  keel_discharge_x64_pte_record_raw_ensures_5

theorem keel_discharge_mcu32_x64_raw_is_wx_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_raw_is_wx_safe_ensures_0 :=
  keel_discharge_x64_raw_is_wx_safe_ensures_0

theorem keel_discharge_mcu32_x64_cr3_make_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cr3_make_ensures_0 :=
  keel_discharge_x64_cr3_make_ensures_0

theorem keel_discharge_mcu32_x64_cr3_make_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_cr3_make_ensures_1 :=
  keel_discharge_x64_cr3_make_ensures_1

theorem keel_discharge_mcu32_x64_cr3_make_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_cr3_make_ensures_2 :=
  keel_discharge_x64_cr3_make_ensures_2

theorem keel_discharge_mcu32_x64_gdt_make_code64_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_code64_ensures_0 :=
  keel_discharge_x64_gdt_make_code64_ensures_0

theorem keel_discharge_mcu32_x64_gdt_make_code64_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_code64_ensures_1 :=
  keel_discharge_x64_gdt_make_code64_ensures_1

theorem keel_discharge_mcu32_x64_gdt_make_code64_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_code64_ensures_2 :=
  keel_discharge_x64_gdt_make_code64_ensures_2

theorem keel_discharge_mcu32_x64_gdt_make_data64_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_data64_ensures_0 :=
  keel_discharge_x64_gdt_make_data64_ensures_0

theorem keel_discharge_mcu32_x64_gdt_make_data64_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_data64_ensures_1 :=
  keel_discharge_x64_gdt_make_data64_ensures_1

theorem keel_discharge_mcu32_x64_gdt_make_data64_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_data64_ensures_2 :=
  keel_discharge_x64_gdt_make_data64_ensures_2

theorem keel_discharge_mcu32_x64_gdt_make_tss64_lo_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_tss64_lo_ensures_0 :=
  keel_discharge_x64_gdt_make_tss64_lo_ensures_0

theorem keel_discharge_mcu32_x64_gdt_make_tss64_lo_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_tss64_lo_ensures_1 :=
  keel_discharge_x64_gdt_make_tss64_lo_ensures_1

theorem keel_discharge_mcu32_x64_gdt_make_tss64_hi_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_gdt_make_tss64_hi_ensures_0 :=
  keel_discharge_x64_gdt_make_tss64_hi_ensures_0

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_ensures_0 :=
  keel_discharge_x64_idt_make_gate_lo_ensures_0

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_ensures_1 :=
  keel_discharge_x64_idt_make_gate_lo_ensures_1

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_ensures_2 :=
  keel_discharge_x64_idt_make_gate_lo_ensures_2

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_ensures_3 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_ensures_3 :=
  keel_discharge_x64_idt_make_gate_lo_ensures_3

theorem keel_discharge_mcu32_x64_idt_make_gate_hi_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_hi_ensures_0 :=
  keel_discharge_x64_idt_make_gate_hi_ensures_0

theorem keel_discharge_mcu32_x64_rflags_user_default_ensures_0 :
    boot_mcu32.x64_rflags_user_default = boot_mcu32.X64_RFLAGS_MB1 :=
  keel_discharge_x64_rflags_user_default_ensures_0

theorem keel_discharge_mcu32_x64_rflags_user_default_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_rflags_user_default_ensures_1 :=
  keel_discharge_x64_rflags_user_default_ensures_1

theorem keel_discharge_mcu32_x64_rflags_sanitize_user_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_rflags_sanitize_user_ensures_0 :=
  keel_discharge_x64_rflags_sanitize_user_ensures_0

theorem keel_discharge_mcu32_x64_rflags_sanitize_user_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_rflags_sanitize_user_ensures_1 :=
  keel_discharge_x64_rflags_sanitize_user_ensures_1

theorem keel_discharge_mcu32_x64_rflags_sanitize_user_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_rflags_sanitize_user_ensures_2 :=
  keel_discharge_x64_rflags_sanitize_user_ensures_2

theorem keel_discharge_mcu32_x64_seg_selector_make_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_seg_selector_make_ensures_1 :=
  keel_discharge_x64_seg_selector_make_ensures_1

theorem keel_discharge_mcu32_x64_seg_selector_make_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_seg_selector_make_ensures_2 :=
  keel_discharge_x64_seg_selector_make_ensures_2

theorem keel_discharge_mcu32_x64_vector_decode_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_vector_decode_ensures_0 := by
  intro vec
  dsimp only [boot_mcu32.x64_vector_decode]
  by_cases hsys : vec = boot_mcu32.X64_VEC_SYSCALL_INT80
  · simp [hsys]
  · simp only [hsys, ite_false, beq_eq_false_iff_ne.mpr hsys]
    repeat (first | decide | split)

theorem keel_discharge_mcu32_x64_vector_is_syscall_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_vector_is_syscall_ensures_0 :=
  keel_discharge_mcu32_x64_vector_decode_ensures_0

theorem keel_discharge_mcu32_x64_cr0_kernel_mask_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cr0_kernel_mask_ensures_0 :=
  keel_discharge_x64_cr0_kernel_mask_ensures_0

theorem keel_discharge_mcu32_x64_cr0_kernel_mask_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_cr0_kernel_mask_ensures_1 :=
  keel_discharge_x64_cr0_kernel_mask_ensures_1

theorem keel_discharge_mcu32_x64_cr0_kernel_mask_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_cr0_kernel_mask_ensures_2 :=
  keel_discharge_x64_cr0_kernel_mask_ensures_2

theorem keel_discharge_mcu32_x64_cr4_kernel_mask_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cr4_kernel_mask_ensures_0 :=
  keel_discharge_x64_cr4_kernel_mask_ensures_0

theorem keel_discharge_mcu32_x64_cr4_kernel_mask_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_cr4_kernel_mask_ensures_1 :=
  keel_discharge_x64_cr4_kernel_mask_ensures_1

theorem keel_discharge_mcu32_x64_pit_divisor_for_hz_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_pit_divisor_for_hz_ensures_0 :=
  keel_discharge_x64_pit_divisor_for_hz_ensures_0

theorem keel_discharge_mcu32_x64_lapic_lvt_timer_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_lapic_lvt_timer_ensures_0 :=
  keel_discharge_x64_lapic_lvt_timer_ensures_0

theorem keel_discharge_mcu32_x64_lapic_lvt_timer_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_lapic_lvt_timer_ensures_1 :=
  keel_discharge_x64_lapic_lvt_timer_ensures_1

theorem keel_discharge_mcu32_x64_lapic_lvt_timer_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_lapic_lvt_timer_ensures_2 :=
  keel_discharge_x64_lapic_lvt_timer_ensures_2

-- ============================================================================
-- M8.2 x86_64 Scheduler / CR3 / IRQ-Mask Multi-Entry Discharges (`boot_mcu32`, 10/10)
-- ============================================================================

theorem keel_discharge_mcu32_x64_irq_lock_exit_action_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_irq_lock_exit_action_ensures_0 := by
  intro depth saved_if
  dsimp only [boot_mcu32.x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h0b : (depth == 0) = false := beq_eq_false_iff_ne.mpr h0
      cases saved_if <;> simp [h0, h1, h0b]

theorem keel_discharge_mcu32_x64_irq_lock_exit_action_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_irq_lock_exit_action_ensures_1 := by
  intro depth saved_if
  dsimp only [boot_mcu32.x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h1b : (depth == 1) = false := beq_eq_false_iff_ne.mpr h1
      cases saved_if <;> simp [h0, h1, h1b]

theorem keel_discharge_mcu32_x64_irq_lock_exit_action_ensures_2 :
    boot_mcu32.taut_obl_prop_x64_irq_lock_exit_action_ensures_2 := by
  intro depth saved_if
  dsimp only [boot_mcu32.x64_irq_lock_exit_action]
  by_cases h0 : depth = 0
  · subst h0; cases saved_if <;> decide
  · by_cases h1 : depth = 1
    · subst h1; cases saved_if <;> decide
    · have h0b : (depth != 0) = true := bne_iff_ne.mpr h0
      have h1b : (depth == 1) = false := beq_eq_false_iff_ne.mpr h1
      cases saved_if <;> simp [h0, h1, h0b, h1b]

theorem keel_discharge_mcu32_x64_sched_preempt_decide_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_sched_preempt_decide_ensures_0 := by
  intro in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only [boot_mcu32.x64_sched_preempt_decide]
  by_cases hm : boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT = 0
  · have hmb : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) != 0) = false := by
      simp [hm]
    by_cases hv : boot_mcu32.tautBand lvt_timer 255 < boot_mcu32.X64_LAPIC_TIMER_VEC_MIN
    · simp [hmb, hv]
    · by_cases hld : lock_depth = 0
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb, hv, hld]
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb, hv, hld]
  · have hmb : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) != 0) = true :=
      bne_iff_ne.mpr hm
    simp [hmb]

theorem keel_discharge_mcu32_x64_sched_preempt_decide_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_sched_preempt_decide_ensures_1 := by
  intro in_ring0 irq_enabled lock_depth lvt_timer has_runnable
  dsimp only [boot_mcu32.x64_sched_preempt_decide]
  by_cases hm : boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT = 0
  · have hmb0 : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) == 0) = true :=
      beq_iff_eq.mpr hm
    have hmb1 : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) != 0) = false := by
      simp [hm]
    by_cases hv : boot_mcu32.tautBand lvt_timer 255 < boot_mcu32.X64_LAPIC_TIMER_VEC_MIN
    · have hge : ¬ (boot_mcu32.tautBand lvt_timer 255 ≥ boot_mcu32.X64_LAPIC_TIMER_VEC_MIN) := by omega
      simp [hmb0, hmb1, hv, hge]
    · have hge : boot_mcu32.tautBand lvt_timer 255 ≥ boot_mcu32.X64_LAPIC_TIMER_VEC_MIN := by omega
      by_cases hld : lock_depth = 0
      · cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb0, hmb1, hv, hge, hld]
      · have hldb : (lock_depth == 0) = false := beq_eq_false_iff_ne.mpr hld
        cases in_ring0 <;> cases irq_enabled <;> cases has_runnable <;> simp [hmb0, hmb1, hv, hge, hld, hldb]
  · have hmb0 : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) == 0) = false :=
      beq_eq_false_iff_ne.mpr hm
    have hmb1 : ((boot_mcu32.tautBand lvt_timer boot_mcu32.X64_LAPIC_LVT_MASK_BIT) != 0) = true :=
      bne_iff_ne.mpr hm
    simp [hmb0, hmb1]

theorem keel_discharge_mcu32_x64_cr3_switch_decide_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cr3_switch_decide_ensures_0 := by
  intro target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  dsimp only [boot_mcu32.x64_cr3_switch_decide]
  generalize hb_pa :
    (((target_pml4_pa != 0) && ((boot_mcu32.tautBand target_pml4_pa 4095) == 0)) &&
      (decide (target_pml4_pa ≤ boot_mcu32.X64_PA_MAX))) = b_pa
  generalize hb_le : decide (target_pcid ≤ 4095) = b_le
  generalize hb_en : (pcid_enabled || (target_pcid == 0)) = b_en
  cases b_pa <;> cases b_le <;> cases b_en <;> cases owner_valid <;> cases cap_ok <;>
    by_cases hsd : shootdown_pending_mask = 0
  all_goals try (have hsdb : (shootdown_pending_mask == 0) = false := beq_eq_false_iff_ne.mpr hsd; simp [hsd, hsdb])
  all_goals try (simp [hsd])
  split <;> decide

theorem keel_discharge_mcu32_x64_cr3_switch_decide_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_cr3_switch_decide_ensures_1 := by
  intro target_pml4_pa target_pcid pcid_enabled owner_valid cap_ok shootdown_pending_mask old_cr3
  dsimp only [boot_mcu32.x64_cr3_switch_decide]
  generalize hb_pa :
    (((target_pml4_pa != 0) && ((boot_mcu32.tautBand target_pml4_pa 4095) == 0)) &&
      (decide (target_pml4_pa ≤ boot_mcu32.X64_PA_MAX))) = b_pa
  generalize hb_pcid :
    ((decide (target_pcid ≤ 4095)) && (pcid_enabled || (target_pcid == 0))) = b_pcid
  cases b_pa <;> cases b_pcid <;> cases owner_valid <;> cases cap_ok <;>
    by_cases hsd : shootdown_pending_mask = 0
  all_goals try (simp [hsd])
  by_cases hp0 : target_pcid = 0
  · cases pcid_enabled <;> simp [hp0]
  · have hp0b : (target_pcid != 0) = true := bne_iff_ne.mpr hp0
    by_cases hpfn : boot_mcu32.x64_cr3_pfn old_cr3 = boot_mcu32.tautBand (boot_mcu32.tautUshr target_pml4_pa 12) boot_mcu32.X64_PFN_MAX
    · by_cases hpc : boot_mcu32.tautBand old_cr3 4095 = target_pcid
      · cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpc]
      · have hpcb : ((boot_mcu32.tautBand old_cr3 4095) == target_pcid) = false := beq_eq_false_iff_ne.mpr hpc
        cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpc, hpcb]
    · have hpfnb : ((boot_mcu32.x64_cr3_pfn old_cr3) == (boot_mcu32.tautBand (boot_mcu32.tautUshr target_pml4_pa 12) boot_mcu32.X64_PFN_MAX)) = false :=
        beq_eq_false_iff_ne.mpr hpfn
      cases pcid_enabled <;> simp [hp0, hp0b, hpfn, hpfnb]

theorem keel_discharge_mcu32_x64_cr3_as_isolated_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cr3_as_isolated_ensures_0 :=
  fun _ _ _ => rfl

theorem keel_discharge_mcu32_x64_context_switch_safe_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_context_switch_safe_ensures_0 := by
  intro irq_masked next_cr3 next_rsp0 next_rip next_cs next_rflags next_rsp next_ss
  dsimp only [boot_mcu32.x64_context_switch_safe]
  simp only [Bool.and_assoc]

theorem keel_discharge_mcu32_x64_apic_eoi_decide_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_apic_eoi_decide_ensures_0 := by
  intro irq_in_service vec
  dsimp only [boot_mcu32.x64_apic_eoi_decide]
  cases irq_in_service <;> by_cases h : vec ≥ 32 <;> simp [h]

theorem keel_discharge_mcu32_x64_page_offset_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_page_offset_ensures_0 :=
  keel_discharge_x64_page_offset_ensures_0

theorem keel_discharge_mcu32_x64_gdt_table_valid_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_gdt_table_valid_ensures_0 := by
  intro base limit num_entries
  dsimp only [boot_mcu32.x64_gdt_table_valid]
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

theorem keel_discharge_mcu32_x64_idt_table_valid_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_idt_table_valid_ensures_0 := by
  intro base limit num_gates
  dsimp only [boot_mcu32.x64_idt_table_valid]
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

theorem keel_discharge_mcu32_A64Pte_leaf_ensures_0 :
    boot_mcu32.taut_obl_prop_A64Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_A64Pte_leaf_ensures_1 :
    boot_mcu32.taut_obl_prop_A64Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_A64Pte_leaf_ensures_2 :
    boot_mcu32.taut_obl_prop_A64Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_A64Pte_leaf_ensures_3 :
    boot_mcu32.taut_obl_prop_A64Pte_leaf_ensures_3 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_Sv39Pte_leaf_ensures_0 :
    boot_mcu32.taut_obl_prop_Sv39Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_Sv39Pte_leaf_ensures_1 :
    boot_mcu32.taut_obl_prop_Sv39Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_Sv39Pte_leaf_ensures_2 :
    boot_mcu32.taut_obl_prop_Sv39Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_X64Pte_leaf_ensures_0 :
    boot_mcu32.taut_obl_prop_X64Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_X64Pte_leaf_ensures_1 :
    boot_mcu32.taut_obl_prop_X64Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_X64Pte_leaf_ensures_2 :
    boot_mcu32.taut_obl_prop_X64Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_X64Cr3_from_root_ensures_0 :
    boot_mcu32.taut_obl_prop_X64Cr3_from_root_ensures_0 :=
  fun _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_X64Cr3_from_root_ensures_1 :
    boot_mcu32.taut_obl_prop_X64Cr3_from_root_ensures_1 :=
  fun _ _ _ _ _ => rfl

theorem keel_discharge_mcu32_a64_make_leaf_checked_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_make_leaf_checked_ensures_0 :=
  keel_discharge_a64_make_leaf_checked_ensures_0

theorem keel_discharge_mcu32_sv39_make_leaf_checked_ensures_0 :
    boot_mcu32.taut_obl_prop_sv39_make_leaf_checked_ensures_0 :=
  keel_discharge_sv39_make_leaf_checked_ensures_0

theorem keel_discharge_mcu32_x64_make_leaf_checked_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_make_leaf_checked_ensures_0 :=
  keel_discharge_x64_make_leaf_checked_ensures_0

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_checked_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_checked_ensures_0 :=
  keel_discharge_x64_idt_make_gate_lo_checked_ensures_0

theorem keel_discharge_mcu32_x64_idt_make_gate_lo_checked_ensures_1 :
    boot_mcu32.taut_obl_prop_x64_idt_make_gate_lo_checked_ensures_1 :=
  keel_discharge_x64_idt_make_gate_lo_checked_ensures_1

-- ============================================================================
-- Tier-3 Extreme Velocity Multi-Entry Exact Discharges (`boot_mcu32` & `boot_bare`)
-- ============================================================================

theorem keel_discharge_mcu32_bit_ctz64_ensures_0 :
    boot_mcu32.taut_obl_prop_bit_ctz64_ensures_0 :=
  keel_discharge_bit_ctz64_ensures_0

theorem keel_discharge_mcu32_bit_ctz64_ensures_1 :
    boot_mcu32.taut_obl_prop_bit_ctz64_ensures_1 :=
  keel_discharge_bit_ctz64_ensures_1

theorem keel_discharge_mcu32_bit_ctz64_ensures_2 :
    boot_mcu32.taut_obl_prop_bit_ctz64_ensures_2 :=
  keel_discharge_bit_ctz64_ensures_2

theorem keel_discharge_mcu32_bit_clz64_ensures_0 :
    boot_mcu32.taut_obl_prop_bit_clz64_ensures_0 :=
  keel_discharge_bit_clz64_ensures_0

theorem keel_discharge_mcu32_bit_clz64_ensures_1 :
    boot_mcu32.taut_obl_prop_bit_clz64_ensures_1 :=
  keel_discharge_bit_clz64_ensures_1

theorem keel_discharge_mcu32_bit_clz64_ensures_2 :
    boot_mcu32.taut_obl_prop_bit_clz64_ensures_2 :=
  keel_discharge_bit_clz64_ensures_2

theorem keel_discharge_mcu32_bit_msb64_ensures_0 :
    boot_mcu32.taut_obl_prop_bit_msb64_ensures_0 :=
  keel_discharge_bit_msb64_ensures_0

theorem keel_discharge_mcu32_bit_msb64_ensures_1 :
    boot_mcu32.taut_obl_prop_bit_msb64_ensures_1 :=
  keel_discharge_bit_msb64_ensures_1

theorem keel_discharge_mcu32_bit_msb64_ensures_2 :
    boot_mcu32.taut_obl_prop_bit_msb64_ensures_2 :=
  keel_discharge_bit_msb64_ensures_2

theorem keel_discharge_mcu32_bit_ctz16_ensures_0 :
    boot_mcu32.taut_obl_prop_bit_ctz16_ensures_0 :=
  keel_discharge_bit_ctz16_ensures_0

theorem keel_discharge_mcu32_bit_msb4_ensures_0 :
    boot_mcu32.taut_obl_prop_bit_msb4_ensures_0 :=
  keel_discharge_bit_msb4_ensures_0

theorem keel_discharge_mcu32_swar64_byte_eq_mask8_ensures_0 :
    boot_mcu32.taut_obl_prop_swar64_byte_eq_mask8_ensures_0 :=
  keel_discharge_swar64_byte_eq_mask8_ensures_0

theorem keel_discharge_mcu32_swar64_get_byte_ensures_0 :
    boot_mcu32.taut_obl_prop_swar64_get_byte_ensures_0 :=
  keel_discharge_swar64_get_byte_ensures_0

theorem keel_discharge_mcu32_bitmap4_find_first_free_ensures_0 :
    boot_mcu32.taut_obl_prop_bitmap4_find_first_free_ensures_0 :=
  keel_discharge_bitmap4_find_first_free_ensures_0

theorem keel_discharge_mcu32_bitmap4_find_first_free_ensures_1 :
    boot_mcu32.taut_obl_prop_bitmap4_find_first_free_ensures_1 :=
  keel_discharge_bitmap4_find_first_free_ensures_1

theorem keel_discharge_mcu32_sched_bitset_pick_prio_ensures_0 :
    boot_mcu32.taut_obl_prop_sched_bitset_pick_prio_ensures_0 :=
  keel_discharge_sched_bitset_pick_prio_ensures_0

theorem keel_discharge_mcu32_sched_bitset_rr_rotate16_ensures_0 :
    boot_mcu32.taut_obl_prop_sched_bitset_rr_rotate16_ensures_0 :=
  keel_discharge_sched_bitset_rr_rotate16_ensures_0

theorem keel_discharge_mcu32_sched_bitset_pick_tid_for_prio_ensures_0 :
    boot_mcu32.taut_obl_prop_sched_bitset_pick_tid_for_prio_ensures_0 :=
  keel_discharge_sched_bitset_pick_tid_for_prio_ensures_0

theorem keel_discharge_mcu32_SchedBitset_pick_tid_ensures_0 :
    boot_mcu32.taut_obl_prop_SchedBitset_pick_tid_ensures_0 := by
  intro self cur_tid
  exact keel_discharge_SchedBitset_pick_tid_ensures_0
    ⟨self.run_mask, self.l1, self.l2_0, self.l2_1, self.l2_2, self.l2_3, self.prio_lo, self.prio_hi⟩ cur_tid

theorem keel_discharge_mcu32_swar64_tail_bytes_ensures_0 :
    boot_mcu32.taut_obl_prop_swar64_tail_bytes_ensures_0 :=
  keel_discharge_swar64_tail_bytes_ensures_0

theorem keel_discharge_bare_bit_ctz64_ensures_0 :
    boot_bare.taut_obl_prop_bit_ctz64_ensures_0 :=
  keel_discharge_bit_ctz64_ensures_0

theorem keel_discharge_bare_bit_ctz64_ensures_1 :
    boot_bare.taut_obl_prop_bit_ctz64_ensures_1 :=
  keel_discharge_bit_ctz64_ensures_1

theorem keel_discharge_bare_bit_ctz64_ensures_2 :
    boot_bare.taut_obl_prop_bit_ctz64_ensures_2 :=
  keel_discharge_bit_ctz64_ensures_2

theorem keel_discharge_bare_bit_clz64_ensures_0 :
    boot_bare.taut_obl_prop_bit_clz64_ensures_0 :=
  keel_discharge_bit_clz64_ensures_0

theorem keel_discharge_bare_bit_clz64_ensures_1 :
    boot_bare.taut_obl_prop_bit_clz64_ensures_1 :=
  keel_discharge_bit_clz64_ensures_1

theorem keel_discharge_bare_bit_clz64_ensures_2 :
    boot_bare.taut_obl_prop_bit_clz64_ensures_2 :=
  keel_discharge_bit_clz64_ensures_2

theorem keel_discharge_bare_bit_msb64_ensures_0 :
    boot_bare.taut_obl_prop_bit_msb64_ensures_0 :=
  keel_discharge_bit_msb64_ensures_0

theorem keel_discharge_bare_bit_msb64_ensures_1 :
    boot_bare.taut_obl_prop_bit_msb64_ensures_1 :=
  keel_discharge_bit_msb64_ensures_1

theorem keel_discharge_bare_bit_msb64_ensures_2 :
    boot_bare.taut_obl_prop_bit_msb64_ensures_2 :=
  keel_discharge_bit_msb64_ensures_2

theorem keel_discharge_bare_bit_ctz16_ensures_0 :
    boot_bare.taut_obl_prop_bit_ctz16_ensures_0 :=
  keel_discharge_bit_ctz16_ensures_0

theorem keel_discharge_bare_bit_msb4_ensures_0 :
    boot_bare.taut_obl_prop_bit_msb4_ensures_0 :=
  keel_discharge_bit_msb4_ensures_0

theorem keel_discharge_bare_swar64_byte_eq_mask8_ensures_0 :
    boot_bare.taut_obl_prop_swar64_byte_eq_mask8_ensures_0 :=
  keel_discharge_swar64_byte_eq_mask8_ensures_0

theorem keel_discharge_bare_swar64_get_byte_ensures_0 :
    boot_bare.taut_obl_prop_swar64_get_byte_ensures_0 :=
  keel_discharge_swar64_get_byte_ensures_0

theorem keel_discharge_bare_bitmap4_find_first_free_ensures_0 :
    boot_bare.taut_obl_prop_bitmap4_find_first_free_ensures_0 :=
  keel_discharge_bitmap4_find_first_free_ensures_0

theorem keel_discharge_bare_bitmap4_find_first_free_ensures_1 :
    boot_bare.taut_obl_prop_bitmap4_find_first_free_ensures_1 :=
  keel_discharge_bitmap4_find_first_free_ensures_1

theorem keel_discharge_bare_sched_bitset_pick_prio_ensures_0 :
    boot_bare.taut_obl_prop_sched_bitset_pick_prio_ensures_0 :=
  keel_discharge_sched_bitset_pick_prio_ensures_0

theorem keel_discharge_bare_sched_bitset_rr_rotate16_ensures_0 :
    boot_bare.taut_obl_prop_sched_bitset_rr_rotate16_ensures_0 :=
  keel_discharge_sched_bitset_rr_rotate16_ensures_0

theorem keel_discharge_bare_sched_bitset_pick_tid_for_prio_ensures_0 :
    boot_bare.taut_obl_prop_sched_bitset_pick_tid_for_prio_ensures_0 :=
  keel_discharge_sched_bitset_pick_tid_for_prio_ensures_0

theorem keel_discharge_bare_SchedBitset_pick_tid_ensures_0 :
    boot_bare.taut_obl_prop_SchedBitset_pick_tid_ensures_0 := by
  intro self cur_tid
  exact keel_discharge_SchedBitset_pick_tid_ensures_0
    ⟨self.run_mask, self.l1, self.l2_0, self.l2_1, self.l2_2, self.l2_3, self.prio_lo, self.prio_hi⟩ cur_tid

theorem keel_discharge_bare_swar64_tail_bytes_ensures_0 :
    boot_bare.taut_obl_prop_swar64_tail_bytes_ensures_0 :=
  keel_discharge_swar64_tail_bytes_ensures_0

theorem keel_discharge_mcu32_smp_ticket_stress_expected_ensures_0 :
    boot_mcu32.taut_obl_prop_smp_ticket_stress_expected_ensures_0 :=
  keel_discharge_smp_ticket_stress_expected_ensures_0

theorem keel_discharge_mcu32_smp_ring_stress_expected_ensures_0 :
    boot_mcu32.taut_obl_prop_smp_ring_stress_expected_ensures_0 :=
  keel_discharge_smp_ring_stress_expected_ensures_0

theorem keel_discharge_mcu32_rv64_clint_msip_addr_ensures_1 :
    boot_mcu32.taut_obl_prop_rv64_clint_msip_addr_ensures_1 :=
  keel_discharge_rv64_clint_msip_addr_ensures_1

theorem keel_discharge_mcu32_a64_gicv2_sgir_target_word_ensures_0 :
    boot_mcu32.taut_obl_prop_a64_gicv2_sgir_target_word_ensures_0 :=
  keel_discharge_a64_gicv2_sgir_target_word_ensures_0

theorem keel_discharge_mcu32_x64_lapic_icr_hi_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_lapic_icr_hi_ensures_0 :=
  keel_discharge_x64_lapic_icr_hi_ensures_0

theorem keel_discharge_mcu32_x64_lapic_icr_lo_fixed_ipi_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_lapic_icr_lo_fixed_ipi_ensures_0 :=
  keel_discharge_x64_lapic_icr_lo_fixed_ipi_ensures_0

theorem keel_discharge_mcu32_x64_cpuid_logical_cpus_ensures_0 :
    boot_mcu32.taut_obl_prop_x64_cpuid_logical_cpus_ensures_0 :=
  keel_discharge_x64_cpuid_logical_cpus_ensures_0

theorem keel_discharge_bare_smp_ticket_stress_expected_ensures_0 :
    boot_bare.taut_obl_prop_smp_ticket_stress_expected_ensures_0 :=
  keel_discharge_smp_ticket_stress_expected_ensures_0

theorem keel_discharge_bare_smp_ring_stress_expected_ensures_0 :
    boot_bare.taut_obl_prop_smp_ring_stress_expected_ensures_0 :=
  keel_discharge_smp_ring_stress_expected_ensures_0





