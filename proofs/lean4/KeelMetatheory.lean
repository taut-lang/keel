/-
  Keel Microkernel — Tier 3 Machine-Checked Direct-Production Lean 4 Proofs
  =========================================================================
  Imports `TautSpecDefs` exported directly from `kernel/boot.taut` via
  `taut check kernel/boot.taut --target riscv64-freestanding --export-lean4`.

  ZERO detached models. ZERO `sorry`. ZERO `admit`. ZERO `native_decide`.
  ZERO custom axioms (`#print axioms` allowlist: `{propext, Classical.choice, Quot.sound}`).
-/

import TautSpecDefs
open boot

-- ============================================================================
-- Helper BitVec Lemmas (Pure Lean 4 Core Kernel, 0 Mathlib)
-- ============================================================================

private theorem bv_ofInt_not (x : Int) :
    BitVec.ofInt 64 (-x - 1) = ~~~(BitVec.ofInt 64 x) := by
  have h1 : BitVec.ofInt 64 (-x - 1) = -BitVec.ofInt 64 x - 1#64 := by
    rw [show (-x - 1 : Int) = -(x + 1) by omega]
    rw [BitVec.ofInt_neg, BitVec.ofInt_add]
    bv_omega
  rw [h1]
  bv_omega

private theorem tautBand_zero_iff (a b : Int) :
    tautBand a b = 0 ↔ (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = 0#64) := by
  dsimp only [tautBand]
  constructor
  · intro h
    have := congrArg (BitVec.ofInt 64) h
    rw [BitVec.ofInt_toInt] at this
    exact this
  · intro h
    rw [h]
    rfl

private theorem tautBand_nonneg_mask_le (x m : Int)
    (hm : 0 ≤ m ∧ m < ((2^63 : Nat) : Int)) :
    0 ≤ tautBand x m ∧ tautBand x m ≤ m := by
  dsimp only [tautBand]
  have hpow : (2^63 : Nat) < 2^64 := by decide
  have hm_nat : (BitVec.ofInt 64 m).toNat = m.toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have hle : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat ≤ (BitVec.ofInt 64 m).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hlt63 : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat < 2^63 := by omega
  rw [BitVec.toInt_eq_toNat_cond]
  have hcond : 2 * (BitVec.ofInt 64 x &&& BitVec.ofInt 64 m).toNat < 2^64 := by omega
  simp only [hcond, ite_true]
  omega

private theorem tautBand_eq_of_bv (a b c : Int)
    (hc : 0 ≤ c ∧ c < ((2^63 : Nat) : Int))
    (h : BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = BitVec.ofInt 64 c) :
    tautBand a b = c :=
  taut_bv_band_eq_int a b c hc h

private theorem bv_ofInt_zero_getLsbD (i : Nat) :
    (BitVec.ofInt 64 0).getLsbD i = false := by
  change (0#64 : BitVec 64).getLsbD i = false
  exact BitVec.getLsbD_zero

private theorem bv_ofInt_pow2_getLsbD (k i : Nat) (hk : k ≤ 63) :
    (BitVec.ofInt 64 ((2^k : Nat) : Int)).getLsbD i = decide (k = i) := by
  have h63 : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by omega) hk
  have hlt : 2^k < 2^64 := Nat.lt_of_le_of_lt h63 (by decide)
  have hmod : (((2^k : Nat) : Int) % ((2^64 : Nat) : Int)).toNat = 2^k := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]
    exact Int.toNat_natCast (2^k)
  rw [BitVec.getLsbD, BitVec.toNat_ofInt, hmod]
  exact Nat.testBit_two_pow

-- ============================================================================
-- 1. Capability Space Direct-Production Proofs (`kernel/cap.taut`)
-- ============================================================================

-- Pinned to `kernel/cap.taut::cap_attenuate_rights`
theorem keel_cap_attenuate_monotonic (parent requested : Int) :
    tautBand (cap_attenuate_rights parent requested) (-parent - 1) = 0 := by
  dsimp only [cap_attenuate_rights]
  rw [tautBand_zero_iff, taut_bv_ofInt_band, taut_bv_ofInt_band, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
             Bool.true_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 requested).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

-- Discharges `taut_obl_cap_attenuate_rights_ensures_1`
theorem keel_cap_attenuate_bounded (parent requested : Int) :
    tautBand (cap_attenuate_rights parent requested) (-63 - 1) = 0 := by
  dsimp only [cap_attenuate_rights]
  rw [tautBand_zero_iff, taut_bv_ofInt_band, taut_bv_ofInt_band, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
             Bool.true_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 requested).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

-- Pinned to `kernel/cap.taut::cap_has_rights`
theorem keel_cap_has_rights (held needed : Int) :
    cap_has_rights held needed = ((tautBand held needed) == needed) :=
  taut_obl_cap_has_rights_ensures_0 held needed

-- Pinned to `kernel/cap.taut::cap_pack_meta`
theorem keel_cap_pack_unpack_valid (valid : Bool) (kind rights : Int) :
    cap_meta_valid (cap_pack_meta valid kind rights) = valid := by
  dsimp only [cap_meta_valid, cap_pack_meta]
  have hbv :
      BitVec.ofInt 64 (tautBor (tautBor (if valid then 1 else 0) (tautShl (tautBand kind 255) 8))
        (tautShl (tautBand rights 63) 16)) &&& BitVec.ofInt 64 1 =
      BitVec.ofInt 64 (if valid then 1 else 0) := by
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h0 : i = 0
    · subst h0
      cases valid <;> rfl
    · have h1 : (BitVec.ofInt 64 1).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 0 i (by omega)
        have hne : ¬ (0 = i) := fun h => h0 h.symm
        simpa [hne] using this
      have h2 : (BitVec.ofInt 64 (if valid then 1 else 0)).getLsbD i = false := by
        cases valid
        · exact bv_ofInt_zero_getLsbD i
        · exact h1
      rw [h1, h2, Bool.and_false]
  have heq :
      tautBand (tautBor (tautBor (if valid then 1 else 0) (tautShl (tautBand kind 255) 8))
        (tautShl (tautBand rights 63) 16)) 1 = (if valid then 1 else 0) :=
    tautBand_eq_of_bv _ _ _ (by cases valid <;> omega) hbv
  rw [heq]
  cases valid <;> rfl

theorem keel_cap_pack_unpack_kind (valid : Bool) (kind rights : Int) :
    cap_meta_kind (cap_pack_meta valid kind rights) = tautBand kind 255 := by
  dsimp only [cap_meta_kind, cap_pack_meta]
  apply taut_bv_band_eq_band
  rw [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_bor, taut_bv_ofInt_shl,
      taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 255).getLsbD i = decide (i < 8) :=
    taut_bv_mask_getLsbD 8 i (by omega)
  by_cases hi8 : i < 8
  · have hlt64 : (8 : Int).toNat + i < 64 := by omega
    have hv_zero : (BitVec.ofInt 64 (if valid then 1 else 0)).getLsbD (8 + i) = false := by
      cases valid
      · exact bv_ofInt_zero_getLsbD (8 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (8 + i) (by omega) (by omega) (by omega)
    have hlt16 : (8 : Int).toNat + i < (16 : Int).toNat := by omega
    have hge8 : ¬ ((8 : Int).toNat + i < (8 : Int).toNat) := by omega
    have hsub : (8 : Int).toNat + i - (8 : Int).toNat = i := by omega
    have h8i : (8 : Int).toNat + i = 8 + i := by omega
    simp only [hlt64, hlt16, hge8, hsub, hmask, hi8, decide_true, decide_false,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
               Bool.and_true, Bool.and_false, Bool.or_false]
    rw [h8i, hv_zero, Bool.false_or]
  · simp only [hmask, hi8, decide_false, Bool.and_false]

theorem keel_cap_pack_unpack_rights (valid : Bool) (kind rights : Int) :
    cap_meta_rights (cap_pack_meta valid kind rights) = tautBand rights 63 := by
  dsimp only [cap_meta_rights, cap_pack_meta]
  apply taut_bv_band_eq_band
  rw [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_bor, taut_bv_ofInt_shl,
      taut_bv_ofInt_shl, taut_bv_ofInt_band, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 63).getLsbD i = decide (i < 6) :=
    taut_bv_mask_getLsbD 6 i (by omega)
  by_cases hi6 : i < 6
  · have hlt64 : (16 : Int).toNat + i < 64 := by omega
    have hv_zero : (BitVec.ofInt 64 (if valid then 1 else 0)).getLsbD (16 + i) = false := by
      cases valid
      · exact bv_ofInt_zero_getLsbD (16 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (16 + i) (by omega) (by omega) (by omega)
    have hk_zero : (BitVec.ofInt 64 255).getLsbD (8 + i) = false := by
      have := taut_bv_mask_getLsbD 8 (8 + i) (by omega)
      simpa [show ¬ (8 + i < 8) by omega] using this
    have hge8 : ¬ ((16 : Int).toNat + i < (8 : Int).toNat) := by omega
    have hge16 : ¬ ((16 : Int).toNat + i < (16 : Int).toNat) := by omega
    have hsub8 : (16 : Int).toNat + i - (8 : Int).toNat = 8 + i := by omega
    have hsub16 : (16 : Int).toNat + i - (16 : Int).toNat = i := by omega
    have h16i : (16 : Int).toNat + i = 16 + i := by omega
    simp only [hlt64, hge8, hge16, hsub8, hsub16, hmask, hi6, decide_true, decide_false,
               Bool.not_false, Bool.true_and, Bool.and_true]
    rw [h16i, hv_zero, hk_zero, Bool.and_false, Bool.false_or, Bool.false_or]
  · simp only [hmask, hi6, decide_false, Bool.and_false]

-- Compositional Metatheorem: Multi-Hop Capability Derivation Transitivity
def deriveChain (root : Int) : List Int → Int
  | [] => root
  | req :: rest => deriveChain (cap_attenuate_rights root req) rest

private theorem derive_step_subset (parent child req : Int)
    (hsub : tautBand child (-parent - 1) = 0) :
    tautBand (cap_attenuate_rights child req) (-parent - 1) = 0 := by
  dsimp only [cap_attenuate_rights]
  rw [tautBand_zero_iff] at hsub ⊢
  rw [bv_ofInt_not] at hsub
  rw [taut_bv_ofInt_band, taut_bv_ofInt_band, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbi := congrArg (fun bv => bv.getLsbD i) hsub
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
             Bool.true_and] at hbi ⊢
  cases hc : (BitVec.ofInt 64 child).getLsbD i <;>
    cases hp : (BitVec.ofInt 64 parent).getLsbD i <;>
    simp [hc, hp] at hbi ⊢

private theorem deriveChain_preserves_subset (root cur : Int) (reqs : List Int)
    (hsub : tautBand cur (-root - 1) = 0) :
    tautBand (deriveChain cur reqs) (-root - 1) = 0 := by
  induction reqs generalizing cur with
  | nil => exact hsub
  | cons r rs ih =>
    exact ih (cap_attenuate_rights cur r) (derive_step_subset root cur r hsub)

theorem keel_cap_derive_chain_monotonic (root : Int) (reqs : List Int) :
    tautBand (deriveChain root reqs) (-root - 1) = 0 := by
  apply deriveChain_preserves_subset root root reqs
  rw [tautBand_zero_iff, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
             Bool.true_and]
  cases (BitVec.ofInt 64 root).getLsbD i <;> rfl

-- Pinned to `kernel/cap.taut::cap_owner_matches` (KEEL-02: Per-task CSpace isolation!)
theorem keel_cap_owner_scoped_sound (slot_owner caller_tid : Int) :
    cap_owner_matches slot_owner caller_tid = true ↔
    (slot_owner < 16 ∧ slot_owner = caller_tid) := by
  dsimp only [cap_owner_matches]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

theorem keel_cap_owner_rejects_cross_task (slot_owner caller_tid : Int)
    (hne : slot_owner ≠ caller_tid) :
    cap_owner_matches slot_owner caller_tid = false := by
  dsimp only [cap_owner_matches]
  simp [hne]

-- ============================================================================
-- 2. Physical Frame Allocator Direct-Production & Inductive Proofs (`kernel/frame.taut`)
-- ============================================================================

-- Pinned to `kernel/frame.taut::frame_word_idx`
theorem keel_frame_word_idx_bounds (idx : Int) (h : idx ≥ 0 ∧ idx < 256) :
    frame_word_idx idx ≥ 0 ∧ frame_word_idx idx < 4 :=
  taut_obl_frame_word_idx_ensures_0 idx h

-- Pinned to `kernel/frame.taut::frame_bit_pos`
theorem keel_frame_bit_pos_bounds (idx : Int) (h : idx ≥ 0 ∧ idx < 256) :
    frame_bit_pos idx ≥ 0 ∧ frame_bit_pos idx < 64 :=
  taut_obl_frame_bit_pos_ensures_0 idx h

-- Pinned to `kernel/frame.taut::frame_conservation_ok`
theorem keel_frame_conservation (free_n used_n total_n : Int)
    (h0 : total_n ≥ 0 ∧ total_n ≤ 256)
    (h1 : free_n ≥ 0 ∧ free_n ≤ 256)
    (h2 : used_n ≥ 0 ∧ used_n ≤ 256) :
    frame_conservation_ok free_n used_n total_n = ((free_n + used_n) == total_n) :=
  taut_obl_frame_conservation_ok_ensures_0 free_n used_n total_n h0 h1 h2

-- Pinned to `kernel/frame.taut::frame_alloc_next_free`
theorem keel_frame_alloc_preserves_conservation (free_n used_n total_n : Int)
    (h0 : total_n > 0 ∧ total_n ≤ 256)
    (h1 : (free_n > 0 ∧ used_n ≥ 0) ∧ free_n + used_n = total_n) :
    frame_alloc_next_free free_n used_n total_n ≥ 0 ∧
    frame_alloc_next_free free_n used_n total_n + (used_n + 1) = total_n :=
  taut_obl_frame_alloc_next_free_ensures_0 free_n used_n total_n h0 h1

-- Pinned to `kernel/frame.taut::frame_free_next_free`
theorem keel_frame_free_preserves_conservation (free_n used_n total_n : Int)
    (h0 : total_n > 0 ∧ total_n ≤ 256)
    (h1 : ((free_n ≥ 0 ∧ free_n < 256) ∧ used_n > 0) ∧ free_n + used_n = total_n) :
    frame_free_next_free free_n used_n total_n ≤ total_n ∧
    frame_free_next_free free_n used_n total_n + (used_n - 1) = total_n :=
  taut_obl_frame_free_next_free_ensures_0 free_n used_n total_n h0 h1

-- Compositional Metatheorem: Inductive Frame Conservation Across Arbitrary Alloc/Free Traces
inductive FrameOp where
  | alloc
  | free

structure FrameAcct where
  total : Int
  free  : Int
  used  : Int

def frameStep (st : FrameAcct) (op : FrameOp) : FrameAcct :=
  match op with
  | FrameOp.alloc =>
      if st.free > 0 then
        { st with free := frame_alloc_next_free st.free st.used st.total, used := st.used + 1 }
      else st
  | FrameOp.free =>
      if st.used > 0 ∧ st.free < st.total then
        { st with free := frame_free_next_free st.free st.used st.total, used := st.used - 1 }
      else st

def frameRun (st : FrameAcct) : List FrameOp → FrameAcct
  | [] => st
  | op :: rest => frameRun (frameStep st op) rest

theorem keel_frame_trace_conservation (st : FrameAcct) (ops : List FrameOp)
    (htot : 0 < st.total ∧ st.total ≤ 256)
    (hfree : 0 ≤ st.free) (hused : 0 ≤ st.used)
    (hcons : st.free + st.used = st.total) :
    let st' := frameRun st ops
    st'.total = st.total ∧ 0 ≤ st'.free ∧ 0 ≤ st'.used ∧
    frame_conservation_ok st'.free st'.used st'.total = true := by
  induction ops generalizing st with
  | nil =>
    dsimp only [frameRun, frame_conservation_ok]
    refine ⟨rfl, hfree, hused, ?_⟩
    simp [hcons]
  | cons op rest ih =>
    dsimp only [frameRun]
    cases op with
    | alloc =>
      dsimp only [frameStep]
      split
      · next hpos =>
        have hstep := keel_frame_alloc_preserves_conservation st.free st.used st.total
          htot ⟨⟨hpos, hused⟩, hcons⟩
        exact ih { st with free := frame_alloc_next_free st.free st.used st.total, used := st.used + 1 }
          htot hstep.1 (by dsimp; omega) hstep.2
      · exact ih st htot hfree hused hcons
    | free =>
      dsimp only [frameStep]
      split
      · next hcond =>
        have hstep := keel_frame_free_preserves_conservation st.free st.used st.total
          htot ⟨⟨⟨hfree, by omega⟩, hcond.1⟩, hcons⟩
        have hpos_free : 0 ≤ frame_free_next_free st.free st.used st.total := by
          dsimp only [frame_free_next_free]; omega
        exact ih { st with free := frame_free_next_free st.free st.used st.total, used := st.used - 1 }
          htot hpos_free (by dsimp; omega) hstep.2
      · exact ih st htot hfree hused hcons

-- ============================================================================
-- 3. MMU Sv39 & AArch64 W^X Direct-Production Proofs (`kernel/mmu.taut`)
-- ============================================================================

-- Pinned to `kernel/mmu.taut::wx_policy_ok`
theorem keel_wx_policy_sound (writable executable : Bool) :
    wx_policy_ok writable executable = (!(writable && executable)) :=
  taut_obl_wx_policy_ok_ensures_0 writable executable

-- Pinned to `kernel/mmu.taut::is_page_aligned`
theorem keel_page_aligned_sound (addr : Int) :
    is_page_aligned addr = ((tautBand addr 4095) == 0) :=
  taut_obl_is_page_aligned_ensures_0 addr

-- Pinned to `kernel/mmu.taut::sv39_vpn0_raw`
theorem keel_sv39_vpn0_bounds (va : Int) :
    sv39_vpn0_raw va ≤ 511 :=
  (tautBand_nonneg_mask_le (tautUshr va 12) 511 (by omega)).2

-- Pinned to `kernel/mmu.taut::sv39_vpn1_raw`
theorem keel_sv39_vpn1_bounds (va : Int) :
    sv39_vpn1_raw va ≤ 511 :=
  (tautBand_nonneg_mask_le (tautUshr va 21) 511 (by omega)).2

-- Pinned to `kernel/mmu.taut::sv39_vpn2_raw`
theorem keel_sv39_vpn2_bounds (va : Int) :
    sv39_vpn2_raw va ≤ 511 :=
  (tautBand_nonneg_mask_le (tautUshr va 30) 511 (by omega)).2

-- Discharges `taut_obl_sv39_vpn{0,1,2}_ensures_0`
theorem keel_sv39_vpn0_wrapper_bounds (va : Int) : sv39_vpn0 va ≤ 511 :=
  keel_sv39_vpn0_bounds va

theorem keel_sv39_vpn1_wrapper_bounds (va : Int) : sv39_vpn1 va ≤ 511 :=
  keel_sv39_vpn1_bounds va

theorem keel_sv39_vpn2_wrapper_bounds (va : Int) : sv39_vpn2 va ≤ 511 :=
  keel_sv39_vpn2_bounds va

private theorem sv39_leaf_bit2 (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 4 = (if w then 4 else 0) := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases w <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h2 : i = 2
  · subst h2
    cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · have hm : (BitVec.ofInt 64 4).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 2 i (by omega)
      have hne : ¬ (2 = i) := fun h => h2 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if w then 4 else 0)).getLsbD i = false := by
      cases w
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem sv39_leaf_bit3 (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 8 = (if x then 8 else 0) := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases x <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h3 : i = 3
  · subst h3
    cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · have hm : (BitVec.ofInt 64 8).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 3 i (by omega)
      have hne : ¬ (3 = i) := fun h => h3 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if x then 8 else 0)).getLsbD i = false := by
      cases x
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

-- Pinned to `kernel/mmu.taut::sv39_make_leaf_raw`
theorem keel_sv39_make_leaf_wx (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (_hwr : ¬ (w ∧ ¬ r)) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 4 = 0 ∨
    tautBand (sv39_make_leaf_raw ppn r w x u) 8 = 0 := by
  rw [sv39_leaf_bit2, sv39_leaf_bit3]
  cases w <;> cases x
  · left; rfl
  · left; rfl
  · right; rfl
  · exfalso; exact hwx ⟨rfl, rfl⟩

-- Pinned to `kernel/mmu.taut::sv39_raw_is_wx_safe`
theorem keel_sv39_raw_wx_check (raw : Int) :
    sv39_raw_is_wx_safe raw =
    (((tautBand raw 4) == 0) || ((tautBand raw 8) == 0)) := by
  dsimp only [sv39_raw_is_wx_safe]
  by_cases h4 : tautBand raw 4 = 0 <;> by_cases h8 : tautBand raw 8 = 0 <;>
    simp [bne, h4, h8]

-- Compositional Metatheorem: Every Sv39 leaf constructed under W^X passes `sv39_raw_is_wx_safe`
theorem keel_sv39_make_leaf_passes_wx_check (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) :
    sv39_raw_is_wx_safe (sv39_make_leaf_raw ppn r w x u) = true := by
  rw [keel_sv39_raw_wx_check]
  rcases keel_sv39_make_leaf_wx ppn r w x u hwx hwr with h4 | h8
  · simp [h4]
  · simp [h8]

-- Compositional Metatheorem: Sv39 PPN round-trip extraction
theorem keel_sv39_make_leaf_ppn_roundtrip (ppn : Int) (r w x u : Bool) :
    sv39_raw_ppn (sv39_make_leaf_raw ppn r w x u) = tautBand ppn 17592186044415 := by
  dsimp only [sv39_raw_ppn, sv39_make_leaf_raw]
  apply taut_bv_band_eq_band
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 17592186044415).getLsbD i = decide (i < 44) :=
    taut_bv_mask_getLsbD 44 i (by omega)
  by_cases hi44 : i < 44
  · have hlt64 : (10 : Int).toNat + i < 64 := by omega
    have hz1 : (BitVec.ofInt 64 1).getLsbD (10 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (10 + i) (by omega) (by omega) (by omega)
    have hzr : (BitVec.ofInt 64 (if r then 1 else 0)).getLsbD (9 + i) = false := by
      cases r
      · exact bv_ofInt_zero_getLsbD (9 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (9 + i) (by omega) (by omega) (by omega)
    have hzw2 : (BitVec.ofInt 64 (if w then 1 else 0)).getLsbD (8 + i) = false := by
      cases w
      · exact bv_ofInt_zero_getLsbD (8 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (8 + i) (by omega) (by omega) (by omega)
    have hzx : (BitVec.ofInt 64 (if x then 1 else 0)).getLsbD (7 + i) = false := by
      cases x
      · exact bv_ofInt_zero_getLsbD (7 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (7 + i) (by omega) (by omega) (by omega)
    have hzu : (BitVec.ofInt 64 (if u then 1 else 0)).getLsbD (6 + i) = false := by
      cases u
      · exact bv_ofInt_zero_getLsbD (6 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (6 + i) (by omega) (by omega) (by omega)
    have hza : (BitVec.ofInt 64 1).getLsbD (4 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (4 + i) (by omega) (by omega) (by omega)
    have hzw7 : (BitVec.ofInt 64 (if w then 1 else 0)).getLsbD (3 + i) = false := by
      cases w
      · exact bv_ofInt_zero_getLsbD (3 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (3 + i) (by omega) (by omega) (by omega)
    have h10 : (10 : Int).toNat + i = 10 + i := by omega
    simp only [hlt64, hmask, hi44, decide_true, decide_false,
               show ¬ ((10 : Int).toNat + i < (1 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (2 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (3 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (4 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (6 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (7 : Int).toNat) by omega,
               show ¬ ((10 : Int).toNat + i < (10 : Int).toNat) by omega,
               show (10 : Int).toNat + i - (1 : Int).toNat = 9 + i by omega,
               show (10 : Int).toNat + i - (2 : Int).toNat = 8 + i by omega,
               show (10 : Int).toNat + i - (3 : Int).toNat = 7 + i by omega,
               show (10 : Int).toNat + i - (4 : Int).toNat = 6 + i by omega,
               show (10 : Int).toNat + i - (6 : Int).toNat = 4 + i by omega,
               show (10 : Int).toNat + i - (7 : Int).toNat = 3 + i by omega,
               show (10 : Int).toNat + i - (10 : Int).toNat = i by omega,
               Bool.not_false, Bool.true_and, Bool.and_true]
    rw [h10, hz1, hzr, hzw2, hzx, hzu, hza, hzw7]
    simp only [Bool.false_or]
  · simp only [hmask, hi44, decide_false, Bool.and_false]

private theorem a64_leaf_bit7 (ppn : Int) (writable executable user : Bool) :
    tautBand (a64_make_leaf_raw ppn writable executable user) 128 = (if writable then 0 else 128) := by
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases writable <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h7 : i = 7
  · subst h7
    cases writable <;> cases executable <;> cases user <;> rfl
  · have hm : (BitVec.ofInt 64 128).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 7 i (by omega)
      have hne : ¬ (7 = i) := fun h => h7 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if writable then 0 else 128)).getLsbD i = false := by
      cases writable
      · exact hm
      · exact bv_ofInt_zero_getLsbD i
    rw [hm, hrhs, Bool.and_false]

private theorem a64_leaf_nx_bits (ppn : Int) (writable executable user : Bool) :
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable user) 53) 3 =
    (if !executable then 3 else if user then 1 else 2) := by
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases executable <;> cases user <;> omega)
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) :=
    taut_bv_mask_getLsbD 2 i (by omega)
  by_cases hi2 : i < 2
  · have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · cases writable <;> cases executable <;> cases user <;> simp <;> decide
    · cases writable <;> cases executable <;> cases user <;> simp <;> decide
  · have hrhs : (BitVec.ofInt 64 (if !executable then 3 else if user then 1 else 2)).getLsbD i = false := by
      cases executable <;> cases user
      · simpa [hi2] using hmask
      · simpa [hi2] using hmask
      · exact taut_bv_getLsbD_ofInt_zero 2 2 i (by decide) (by omega) (by omega)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 i (by decide) (by omega) (by omega)
    simp only [hmask, hi2, decide_false, Bool.and_false, hrhs]

-- Pinned to `kernel/mmu.taut::a64_make_leaf_raw`
theorem keel_a64_make_leaf_wx (ppn : Int) (writable executable user : Bool)
    (hwx : ¬ (writable ∧ executable)) :
    tautBand (a64_make_leaf_raw ppn writable executable user) 128 ≠ 0 ∨
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable user) 53) 3 = 3 := by
  rw [a64_leaf_bit7, a64_leaf_nx_bits]
  cases writable <;> cases executable
  · left; decide
  · left; decide
  · right; rfl
  · exfalso; exact hwx ⟨rfl, rfl⟩

-- Compositional M1 Metatheorem: EVERY AArch64 user page enforces PXN=1 (EL1 NEVER executes EL0 code!)
theorem keel_a64_user_page_pxn_enforced (ppn : Int) (writable executable : Bool) :
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable true) 53) 1 = 1 := by
  have h := a64_leaf_nx_bits ppn writable executable true
  have hbv : BitVec.ofInt 64 (tautUshr (a64_make_leaf_raw ppn writable executable true) 53) &&&
      BitVec.ofInt 64 1 = BitVec.ofInt 64 1 := by
    have h3 : BitVec.ofInt 64 (tautBand (tautUshr (a64_make_leaf_raw ppn writable executable true) 53) 3) &&&
        BitVec.ofInt 64 1 = BitVec.ofInt 64 1 := by
      rw [h]; cases executable <;> decide
    rw [taut_bv_ofInt_band] at h3
    rw [BitVec.and_assoc] at h3
    simpa [show BitVec.ofInt 64 3 &&& BitVec.ofInt 64 1 = BitVec.ofInt 64 1 from rfl] using h3
  exact tautBand_eq_of_bv _ _ _ (by omega) hbv

-- Compositional M1 Metatheorem: EVERY AArch64 kernel page enforces UXN=1 (EL0 NEVER executes EL1 code!)
theorem keel_a64_kernel_page_uxn_enforced (ppn : Int) (writable executable : Bool) :
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable false) 53) 2 = 2 := by
  have h := a64_leaf_nx_bits ppn writable executable false
  have hbv : BitVec.ofInt 64 (tautUshr (a64_make_leaf_raw ppn writable executable false) 53) &&&
      BitVec.ofInt 64 2 = BitVec.ofInt 64 2 := by
    have h3 : BitVec.ofInt 64 (tautBand (tautUshr (a64_make_leaf_raw ppn writable executable false) 53) 3) &&&
        BitVec.ofInt 64 2 = BitVec.ofInt 64 2 := by
      rw [h]; cases executable <;> decide
    rw [taut_bv_ofInt_band] at h3
    rw [BitVec.and_assoc] at h3
    simpa [show BitVec.ofInt 64 3 &&& BitVec.ofInt 64 2 = BitVec.ofInt 64 2 from rfl] using h3
  exact tautBand_eq_of_bv _ _ _ (by omega) hbv

-- Pinned to `kernel/mmu.taut::a64_raw_is_wx_safe`
theorem keel_a64_raw_wx_check (raw : Int) :
    a64_raw_is_wx_safe raw =
    (((tautBand raw 128) != 0) || ((tautBand (tautUshr raw 53) 3) == 3)) :=
  rfl

-- Compositional Metatheorem: Every AArch64 leaf constructed under W^X passes `a64_raw_is_wx_safe`
theorem keel_a64_make_leaf_passes_wx_check (ppn : Int) (writable executable user : Bool)
    (hwx : ¬ (writable ∧ executable)) :
    a64_raw_is_wx_safe (a64_make_leaf_raw ppn writable executable user) = true := by
  rw [keel_a64_raw_wx_check]
  rcases keel_a64_make_leaf_wx ppn writable executable user hwx with hro | hnx
  · simp [hro]
  · simp [hnx]

-- Compositional Metatheorem: AArch64 OA/PPN round-trip extraction
theorem keel_a64_make_leaf_ppn_roundtrip (ppn : Int) (writable executable user : Bool) :
    a64_raw_ppn (a64_make_leaf_raw ppn writable executable user) = tautBand ppn 68719476735 := by
  dsimp only [a64_raw_ppn, a64_make_leaf_raw]
  apply taut_bv_band_eq_band
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 68719476735).getLsbD i = decide (i < 36) :=
    taut_bv_mask_getLsbD 36 i (by omega)
  by_cases hi36 : i < 36
  · have hlt64 : (12 : Int).toNat + i < 64 := by omega
    have hz3 : (BitVec.ofInt 64 3).getLsbD (12 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 3 2 (12 + i) (by omega) (by omega) (by omega)
    have hzap : (BitVec.ofInt 64 (tautBor (if writable then 0 else 2) (if user then 1 else 0))).getLsbD (6 + i) = false := by
      cases writable <;> cases user <;>
        exact taut_bv_getLsbD_ofInt_zero _ 2 (6 + i) (by decide) (by omega) (by omega)
    have hzsh : (BitVec.ofInt 64 3).getLsbD (4 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 3 2 (4 + i) (by omega) (by omega) (by omega)
    have hzaf : (BitVec.ofInt 64 1).getLsbD (2 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (2 + i) (by omega) (by omega) (by omega)
    have hzng : (BitVec.ofInt 64 (if user then 1 else 0)).getLsbD (1 + i) = false := by
      cases user
      · exact bv_ofInt_zero_getLsbD (1 + i)
      · exact taut_bv_getLsbD_ofInt_zero 1 1 (1 + i) (by omega) (by omega) (by omega)
    have h12 : (12 : Int).toNat + i = 12 + i := by omega
    simp only [hlt64, hmask, hi36, decide_true, decide_false,
               show ¬ ((12 : Int).toNat + i < (6 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (8 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (10 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (11 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (12 : Int).toNat) by omega,
               show (12 : Int).toNat + i < (53 : Int).toNat by omega,
               show (12 : Int).toNat + i < (54 : Int).toNat by omega,
               show (12 : Int).toNat + i - (6 : Int).toNat = 6 + i by omega,
               show (12 : Int).toNat + i - (8 : Int).toNat = 4 + i by omega,
               show (12 : Int).toNat + i - (10 : Int).toNat = 2 + i by omega,
               show (12 : Int).toNat + i - (11 : Int).toNat = 1 + i by omega,
               show (12 : Int).toNat + i - (12 : Int).toNat = i by omega,
               Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
               Bool.and_true, Bool.or_false]
    rw [h12, hz3, hzap, hzsh, hzaf, hzng]
    simp only [Bool.false_or]
  · simp only [hmask, hi36, decide_false, Bool.and_false]

-- ============================================================================
-- 4. Scheduler & IPC Direct-Production Proofs (`kernel/ipc.taut`)
-- ============================================================================

-- Pinned to `kernel/ipc.taut::sched_advance_rr`
theorem keel_sched_rr_bounds (cur count : Int)
    (h : ((count > 0 ∧ count ≤ 16) ∧ cur ≥ 0) ∧ cur < count) :
    sched_advance_rr cur count ≥ 0 ∧ sched_advance_rr cur count < count :=
  taut_obl_sched_advance_rr_ensures_0 cur count h

-- Pinned to `kernel/ipc.taut::ipc_msg_checksum`
theorem keel_ipc_checksum_deterministic (m0 m1 m2 m3 : Int) :
    ipc_msg_checksum m0 m1 m2 m3 =
    tautBxor
      (tautWrapAdd m0 (tautWrapMul m1 31))
      (tautWrapAdd (tautWrapMul m2 131) (tautWrapMul m3 1009)) := rfl

-- ============================================================================
-- 5. M1 Hardware Virtual Memory, Bitfield `.raw()` Equivalence & Syscall Gate Proofs
-- ============================================================================

-- Pinned to `kernel/mmu.taut::addr_ranges_disjoint`
theorem keel_addr_ranges_disjoint_sound (a0 a1 b0 b1 : Int) :
    addr_ranges_disjoint a0 a1 b0 b1 =
    (((decide (a0 ≤ a1)) && (decide (b0 ≤ b1))) && ((decide (a1 ≤ b0)) || (decide (b1 ≤ a0)))) :=
  taut_obl_addr_ranges_disjoint_ensures_0 a0 a1 b0 b1

-- Pinned to `kernel/mmu.taut::user_buf_in_range`
theorem keel_user_buf_in_range_sound (ptr len lo hi : Int) :
    (¬ (user_buf_in_range ptr len lo hi = true)) ∨ ((ptr ≥ lo ∧ ptr ≤ hi) ∧ (ptr + len ≤ hi)) := by
  by_cases h : user_buf_in_range ptr len lo hi = true
  · right
    dsimp only [user_buf_in_range] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · left; exact h

-- Compositional M1 Metatheorem: Any validated user buffer in disjoint user range is strictly outside kernel RAM!
theorem keel_user_buf_disjoint_from_kernel (k0 k1 u0 u1 ptr len : Int)
    (hdisj : addr_ranges_disjoint k0 k1 u0 u1 = true)
    (hin : user_buf_in_range ptr len u0 u1 = true)
    (_hlen : 0 < len) :
    ptr + len ≤ k0 ∨ k1 ≤ ptr := by
  have h1 := keel_user_buf_in_range_sound ptr len u0 u1
  rcases h1 with hnot | ⟨⟨hlo, hhi⟩, hsum⟩
  · exact absurd hin hnot
  · dsimp only [addr_ranges_disjoint] at hdisj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdisj
    rcases hdisj with ⟨⟨_, _⟩, hle | hge⟩
    · right; omega
    · left; omega

-- Pinned to `kernel/mmu.taut::sv39_make_branch_raw`
theorem keel_sv39_branch_nonleaf (next_table_pa : Int) :
    tautBand (sv39_make_branch_raw next_table_pa) 15 = 1 :=
  taut_obl_sv39_make_branch_raw_ensures_0 next_table_pa

-- Pinned to `kernel/mmu.taut::a64_make_table_raw`
theorem keel_a64_table_desc_valid (next_table_pa : Int) :
    tautBand (a64_make_table_raw next_table_pa) 3 = 3 :=
  taut_obl_a64_make_table_raw_ensures_0 next_table_pa

-- Pinned to `kernel/mmu.taut::a64_make_device_leaf_raw` (EL1-only, PXN=1 & UXN=1)
theorem keel_a64_device_leaf_nx (ppn : Int) :
    tautBand (tautUshr (a64_make_device_leaf_raw ppn) 53) 3 = 3 ∧
    tautBand (a64_make_device_leaf_raw ppn) 64 = 0 := by
  constructor
  · dsimp only [a64_make_device_leaf_raw]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_ushr]
    repeat rw [taut_bv_ofInt_bor]
    repeat rw [taut_bv_ofInt_shl]
    rw [taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
               BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hmask : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) :=
      taut_bv_mask_getLsbD 2 i (by omega)
    by_cases hi2 : i < 2
    · have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl <;> simp <;> decide
    · simp only [hmask, hi2, decide_false, Bool.and_false]
  · dsimp only [a64_make_device_leaf_raw]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    repeat rw [taut_bv_ofInt_bor]
    repeat rw [taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h6 : i = 6
    · subst h6; rfl
    · have hm : (BitVec.ofInt 64 64).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 6 i (by omega)
        have hne : ¬ (6 = i) := fun h => h6 h.symm
        simpa [hne] using this
      rw [hm, bv_ofInt_zero_getLsbD i, Bool.and_false]

private theorem bv_and_mask_twice (x m : BitVec 64) : (x &&& m) &&& m = x &&& m := by
  rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv_or_pull_l (a p b : BitVec 64) : (a ||| p) ||| b = p ||| (a ||| b) := by
  rw [BitVec.or_comm a p, BitVec.or_assoc]

private theorem bv_or_pull_r (a p b : BitVec 64) : a ||| (p ||| b) = p ||| (a ||| b) := by
  rw [← BitVec.or_assoc, BitVec.or_comm a p, BitVec.or_assoc]

-- Pinned to `kernel/mmu.taut::sv39_pte_record_raw` (DEF-71: bitfield `.raw()` == `sv39_make_leaf_raw`!)
theorem keel_sv39_record_raw_eq_leaf (ppn : Int) (r w x u : Bool) :
    sv39_pte_record_raw ppn r w x u = sv39_make_leaf_raw ppn r w x u := by
  dsimp only [sv39_pte_record_raw, sv39_make_leaf_raw, Sv39Pte.raw]
  change (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt =
         (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt
  congr 1
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  repeat rw [taut_bv_ofInt_band]
  rw [bv_and_mask_twice]
  generalize ((BitVec.ofInt 64 ppn &&& BitVec.ofInt 64 17592186044415) <<< (10 : Int).toNat) = p
  rw [bv_or_pull_l _ p, BitVec.or_comm _ p]
  cases r <;> cases w <;> cases x <;> cases u <;> exact congrArg (p ||| ·) rfl

-- Discharges `taut_obl_sv39_pte_record_raw_ensures_0` directly via `keel_sv39_record_raw_eq_leaf`!
theorem keel_sv39_record_raw_wx (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) :
    tautBand (sv39_pte_record_raw ppn r w x u) 4 = 0 ∨
    tautBand (sv39_pte_record_raw ppn r w x u) 8 = 0 := by
  rw [keel_sv39_record_raw_eq_leaf]
  exact keel_sv39_make_leaf_wx ppn r w x u hwx hwr

-- Pinned to `kernel/mmu.taut::a64_pte_record_raw` (DEF-71: bitfield `.raw()` == `a64_make_leaf_raw`!)
theorem keel_a64_record_raw_eq_leaf (ppn : Int) (writable executable user : Bool) :
    a64_pte_record_raw ppn writable executable user = a64_make_leaf_raw ppn writable executable user := by
  dsimp only [a64_pte_record_raw, a64_make_leaf_raw, A64Pte.raw]
  change (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt =
         (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt
  congr 1
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  repeat rw [taut_bv_ofInt_band]
  rw [bv_and_mask_twice]
  generalize ((BitVec.ofInt 64 ppn &&& BitVec.ofInt 64 68719476735) <<< (12 : Int).toNat) = p
  -- Pull `p` to the outermost left operand on BOTH LHS and RHS!
  rw [bv_or_pull_l _ p, BitVec.or_assoc p, BitVec.or_assoc p, BitVec.or_assoc p]
  rw [bv_or_pull_l _ p, BitVec.or_assoc p, bv_or_pull_r _ p]
  cases writable <;> cases executable <;> cases user <;> exact congrArg (p ||| ·) rfl

-- Discharges `taut_obl_a64_pte_record_raw_ensures_0` directly via `keel_a64_record_raw_eq_leaf`!
theorem keel_a64_record_raw_wx (ppn : Int) (writable executable user : Bool)
    (hwx : ¬ (writable ∧ executable)) :
    tautBand (a64_pte_record_raw ppn writable executable user) 128 ≠ 0 ∨
    tautBand (tautUshr (a64_pte_record_raw ppn writable executable user) 53) 3 = 3 := by
  rw [keel_a64_record_raw_eq_leaf]
  exact keel_a64_make_leaf_wx ppn writable executable user hwx

-- Pinned to `kernel/trap.taut::syscall_needed_right`
theorem keel_syscall_needed_right_sound (op : Int) :
    let result := syscall_needed_right op
    (((((result = 0 ∨ result = 1) ∨ result = 2) ∨ result = 8) ∨ result = 16) ∨ result = 32) :=
  taut_obl_syscall_needed_right_ensures_0 op

-- Pinned to `kernel/trap.taut::syscall_cap_allowed`
theorem keel_syscall_cap_gate_sound (op : Int) (cap_valid : Bool) (cap_rights : Int) :
    (¬ (syscall_cap_allowed op cap_valid cap_rights = true)) ∨
    syscall_needed_right op = 0 ∨
    (cap_valid = true ∧ tautBand cap_rights (syscall_needed_right op) = syscall_needed_right op) := by
  dsimp only [syscall_cap_allowed, cap_has_rights]
  split
  · next h0 => right; left; exact h0
  · next hne =>
    cases cap_valid
    · left; simp
    · by_cases heq : tautBand cap_rights (syscall_needed_right op) = syscall_needed_right op
      · right; right; exact ⟨rfl, heq⟩
      · left; simp [heq]

-- Compositional M1+M2 Metatheorem: Zero Ambient Authority — invalid cap ALWAYS denied for ALL 13 resource & introspection syscalls!
theorem keel_syscall_resource_requires_valid_cap (op cap_rights : Int)
    (hres : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15) :
    syscall_cap_allowed op false cap_rights = false := by
  rcases hres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [syscall_cap_allowed, syscall_needed_right] <;> simp

theorem keel_syscall_introspect_requires_read :
    syscall_needed_right 8 = 1 ∧ syscall_needed_right 9 = 1 ∧ syscall_needed_right 10 = 1 ∧
    syscall_cap_allowed 8 true 0 = false ∧ syscall_cap_allowed 9 false 63 = false ∧
    syscall_cap_allowed 10 true 2 = false := by
  decide

-- ============================================================================
-- M2 Theorems: Verified RamFS Path Safety (CWE-22), User-Copy Bounds,
--              Zero-OOB Shell Parser & Power-Cap `SYS_HALT` Gating
-- ============================================================================

-- Pinned to `kernel/ramfs.taut::ramfs_path_len_ok`
theorem keel_ramfs_path_len_bounds (n : Int) :
    ramfs_path_len_ok n = true → 2 ≤ n ∧ n ≤ 64 := by
  intro h
  dsimp only [ramfs_path_len_ok] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem keel_ramfs_path_len_rejects_bad (n : Int) (hbad : n < 2 ∨ n > 64) :
    ramfs_path_len_ok n = false := by
  dsimp only [ramfs_path_len_ok]
  rcases hbad with hlt | hgt
  · simp [show ¬ (2 ≤ n) by omega]
  · simp [show ¬ (n ≤ 64) by omega]

-- Pinned to `kernel/ramfs.taut::ramfs_byte_allowed`
theorem keel_ramfs_byte_allowed_no_ctrl (b : Int) :
    ramfs_byte_allowed b = true → b ≠ 0 ∧ b ≠ 92 ∧ 45 ≤ b ∧ b ≤ 122 := by
  intro h
  dsimp only [ramfs_byte_allowed] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem keel_ramfs_byte_rejects_nul_and_backslash :
    ramfs_byte_allowed 0 = false ∧ ramfs_byte_allowed 92 = false := by
  constructor <;> decide

-- Pinned to `kernel/ramfs.taut::ramfs_path_step_safe` (CWE-22 `..` rejection!)
theorem keel_ramfs_step_rejects_dotdot (idx : Int) :
    ramfs_path_step_safe idx 46 46 = false := by
  dsimp only [ramfs_path_step_safe, ramfs_byte_allowed]
  simp

theorem keel_ramfs_step_rejects_double_slash (idx : Int) :
    ramfs_path_step_safe idx 47 47 = false := by
  dsimp only [ramfs_path_step_safe, ramfs_byte_allowed]
  simp

theorem keel_ramfs_step_rejects_slash_dot (idx : Int) :
    ramfs_path_step_safe idx 47 46 = false := by
  dsimp only [ramfs_path_step_safe, ramfs_byte_allowed]
  simp

theorem keel_ramfs_step_requires_leading_slash (prev cur : Int) (hne : cur ≠ 47) :
    ramfs_path_step_safe 0 prev cur = false := by
  dsimp only [ramfs_path_step_safe]
  simp [hne]

-- Inductive CWE-22 Metatheorem over arbitrary-length byte sequences:
-- any path where every byte satisfies `ramfs_path_step_safe` starts with `/` and has ZERO `..` anywhere!
def pathStepsSafe : Int → Int → List Int → Prop
  | _, _, [] => True
  | idx, prev, b :: rest =>
      ramfs_path_step_safe idx prev b = true ∧ pathStepsSafe (idx + 1) b rest

def hasDotDot : List Int → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => (a = 46 ∧ b = 46) ∨ hasDotDot (b :: rest)

theorem keel_ramfs_no_dotdot_in_safe_path :
    ∀ (idx prev : Int) (bs : List Int), pathStepsSafe idx prev bs → ¬ hasDotDot bs
  | _, _, [], _ => fun h => h
  | _, _, [_], _ => fun h => h
  | idx, prev, a :: b :: rest, ⟨hstep_a, hstep_b, hrest⟩ => by
      intro hdd
      rcases hdd with ⟨rfl, rfl⟩ | htail
      · have hrej := keel_ramfs_step_rejects_dotdot (idx + 1)
        rw [hrej] at hstep_b
        exact Bool.noConfusion hstep_b
      · exact keel_ramfs_no_dotdot_in_safe_path (idx + 1) a (b :: rest) ⟨hstep_b, hrest⟩ htail

theorem keel_ramfs_safe_path_starts_with_slash (b : Int) (rest : List Int)
    (hsafe : pathStepsSafe 0 0 (b :: rest)) : b = 47 := by
  rcases hsafe with ⟨h0, _⟩
  by_cases h : b = 47
  · exact h
  · have hrej := keel_ramfs_step_requires_leading_slash 0 b h
    rw [hrej] at h0
    exact Bool.noConfusion h0

def hasSlashDot : List Int → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => (a = 47 ∧ b = 46) ∨ hasSlashDot (b :: rest)

theorem keel_ramfs_no_slash_dot_in_safe_path :
    ∀ (idx prev : Int) (bs : List Int), pathStepsSafe idx prev bs → ¬ hasSlashDot bs
  | _, _, [], _ => fun h => h
  | _, _, [_], _ => fun h => h
  | idx, prev, a :: b :: rest, ⟨hstep_a, hstep_b, hrest⟩ => by
      intro hsd
      rcases hsd with ⟨rfl, rfl⟩ | htail
      · have hrej := keel_ramfs_step_rejects_slash_dot (idx + 1)
        rw [hrej] at hstep_b
        exact Bool.noConfusion hstep_b
      · exact keel_ramfs_no_slash_dot_in_safe_path (idx + 1) a (b :: rest) ⟨hstep_b, hrest⟩ htail

-- Pinned to `kernel/ramfs.taut::ramfs_entry_name_len`
theorem keel_ramfs_entry_name_len_bounds (idx : Int) (hlo : 0 ≤ idx) (hhi : idx < 4) :
    9 ≤ ramfs_entry_name_len idx ∧ ramfs_entry_name_len idx ≤ 16 := by
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> dsimp only [ramfs_entry_name_len] <;> omega

-- Pinned to `kernel/ramfs.taut::copy_user_bounds_ok`
theorem keel_copy_user_bounds_sound (ptr len max_cap u0 u1 : Int) :
    copy_user_bounds_ok ptr len max_cap u0 u1 = true →
    len ≤ max_cap ∧ u0 ≤ ptr ∧ ptr + len ≤ u1 := by
  intro h
  dsimp only [copy_user_bounds_ok, user_buf_in_range] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem keel_copy_user_bounds_rejects_oversized (ptr len max_cap u0 u1 : Int) (hgt : max_cap < len) :
    copy_user_bounds_ok ptr len max_cap u0 u1 = false := by
  dsimp only [copy_user_bounds_ok]
  simp [show ¬ (len ≤ max_cap) by omega]

theorem keel_copy_user_bounds_disjoint_from_kernel (k0 k1 u0 u1 ptr len max_cap : Int)
    (hdisj : addr_ranges_disjoint k0 k1 u0 u1 = true)
    (hok : copy_user_bounds_ok ptr len max_cap u0 u1 = true)
    (hlen : 0 < len) :
    ptr + len ≤ k0 ∨ k1 ≤ ptr := by
  dsimp only [copy_user_bounds_ok] at hok
  simp only [Bool.and_eq_true] at hok
  exact keel_user_buf_disjoint_from_kernel k0 k1 u0 u1 ptr len hdisj hok.2 hlen

-- Pinned to `kernel/ramfs.taut::shell_clamp_line_len`
theorem keel_shell_clamp_line_len_safe (raw_len : Int) :
    shell_clamp_line_len raw_len ≤ 128 ∧ shell_clamp_line_len raw_len ≤ raw_len := by
  dsimp only [shell_clamp_line_len]
  split <;> omega

theorem keel_shell_clamp_idempotent (raw_len : Int) :
    shell_clamp_line_len (shell_clamp_line_len raw_len) = shell_clamp_line_len raw_len := by
  dsimp only [shell_clamp_line_len]
  by_cases h : raw_len > 128 <;> simp [h]

-- Pinned to `kernel/ramfs.taut::shell_slice_in_bounds`
theorem keel_shell_slice_in_bounds (start slice_len line_len : Int) :
    shell_slice_in_bounds start slice_len line_len = true →
    line_len ≤ 128 ∧ start + slice_len ≤ line_len ∧ start + slice_len ≤ 128 := by
  intro h
  dsimp only [shell_slice_in_bounds] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem keel_shell_slice_rejects_oob (start slice_len line_len : Int)
    (hoob : line_len < start + slice_len) :
    shell_slice_in_bounds start slice_len line_len = false := by
  dsimp only [shell_slice_in_bounds]
  simp [show ¬ (start + slice_len ≤ line_len) by omega]

-- Pinned to `kernel/trap.taut::syscall_halt_allowed` (Power capability gate for `SYS_HALT`)
theorem keel_syscall_halt_gate_sound (cap_valid : Bool) (cap_kind cap_rights : Int) :
    syscall_halt_allowed cap_valid cap_kind cap_rights = true ↔
    (cap_valid = true ∧ cap_kind = 7 ∧ tautBand cap_rights 8 = 8) := by
  dsimp only [syscall_halt_allowed, cap_has_rights, RIGHT_GRANT]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem keel_syscall_halt_rejects_wrong_kind (cap_valid : Bool) (cap_kind cap_rights : Int)
    (hne : cap_kind ≠ 7) :
    syscall_halt_allowed cap_valid cap_kind cap_rights = false := by
  dsimp only [syscall_halt_allowed]
  simp [hne]

theorem keel_syscall_halt_rejects_readonly_power :
    syscall_halt_allowed true 7 1 = false := by
  decide

theorem keel_syscall_halt_allows_power_grant :
    syscall_halt_allowed true 7 8 = true := by
  decide

theorem keel_syscall_ramfs_and_console_read_require_read :
    syscall_needed_right 7 = 1 ∧ syscall_needed_right 11 = 1 ∧ syscall_needed_right 12 = 1 ∧
    syscall_cap_allowed 12 true 0 = false ∧ syscall_cap_allowed 7 false 63 = false := by
  decide

-- Pinned to `kernel/trap.taut::trap_ret_is_machine_halt` (KEEL-01: SYS_EXIT vs SYS_HALT exclusivity!)
theorem keel_trap_ret_is_machine_halt_exclusive (ret : Int) :
    trap_ret_is_machine_halt ret = true ↔
    (tautBand ret TRAP_RET_HALT_TAG ≠ 0 ∧
     tautBand ret TRAP_RET_EXIT_TAG = 0 ∧
     tautBand ret TRAP_RET_FAULT_TAG = 0) := by
  dsimp only [trap_ret_is_machine_halt]
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

theorem keel_sys_exit_never_machine_halt (code : Int) :
    trap_ret_is_machine_halt (tautBor TRAP_RET_EXIT_TAG (tautBand code 65535)) = false := by
  dsimp only [trap_ret_is_machine_halt, TRAP_RET_EXIT_TAG]
  have hne : tautBand (tautBor 4611686018427387904 (tautBand code 65535)) 4611686018427387904 ≠ 0 := by
    intro hzero
    rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band] at hzero
    have hb := congrArg (fun bv => bv.getLsbD 62) hzero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h62 : (BitVec.ofInt 64 4611686018427387904).getLsbD 62 = true := by decide
    rw [h62] at hb
    simp at hb
  simp [hne]

theorem keel_authorized_halt_tag_is_machine_halt (code : Int) :
    trap_ret_is_machine_halt (tautBor TRAP_RET_HALT_TAG (tautBand code 65535)) = true := by
  rw [keel_trap_ret_is_machine_halt_exclusive]
  dsimp only [TRAP_RET_HALT_TAG, TRAP_RET_EXIT_TAG, TRAP_RET_FAULT_TAG]
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band] at hzero
    have hb := congrArg (fun bv => bv.getLsbD 60) hzero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h60 : (BitVec.ofInt 64 1152921504606846976).getLsbD 60 = true := by decide
    rw [h60] at hb
    simp at hb
  · rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases h62 : i = 62
    · subst h62
      cases (BitVec.ofInt 64 code).getLsbD 62 <;> decide
    · have hm : (BitVec.ofInt 64 4611686018427387904).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 62 i (by omega)
        have hne : ¬ (62 = i) := fun h => h62 h.symm
        simpa [hne] using this
      rw [hm, Bool.and_false]
  · rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases h61 : i = 61
    · subst h61
      cases (BitVec.ofInt 64 code).getLsbD 61 <;> decide
    · have hm : (BitVec.ofInt 64 2305843009213693952).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 61 i (by omega)
        have hne : ¬ (61 = i) := fun h => h61 h.symm
        simpa [hne] using this
      rw [hm, Bool.and_false]

-- Pinned to `kernel/boot.taut::classify_user_exit_action` (KEEL-01 / DEF-132: non-halt ALWAYS parks!)
theorem keel_user_exit_action_no_unauth_halt (ret : Int) :
    trap_ret_is_machine_halt ret = true ∨ classify_user_exit_action ret = KEEL_RET_PARK := by
  by_cases h : trap_ret_is_machine_halt ret = true
  · exact Or.inl h
  · right
    dsimp only [classify_user_exit_action]
    simp [h]

theorem keel_user_fault_never_machine_halt (code : Int) :
    trap_ret_is_machine_halt (tautBor TRAP_RET_FAULT_TAG (tautBand code 65535)) = false := by
  dsimp only [trap_ret_is_machine_halt, TRAP_RET_FAULT_TAG]
  have hne : tautBand (tautBor 2305843009213693952 (tautBand code 65535)) 2305843009213693952 ≠ 0 := by
    intro hzero
    rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band] at hzero
    have hb := congrArg (fun bv => bv.getLsbD 61) hzero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h61 : (BitVec.ofInt 64 2305843009213693952).getLsbD 61 = true := by decide
    rw [h61] at hb
    simp at hb
  simp [hne]

theorem keel_user_fault_always_parks (code : Int) :
    classify_user_exit_action (tautBor TRAP_RET_FAULT_TAG (tautBand code 65535)) = KEEL_RET_PARK := by
  have h := keel_user_exit_action_no_unauth_halt (tautBor TRAP_RET_FAULT_TAG (tautBand code 65535))
  rw [keel_user_fault_never_machine_halt code] at h
  simpa using h

theorem keel_sys_exit_always_parks (code : Int) :
    classify_user_exit_action (tautBor TRAP_RET_EXIT_TAG (tautBand code 65535)) = KEEL_RET_PARK := by
  have h := keel_user_exit_action_no_unauth_halt (tautBor TRAP_RET_EXIT_TAG (tautBand code 65535))
  rw [keel_sys_exit_never_machine_halt code] at h
  simpa using h

-- Pinned to `kernel/ipc.taut::ipc_reply_endpoint_matches` (KEEL-05: reply strictly bound to matching endpoint!)
theorem keel_ipc_reply_ep_match_sound (target_state ep_state ep_sender_tid target_tid : Int) :
    ipc_reply_endpoint_matches target_state ep_state ep_sender_tid target_tid = true ↔
    (target_state = 3 ∧ ep_state = EP_SEND_WAIT ∧ ep_sender_tid = target_tid) := by
  dsimp only [ipc_reply_endpoint_matches]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem keel_ipc_reply_rejects_unrelated_ep
    (target_state ep_state ep_sender_tid target_tid : Int)
    (hne : ep_state ≠ EP_SEND_WAIT ∨ ep_sender_tid ≠ target_tid) :
    ipc_reply_endpoint_matches target_state ep_state ep_sender_tid target_tid = false := by
  cases h : ipc_reply_endpoint_matches target_state ep_state ep_sender_tid target_tid with
  | false => rfl
  | true =>
    rw [keel_ipc_reply_ep_match_sound] at h
    rcases h with ⟨_, hep, htid⟩
    rcases hne with h1 | h2
    · exact absurd hep h1
    · exact absurd htid h2
