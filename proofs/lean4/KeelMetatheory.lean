/-
  Keel Microkernel — Tier 3 Machine-Checked Direct-Production Lean 4 Proofs
  =========================================================================
  Imports `TautSpecDefs` exported directly from `kernel/boot.taut` via
  `taut check kernel/boot.taut --target riscv64-freestanding --export-lean4`.

  ZERO detached models. ZERO `sorry`. ZERO `admit`. ZERO `native_decide`.
  ZERO custom axioms (`#print axioms` allowlist: `{propext, Classical.choice, Quot.sound}`).
-/

import TautSpecDefs
import TautSpecDefsA64
open boot

-- ============================================================================
-- Helper BitVec Lemmas (Pure Lean 4 Core Kernel, 0 Mathlib)
-- ============================================================================

private theorem tautBand_shr53_eq_ushr53 (x : Int) :
    tautBand (tautShr x 53) 3 = tautBand (tautUshr x 53) 3 := by
  apply taut_bv_band_eq_band
  rw [taut_bv_ofInt_shr, taut_bv_ofInt_ushr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, BitVec.ushiftRight_eq,
             BitVec.getLsbD_ushiftRight]
  have hmask : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
  rw [hmask]
  by_cases hi2 : i < 2
  · have h64 : ¬ (64 ≤ i) := by omega
    simp [hi2, h64]
    intro hge; omega
  · simp [hi2]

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

-- P2-07: Concrete Indexed 4-Word Bitmap Allocator Trace Proof (`used = popcount(bitmap)`,
-- exact membership via production `frame_word_idx`/`frame_bit_pos`/`frame_bit_{is_set,set,clear}`,
-- and fail-closed rejection of freeing unallocated / out-of-range frame indices).

private theorem frame_bit_is_set_set_self (w : Int) (b : Nat) (hb : b < 64) :
    frame_bit_is_set (frame_bit_set w (b : Int)) (b : Int) = true := by
  dsimp only [frame_bit_is_set, frame_bit_set]
  have hne : tautBand (tautBor w (tautShl 1 (b : Int))) (tautShl 1 (b : Int)) ≠ 0 := by
    intro hz
    rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_shl] at hz
    have hbi := congrArg (fun bv => bv.getLsbD b) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_zero, Int.toNat_natCast, hb, decide_true,
               Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self] at hbi
    have h10 : (BitVec.ofInt 64 1).getLsbD 0 = true := by decide
    rw [h10] at hbi
    simp at hbi
  simp [bne, hne]

private theorem frame_bit_is_set_set_other (w : Int) (b b' : Nat) (_hb : b < 64) (_hb' : b' < 64) (hne : b ≠ b') :
    frame_bit_is_set (frame_bit_set w (b : Int)) (b' : Int) = frame_bit_is_set w (b' : Int) := by
  dsimp only [frame_bit_is_set, frame_bit_set]
  have heq : tautBand (tautBor w (tautShl 1 (b : Int))) (tautShl 1 (b' : Int)) =
             tautBand w (tautShl 1 (b' : Int)) := by
    apply taut_bv_band_eq_band
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Int.toNat_natCast]
    by_cases hib : i = b'
    · subst hib
      by_cases hlt : i < b
      · simp [hlt]
      · have hne0 : i - b ≠ 0 := by omega
        simp [hlt, hne0]
    · by_cases hlt' : i < b'
      · simp [hlt']
      · have hne0' : i - b' ≠ 0 := by omega
        simp [hlt', hne0']
  rw [heq]

private theorem frame_bit_is_set_clear_self (w : Int) (b : Nat) (_hb : b < 64) :
    frame_bit_is_set (frame_bit_clear w (b : Int)) (b : Int) = false := by
  dsimp only [frame_bit_is_set, frame_bit_clear]
  have hz : tautBand (tautBand w (-tautShl 1 (b : Int) - 1)) (tautShl 1 (b : Int)) = 0 := by
    rw [tautBand_zero_iff, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases (BitVec.ofInt 64 w).getLsbD i <;> cases (BitVec.ofInt 64 (tautShl 1 (b : Int))).getLsbD i <;> rfl
  simp [hz]

private theorem frame_bit_is_set_clear_other (w : Int) (b b' : Nat) (_hb : b < 64) (_hb' : b' < 64) (hne : b ≠ b') :
    frame_bit_is_set (frame_bit_clear w (b : Int)) (b' : Int) = frame_bit_is_set w (b' : Int) := by
  dsimp only [frame_bit_is_set, frame_bit_clear]
  have heq : tautBand (tautBand w (-tautShl 1 (b : Int) - 1)) (tautShl 1 (b' : Int)) =
             tautBand w (tautShl 1 (b' : Int)) := by
    apply taut_bv_band_eq_band
    rw [taut_bv_ofInt_band, bv_ofInt_not, taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, Int.toNat_natCast,
               hi, decide_true, Bool.true_and]
    by_cases hib : i = b'
    · subst hib
      by_cases hlt : i < b
      · simp [hlt]
      · have hne0 : i - b ≠ 0 := by omega
        simp [hlt, hne0]
    · by_cases hlt' : i < b'
      · simp [hlt']
      · have hne0' : i - b' ≠ 0 := by omega
        simp [hlt', hne0']
  rw [heq]

inductive FrameOp where
  | alloc
  | free (idx : Nat)

structure FrameBitmapState where
  total : Nat
  free  : Int
  used  : Int
  words : Fin 4 → Int

private theorem frame_bitmap_read_word_fin (words : Fin 4 → Int) (j : Fin 4) :
    frame_bitmap_read_word (words 0) (words 1) (words 2) (words 3) (j.val : Int) = words j := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

private theorem frame_word_idx_nat (idx : Nat) :
    frame_word_idx (idx : Int) = ((idx / 64 : Nat) : Int) := by
  dsimp only [frame_word_idx]; omega

-- P2-07: `bitmapGet`, `bitmapSetWord`, `bitmapClearWord`, and `frameStep` execute the EXACT
-- exported production functions from `kernel/frame.taut` (`TautSpecDefs.lean`)!
def bitmapGet (words : Fin 4 → Int) (idx : Nat) : Bool :=
  if idx < 256 then
    frame_bitmap_is_allocated (words 0) (words 1) (words 2) (words 3) (idx : Int)
  else
    false

def bitmapSetWord (words : Fin 4 → Int) (idx : Nat) (_h : idx < 256) : Fin 4 → Int :=
  fun j => frame_bitmap_next_word_after_alloc (words 0) (words 1) (words 2) (words 3) (idx : Int) (j.val : Int)

def bitmapClearWord (words : Fin 4 → Int) (idx : Nat) (_h : idx < 256) : Fin 4 → Int :=
  fun j => frame_bitmap_next_word_after_free (words 0) (words 1) (words 2) (words 3) (idx : Int) (j.val : Int)

private theorem bitmapGet_eq_bit (words : Fin 4 → Int) (idx : Nat) (h : idx < 256) :
    bitmapGet words idx = frame_bit_is_set (words ⟨idx / 64, by omega⟩) (frame_bit_pos (idx : Int)) := by
  dsimp only [bitmapGet, frame_bitmap_is_allocated]
  simp only [h, ite_true]
  rw [frame_word_idx_nat idx]
  exact congrArg (fun w => frame_bit_is_set w (frame_bit_pos (idx : Int)))
    (frame_bitmap_read_word_fin words ⟨idx / 64, by omega⟩)

private theorem bitmapSetWord_eq_ite (words : Fin 4 → Int) (idx : Nat) (h : idx < 256) (j : Fin 4) :
    bitmapSetWord words idx h j =
      if j = ⟨idx / 64, by omega⟩ then frame_bit_set (words j) (frame_bit_pos (idx : Int)) else words j := by
  dsimp only [bitmapSetWord, frame_bitmap_next_word_after_alloc]
  rw [frame_bitmap_read_word_fin words j, frame_word_idx_nat idx]
  by_cases hw : j = ⟨idx / 64, by omega⟩
  · subst hw; simp
  · have hne : (j.val : Int) ≠ ((idx / 64 : Nat) : Int) := by
      intro heq; apply hw; exact Fin.ext (by dsimp; omega)
    simp only [hw, hne, ite_false]

private theorem bitmapClearWord_eq_ite (words : Fin 4 → Int) (idx : Nat) (h : idx < 256) (j : Fin 4) :
    bitmapClearWord words idx h j =
      if j = ⟨idx / 64, by omega⟩ then frame_bit_clear (words j) (frame_bit_pos (idx : Int)) else words j := by
  dsimp only [bitmapClearWord, frame_bitmap_next_word_after_free]
  rw [frame_bitmap_read_word_fin words j, frame_word_idx_nat idx]
  by_cases hw : j = ⟨idx / 64, by omega⟩
  · subst hw; simp
  · have hne : (j.val : Int) ≠ ((idx / 64 : Nat) : Int) := by
      intro heq; apply hw; exact Fin.ext (by dsimp; omega)
    simp only [hw, hne, ite_false]

def bitmapPopcount (words : Fin 4 → Int) : Nat → Nat
  | 0 => 0
  | n + 1 => bitmapPopcount words n + (if bitmapGet words n then 1 else 0)

def findFirstFree (words : Fin 4 → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
      match findFirstFree words n with
      | some k => some k
      | none => if bitmapGet words n then none else some n

private theorem findFirstFree_spec (words : Fin 4 → Int) (n : Nat) :
    match findFirstFree words n with
    | some k => k < n ∧ bitmapGet words k = false
    | none => ∀ k, k < n → bitmapGet words k = true := by
  induction n with
  | zero =>
    dsimp only [findFirstFree]
    intro k hk; omega
  | succ m ih =>
    dsimp only [findFirstFree]
    cases h : findFirstFree words m with
    | some k =>
      rw [h] at ih
      exact ⟨by omega, ih.2⟩
    | none =>
      rw [h] at ih
      cases hb : bitmapGet words m with
      | true =>
        intro k hk
        by_cases hkm : k < m
        · exact ih k hkm
        · have : k = m := by omega
          subst this; exact hb
      | false =>
        exact ⟨by omega, hb⟩

private theorem bitmapGet_set_self (words : Fin 4 → Int) (idx : Nat) (h : idx < 256) :
    bitmapGet (bitmapSetWord words idx h) idx = true := by
  rw [bitmapGet_eq_bit _ idx h, bitmapSetWord_eq_ite words idx h ⟨idx / 64, by omega⟩]
  simp only [ite_true]
  dsimp only [frame_bit_pos]
  have hmod : ((idx : Int) % 64) = ((idx % 64 : Nat) : Int) := by omega
  rw [hmod]
  exact frame_bit_is_set_set_self (words ⟨idx / 64, by omega⟩) (idx % 64) (Nat.mod_lt _ (by omega))

private theorem bitmapGet_set_other (words : Fin 4 → Int) (idx j : Nat) (h : idx < 256) (hj : j < 256) (hne : idx ≠ j) :
    bitmapGet (bitmapSetWord words idx h) j = bitmapGet words j := by
  rw [bitmapGet_eq_bit _ j hj, bitmapGet_eq_bit _ j hj, bitmapSetWord_eq_ite words idx h ⟨j / 64, by omega⟩]
  by_cases hw : (⟨j / 64, by omega⟩ : Fin 4) = ⟨idx / 64, by omega⟩
  · simp only [hw, ite_true]
    have hdiv : j / 64 = idx / 64 := congrArg Fin.val hw
    have hmod_ne : idx % 64 ≠ j % 64 := by omega
    dsimp only [frame_bit_pos]
    have h1 : ((idx : Int) % 64) = ((idx % 64 : Nat) : Int) := by omega
    have h2 : ((j : Int) % 64) = ((j % 64 : Nat) : Int) := by omega
    rw [h1, h2]
    exact frame_bit_is_set_set_other (words ⟨idx / 64, by omega⟩) (idx % 64) (j % 64)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod_ne
  · simp only [hw, ite_false]

private theorem bitmapGet_clear_self (words : Fin 4 → Int) (idx : Nat) (h : idx < 256) :
    bitmapGet (bitmapClearWord words idx h) idx = false := by
  rw [bitmapGet_eq_bit _ idx h, bitmapClearWord_eq_ite words idx h ⟨idx / 64, by omega⟩]
  simp only [ite_true]
  dsimp only [frame_bit_pos]
  have hmod : ((idx : Int) % 64) = ((idx % 64 : Nat) : Int) := by omega
  rw [hmod]
  exact frame_bit_is_set_clear_self (words ⟨idx / 64, by omega⟩) (idx % 64) (Nat.mod_lt _ (by omega))

private theorem bitmapGet_clear_other (words : Fin 4 → Int) (idx j : Nat) (h : idx < 256) (hj : j < 256) (hne : idx ≠ j) :
    bitmapGet (bitmapClearWord words idx h) j = bitmapGet words j := by
  rw [bitmapGet_eq_bit _ j hj, bitmapGet_eq_bit _ j hj, bitmapClearWord_eq_ite words idx h ⟨j / 64, by omega⟩]
  by_cases hw : (⟨j / 64, by omega⟩ : Fin 4) = ⟨idx / 64, by omega⟩
  · simp only [hw, ite_true]
    have hdiv : j / 64 = idx / 64 := congrArg Fin.val hw
    have hmod_ne : idx % 64 ≠ j % 64 := by omega
    dsimp only [frame_bit_pos]
    have h1 : ((idx : Int) % 64) = ((idx % 64 : Nat) : Int) := by omega
    have h2 : ((j : Int) % 64) = ((j % 64 : Nat) : Int) := by omega
    rw [h1, h2]
    exact frame_bit_is_set_clear_other (words ⟨idx / 64, by omega⟩) (idx % 64) (j % 64)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod_ne
  · simp only [hw, ite_false]

private theorem bitmapPopcount_set (words : Fin 4 → Int) (n idx : Nat)
    (hn : n ≤ 256) (hidx : idx < n) (hfree : bitmapGet words idx = false) :
    bitmapPopcount (bitmapSetWord words idx (by omega)) n = bitmapPopcount words n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp only [bitmapPopcount]
    by_cases heq : idx = m
    · subst heq
      have hsame : ∀ k, k < idx → bitmapGet (bitmapSetWord words idx (by omega)) k = bitmapGet words k := by
        intro k hk; exact bitmapGet_set_other words idx k (by omega) (by omega) (by omega)
      have hpc_eq : ∀ r, r ≤ idx → bitmapPopcount (bitmapSetWord words idx (by omega)) r = bitmapPopcount words r := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r' ihr =>
          dsimp only [bitmapPopcount]
          rw [ihr (by omega), hsame r' (by omega)]
      rw [hpc_eq idx (Nat.le_refl _), bitmapGet_set_self words idx (by omega), hfree]
      simp
    · have hlt : idx < m := by omega
      rw [ih (by omega) hlt, bitmapGet_set_other words idx m (by omega) (by omega) heq]
      omega

private theorem bitmapPopcount_clear (words : Fin 4 → Int) (n idx : Nat)
    (hn : n ≤ 256) (hidx : idx < n) (hset : bitmapGet words idx = true) :
    bitmapPopcount (bitmapClearWord words idx (by omega)) n + 1 = bitmapPopcount words n := by
  induction n with
  | zero => omega
  | succ m ih =>
    dsimp only [bitmapPopcount]
    by_cases heq : idx = m
    · subst heq
      have hsame : ∀ k, k < idx → bitmapGet (bitmapClearWord words idx (by omega)) k = bitmapGet words k := by
        intro k hk; exact bitmapGet_clear_other words idx k (by omega) (by omega) (by omega)
      have hpc_eq : ∀ r, r ≤ idx → bitmapPopcount (bitmapClearWord words idx (by omega)) r = bitmapPopcount words r := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r' ihr =>
          dsimp only [bitmapPopcount]
          rw [ihr (by omega), hsame r' (by omega)]
      rw [hpc_eq idx (Nat.le_refl _), bitmapGet_clear_self words idx (by omega), hset]
      simp
    · have hlt : idx < m := by omega
      have hih := ih (by omega) hlt
      rw [bitmapGet_clear_other words idx m (by omega) (by omega) heq]
      omega

private theorem frame_alloc_can_take_sound (total free_n used_n w0 w1 w2 w3 idx : Int) :
    frame_alloc_can_take total free_n used_n w0 w1 w2 w3 idx = true →
    total > 0 ∧ total ≤ 256 ∧ idx ≥ 0 ∧ idx < total ∧ free_n > 0 ∧ used_n ≥ 0 ∧
    free_n + used_n = total ∧ frame_bitmap_is_allocated w0 w1 w2 w3 idx = false := by
  intro h
  dsimp only [frame_alloc_can_take, frame_conservation_ok] at h
  by_cases hbad :
      (((((((total ≤ 0 ∨ total > 256) ∨ idx < 0) ∨ idx ≥ total) ∨ free_n ≤ 0) ∨ free_n > 256) ∨ used_n < 0) ∨
        used_n > 256) ∨ ¬((free_n + used_n == total) = true)
  · simp only [hbad, ite_true] at h
    exact Bool.noConfusion h
  · simp only [hbad, ite_false] at h
    have h1 : ¬(total ≤ 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl x))))))))
    have h2 : ¬(total > 256) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x))))))))
    have h3 : ¬(idx < 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x)))))))
    have h4 : ¬(idx ≥ total) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x))))))
    have h5 : ¬(free_n ≤ 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x)))))
    have h7 : ¬(used_n < 0) := fun x => hbad (Or.inl (Or.inl (Or.inr x)))
    have h9 : ¬(¬((free_n + used_n == total) = true)) := fun x => hbad (Or.inr x)
    have hcons : free_n + used_n = total := by
      have hb : (free_n + used_n == total) = true := Classical.byContradiction h9
      simpa using hb
    have hbit : frame_bitmap_is_allocated w0 w1 w2 w3 idx = false := by
      cases hb : frame_bitmap_is_allocated w0 w1 w2 w3 idx <;> simp_all
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hcons, hbit⟩

private theorem frame_free_can_release_sound (total free_n used_n w0 w1 w2 w3 idx : Int) :
    frame_free_can_release total free_n used_n w0 w1 w2 w3 idx = true →
    total > 0 ∧ total ≤ 256 ∧ idx ≥ 0 ∧ idx < total ∧ free_n ≥ 0 ∧ free_n < 256 ∧
    used_n > 0 ∧ free_n + used_n = total ∧ frame_bitmap_is_allocated w0 w1 w2 w3 idx = true := by
  intro h
  dsimp only [frame_free_can_release, frame_conservation_ok] at h
  by_cases hbad :
      (((((((total ≤ 0 ∨ total > 256) ∨ idx < 0) ∨ idx ≥ total) ∨ free_n < 0) ∨ free_n ≥ 256) ∨ used_n ≤ 0) ∨
        used_n > 256) ∨ ¬((free_n + used_n == total) = true)
  · simp only [hbad, ite_true] at h
    exact Bool.noConfusion h
  · simp only [hbad, ite_false] at h
    have h1 : ¬(total ≤ 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl x))))))))
    have h2 : ¬(total > 256) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x))))))))
    have h3 : ¬(idx < 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x)))))))
    have h4 : ¬(idx ≥ total) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x))))))
    have h5 : ¬(free_n < 0) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr x)))))
    have h6 : ¬(free_n ≥ 256) := fun x => hbad (Or.inl (Or.inl (Or.inl (Or.inr x))))
    have h7 : ¬(used_n ≤ 0) := fun x => hbad (Or.inl (Or.inl (Or.inr x)))
    have h9 : ¬(¬((free_n + used_n == total) = true)) := fun x => hbad (Or.inr x)
    have hcons : free_n + used_n = total := by
      have hb : (free_n + used_n == total) = true := Classical.byContradiction h9
      simpa using hb
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hcons, h⟩

-- P2-07: Production-driven 4-word bitmap allocator step (every guard, word update, and counter update
-- calls the exact exported production functions from `kernel/frame.taut`!).
def frameStep (st : FrameBitmapState) (op : FrameOp) : FrameBitmapState × Bool :=
  match op with
  | FrameOp.alloc =>
      match findFirstFree st.words st.total with
      | some idx =>
          if htake : frame_alloc_can_take (st.total : Int) st.free st.used
              (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) = true then
            let hsound := frame_alloc_can_take_sound (st.total : Int) st.free st.used
              (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) htake
            ({ st with
                free := frame_alloc_next_free st.free st.used (st.total : Int),
                used := st.used + 1,
                words := bitmapSetWord st.words idx (by omega) }, true)
          else (st, false)
      | none => (st, false)
  | FrameOp.free idx =>
      if hrel : frame_free_can_release (st.total : Int) st.free st.used
          (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) = true then
        let hsound := frame_free_can_release_sound (st.total : Int) st.free st.used
          (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) hrel
        ({ st with
            free := frame_free_next_free st.free st.used (st.total : Int),
            used := st.used - 1,
            words := bitmapClearWord st.words idx (by omega) }, true)
      else (st, false)

def frameRun (st : FrameBitmapState) : List FrameOp → FrameBitmapState
  | [] => st
  | op :: rest => frameRun (frameStep st op).1 rest

-- Pinned to `kernel/frame.taut::frame_free_can_release` (P2-07):
-- Freeing an unallocated or out-of-range frame index is ALWAYS rejected fail-closed (zero counter mutation)!
theorem keel_frame_free_unallocated_rejected (st : FrameBitmapState) (idx : Nat)
    (hbad : idx ≥ st.total ∨ bitmapGet st.words idx = false) :
    frameStep st (FrameOp.free idx) = (st, false) := by
  dsimp only [frameStep]
  split
  · next hrel =>
    have hs := frame_free_can_release_sound (st.total : Int) st.free st.used
      (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) hrel
    rcases hbad with hge | hfalse
    · omega
    · have hidx256 : idx < 256 := by omega
      dsimp only [bitmapGet] at hfalse
      simp only [hidx256, ite_true] at hfalse
      rw [hfalse] at hs
      exact Bool.noConfusion hs.2.2.2.2.2.2.2.2
  · rfl

-- Pinned to `kernel/frame.taut::frame_bitmap_*` + `frame_alloc_can_take` (P2-07):
-- Inductive conservation + exact `used = popcount(bitmap)` + out-of-range clean invariant across ALL traces!
theorem keel_frame_trace_conservation (st : FrameBitmapState) (ops : List FrameOp)
    (htot : 0 < st.total ∧ st.total ≤ 256)
    (hfree : 0 ≤ st.free) (hused : 0 ≤ st.used)
    (hcons : st.free + st.used = (st.total : Int))
    (hpop : st.used = (bitmapPopcount st.words st.total : Int))
    (hhi : ∀ i, st.total ≤ i → i < 256 → bitmapGet st.words i = false) :
    let st' := frameRun st ops
    st'.total = st.total ∧ 0 ≤ st'.free ∧ 0 ≤ st'.used ∧
    frame_conservation_ok st'.free st'.used (st'.total : Int) = true ∧
    st'.used = (bitmapPopcount st'.words st'.total : Int) ∧
    (∀ i, st'.total ≤ i → i < 256 → bitmapGet st'.words i = false) := by
  induction ops generalizing st with
  | nil =>
    dsimp only [frameRun, frame_conservation_ok]
    refine ⟨rfl, hfree, hused, ?_, hpop, hhi⟩
    simp [hcons]
  | cons op rest ih =>
    dsimp only [frameRun]
    cases op with
    | alloc =>
      dsimp only [frameStep]
      cases hfind : findFirstFree st.words st.total with
      | none =>
        dsimp only
        exact ih st htot hfree hused hcons hpop hhi
      | some idx =>
        dsimp only
        split
        · next htake =>
          have hs := frame_alloc_can_take_sound (st.total : Int) st.free st.used
            (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) htake
          have hlt : idx < st.total := by omega
          have hidx256 : idx < 256 := by omega
          have hunset : bitmapGet st.words idx = false := by
            dsimp only [bitmapGet]
            simp only [hidx256, ite_true]
            exact hs.2.2.2.2.2.2.2
          have hstep := keel_frame_alloc_preserves_conservation st.free st.used (st.total : Int)
            ⟨by omega, by omega⟩ ⟨⟨hs.2.2.2.2.1, hused⟩, hcons⟩
          have hpop' : st.used + 1 = (bitmapPopcount (bitmapSetWord st.words idx (by omega)) st.total : Int) := by
            rw [bitmapPopcount_set st.words st.total idx htot.2 hlt hunset]
            omega
          have hhi' : ∀ i, st.total ≤ i → i < 256 → bitmapGet (bitmapSetWord st.words idx (by omega)) i = false := by
            intro i hige hilt
            rw [bitmapGet_set_other st.words idx i (by omega) hilt (by omega)]
            exact hhi i hige hilt
          exact ih { st with
              free := frame_alloc_next_free st.free st.used (st.total : Int),
              used := st.used + 1,
              words := bitmapSetWord st.words idx (by omega) }
            htot hstep.1 (by dsimp; omega) hstep.2 hpop' hhi'
        · exact ih st htot hfree hused hcons hpop hhi
    | free idx =>
      dsimp only [frameStep]
      split
      · next hrel =>
        have hs := frame_free_can_release_sound (st.total : Int) st.free st.used
          (st.words 0) (st.words 1) (st.words 2) (st.words 3) (idx : Int) hrel
        have hlt : idx < st.total := by omega
        have hidx256 : idx < 256 := by omega
        have hset : bitmapGet st.words idx = true := by
          dsimp only [bitmapGet]
          simp only [hidx256, ite_true]
          exact hs.2.2.2.2.2.2.2.2
        have hstep := keel_frame_free_preserves_conservation st.free st.used (st.total : Int)
          ⟨by omega, by omega⟩ ⟨⟨⟨hfree, by omega⟩, hs.2.2.2.2.2.2.1⟩, hcons⟩
        have hpos_free : 0 ≤ frame_free_next_free st.free st.used (st.total : Int) := by
          dsimp only [frame_free_next_free]; omega
        have hpop' : st.used - 1 = (bitmapPopcount (bitmapClearWord st.words idx (by omega)) st.total : Int) := by
          have hpc := bitmapPopcount_clear st.words st.total idx htot.2 hlt hset
          omega
        have hhi' : ∀ i, st.total ≤ i → i < 256 → bitmapGet (bitmapClearWord st.words idx (by omega)) i = false := by
          intro i hige hilt
          rw [bitmapGet_clear_other st.words idx i (by omega) hilt (by omega)]
          exact hhi i hige hilt
        exact ih { st with
            free := frame_free_next_free st.free st.used (st.total : Int),
            used := st.used - 1,
            words := bitmapClearWord st.words idx (by omega) }
          htot hpos_free (by dsimp; omega) hstep.2 hpop' hhi'
      · exact ih st htot hfree hused hcons hpop hhi

-- Pinned to `kernel/frame.taut::frame_range_valid` (P2-03: no physical wraparound!)
theorem keel_frame_range_valid_sound (base_phys total : Int) :
    frame_range_valid base_phys total = true →
    total > 0 ∧ total ≤ 256 ∧ is_page_aligned base_phys = true ∧
    base_phys > 0 ∧ base_phys ≤ FRAME_MAX_PHYS_END ∧
    total * 4096 ≤ FRAME_MAX_PHYS_END - base_phys := by
  intro h
  dsimp only [frame_range_valid] at h
  split at h
  · exact Bool.noConfusion h
  · next hnot =>
    simp only [not_or] at hnot
    simp only [decide_eq_true_eq] at h
    rcases hnot with ⟨⟨⟨⟨ht1, ht2⟩, hal⟩, hle0⟩, hmax⟩
    have hal_t : is_page_aligned base_phys = true := by
      cases hc : is_page_aligned base_phys
      · exfalso; exact hal (by simp [hc])
      · rfl
    exact ⟨by omega, by omega, hal_t, by omega, by omega, h⟩

-- Pinned to `kernel/frame.taut::frame_pool_in_ram` (P1-04: arch RAM validation!)
theorem keel_frame_pool_in_ram_sound (base_phys total ram_lo ram_hi : Int) :
    frame_pool_in_ram base_phys total ram_lo ram_hi = true →
    frame_range_valid base_phys total = true ∧ ram_lo ≤ ram_hi ∧
    ram_hi ≤ FRAME_MAX_PHYS_END ∧ base_phys ≥ ram_lo ∧
    base_phys + total * 4096 ≤ ram_hi := by
  intro h
  dsimp only [frame_pool_in_ram] at h
  split at h
  · exact Bool.noConfusion h
  · next hnot =>
    simp only [not_or] at hnot
    simp only [decide_eq_true_eq] at h
    rcases hnot with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hvalid⟩, hlo⟩, hhi⟩, hge⟩
    have hv_t : frame_range_valid base_phys total = true := by
      cases hc : frame_range_valid base_phys total
      · exfalso; exact hvalid (by simp [hc])
      · rfl
    exact ⟨hv_t, by omega, by omega, by omega, h⟩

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

private theorem sv39_leaf_bit0 (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 1 = 1 := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · have hm : (BitVec.ofInt 64 1).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 0 i (by omega)
      have hne : ¬ (0 = i) := fun h => h0 h.symm
      simpa [hne] using this
    rw [hm, Bool.and_false]

private theorem sv39_leaf_bit1 (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 2 = (if r then 2 else 0) := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases r <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i = 1
  · subst h1; cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · have hm : (BitVec.ofInt 64 2).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 1 i (by omega)
      have hne : ¬ (1 = i) := fun h => h1 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if r then 2 else 0)).getLsbD i = false := by
      cases r
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem sv39_leaf_rwx_bits (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 14 =
    ((if r then 2 else 0) + (if w then 4 else 0) + (if x then 8 else 0)) := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases r <;> cases w <;> cases x <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i = 1
  · subst h1; cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · by_cases h2 : i = 2
    · subst h2; cases r <;> cases w <;> cases x <;> cases u <;> rfl
    · by_cases h3 : i = 3
      · subst h3; cases r <;> cases w <;> cases x <;> cases u <;> rfl
      · have h14 : (BitVec.ofInt 64 14).getLsbD i = false := by
          by_cases h0 : i = 0
          · subst h0; decide
          · exact taut_bv_getLsbD_ofInt_zero 14 4 i (by decide) (by omega) (by omega)
        have hrhs : (BitVec.ofInt 64 ((if r then 2 else 0) + (if w then 4 else 0) + (if x then 8 else 0))).getLsbD i = false := by
          by_cases h0 : i = 0
          · subst h0; cases r <;> cases w <;> cases x <;> decide
          · cases r <;> cases w <;> cases x <;>
              exact taut_bv_getLsbD_ofInt_zero _ 4 i (by decide) (by omega) (by omega)
        rw [h14, hrhs, Bool.and_false]

-- Pinned to `kernel/mmu.taut::sv39_make_leaf_raw` (P2-05: W^X AND valid non-empty RWX leaf!)
theorem keel_sv39_make_leaf_wx (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (_hwr : ¬ (w ∧ ¬ r)) (_hrx : r ∨ x) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 4 = 0 ∨
    tautBand (sv39_make_leaf_raw ppn r w x u) 8 = 0 := by
  rw [sv39_leaf_bit2, sv39_leaf_bit3]
  cases w <;> cases x
  · left; rfl
  · left; rfl
  · right; rfl
  · exfalso; exact hwx ⟨rfl, rfl⟩

theorem keel_sv39_make_leaf_valid_leaf (ppn : Int) (r w x u : Bool)
    (_hwx : ¬ (w ∧ x)) (_hwr : ¬ (w ∧ ¬ r)) (hrx : r ∨ x) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 1 = 1 ∧
    tautBand (sv39_make_leaf_raw ppn r w x u) 14 ≠ 0 := by
  constructor
  · exact sv39_leaf_bit0 ppn r w x u
  · rw [sv39_leaf_rwx_bits]
    cases r <;> cases w <;> cases x
    · exfalso; rcases hrx with h | h <;> exact Bool.noConfusion h
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

-- Pinned to `kernel/mmu.taut::sv39_raw_is_valid_leaf` (P2-05)
theorem keel_sv39_raw_valid_leaf_check (raw : Int) :
    sv39_raw_is_valid_leaf raw =
    ((((tautBand raw 1) == 1) && ((tautBand raw 14) != 0)) &&
     (!(((tautBand raw 4) != 0) && ((tautBand raw 2) == 0)))) :=
  rfl

-- Pinned to `kernel/mmu.taut::sv39_raw_is_wx_safe`
theorem keel_sv39_raw_wx_check (raw : Int) :
    sv39_raw_is_wx_safe raw =
    (((tautBand raw 4) == 0) || ((tautBand raw 8) == 0)) := by
  dsimp only [sv39_raw_is_wx_safe]
  by_cases h4 : tautBand raw 4 = 0 <;> by_cases h8 : tautBand raw 8 = 0 <;>
    simp [bne, h4, h8]

-- Compositional Metatheorem: Every Sv39 leaf constructed under W^X + `r || x` passes BOTH W^X and valid-leaf checks!
theorem keel_sv39_make_leaf_passes_wx_check (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) (hrx : r ∨ x) :
    sv39_raw_is_wx_safe (sv39_make_leaf_raw ppn r w x u) = true ∧
    sv39_raw_is_valid_leaf (sv39_make_leaf_raw ppn r w x u) = true := by
  constructor
  · rw [keel_sv39_raw_wx_check]
    rcases keel_sv39_make_leaf_wx ppn r w x u hwx hwr hrx with h4 | h8
    · simp [h4]
    · simp [h8]
  · rw [keel_sv39_raw_valid_leaf_check]
    have hv := keel_sv39_make_leaf_valid_leaf ppn r w x u hwx hwr hrx
    have hb2 := sv39_leaf_bit2 ppn r w x u
    have hb1 := sv39_leaf_bit1 ppn r w x u
    rw [hv.1, hb2, hb1]
    cases r <;> cases w
    · simp [hv.2]
    · exfalso; exact hwr ⟨rfl, by decide⟩
    · simp [hv.2]
    · simp [hv.2]

-- P2-05: A non-leaf Sv39 branch descriptor (`V=1, R=W=X=0`) NEVER passes `sv39_raw_is_valid_leaf`!
theorem keel_sv39_branch_not_valid_leaf (next_table_pa : Int) :
    sv39_raw_is_valid_leaf (sv39_make_branch_raw next_table_pa) = false := by
  have h15 : tautBand (sv39_make_branch_raw next_table_pa) 15 = 1 :=
    taut_obl_sv39_make_branch_raw_ensures_0 next_table_pa
  have h14 : tautBand (sv39_make_branch_raw next_table_pa) 14 = 0 := by
    rw [tautBand_zero_iff]
    have hbv : BitVec.ofInt 64 (tautBand (sv39_make_branch_raw next_table_pa) 15) &&& BitVec.ofInt 64 14 =
               BitVec.ofInt 64 1 &&& BitVec.ofInt 64 14 := congrArg (· &&& BitVec.ofInt 64 14) (congrArg (BitVec.ofInt 64) h15)
    rw [taut_bv_ofInt_band, BitVec.and_assoc] at hbv
    simpa [show BitVec.ofInt 64 15 &&& BitVec.ofInt 64 14 = BitVec.ofInt 64 14 from rfl,
           show BitVec.ofInt 64 1 &&& BitVec.ofInt 64 14 = 0#64 from rfl] using hbv
  rw [keel_sv39_raw_valid_leaf_check, h14]
  simp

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

-- Discharges `taut_obl_sv39_pte_record_raw_ensures_0` & `_1` directly via `keel_sv39_record_raw_eq_leaf`!
theorem keel_sv39_record_raw_wx (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) (hrx : r ∨ x) :
    tautBand (sv39_pte_record_raw ppn r w x u) 4 = 0 ∨
    tautBand (sv39_pte_record_raw ppn r w x u) 8 = 0 := by
  rw [keel_sv39_record_raw_eq_leaf]
  exact keel_sv39_make_leaf_wx ppn r w x u hwx hwr hrx

theorem keel_sv39_record_raw_valid_leaf (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) (hrx : r ∨ x) :
    tautBand (sv39_pte_record_raw ppn r w x u) 1 = 1 ∧
    tautBand (sv39_pte_record_raw ppn r w x u) 14 ≠ 0 := by
  rw [keel_sv39_record_raw_eq_leaf]
  exact keel_sv39_make_leaf_valid_leaf ppn r w x u hwx hwr hrx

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

-- P0-02: General AND exact 32-bit (`0xFFFFFFFF = 4294967295`) fault payload proofs matching `kernel/trap.taut:549`!
theorem keel_user_fault_any_payload_never_machine_halt (payload : Int) :
    trap_ret_is_machine_halt (tautBor TRAP_RET_FAULT_TAG payload) = false := by
  dsimp only [trap_ret_is_machine_halt, TRAP_RET_FAULT_TAG]
  have hne : tautBand (tautBor 2305843009213693952 payload) 2305843009213693952 ≠ 0 := by
    intro hzero
    rw [tautBand_zero_iff, taut_bv_ofInt_bor] at hzero
    have hb := congrArg (fun bv => bv.getLsbD 61) hzero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h61 : (BitVec.ofInt 64 2305843009213693952).getLsbD 61 = true := by decide
    rw [h61] at hb
    simp at hb
  simp [hne]

theorem keel_user_fault_never_machine_halt (cause : Int) :
    trap_ret_is_machine_halt (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295)) = false :=
  keel_user_fault_any_payload_never_machine_halt (tautBand cause 4294967295)

theorem keel_user_fault_always_parks (cause : Int) :
    classify_user_exit_action (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295)) = KEEL_RET_PARK := by
  have h := keel_user_exit_action_no_unauth_halt (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295))
  rw [keel_user_fault_never_machine_halt cause] at h
  simpa using h

-- Pinned to `kernel/boot.taut::classify_exit_probe_action` (P0-02: 1st probe NEVER powers off!)
theorem keel_exit_probe_action_never_powers_off (ret task_state : Int) :
    (classify_exit_probe_action ret task_state = 0 ∨
     classify_exit_probe_action ret task_state = KEEL_RET_PARK) ∧
    (tautBand ret TRAP_RET_FAULT_TAG = 0 ∨
     classify_exit_probe_action ret task_state = KEEL_RET_PARK) := by
  dsimp only [classify_exit_probe_action]
  constructor
  · split
    · right; rfl
    · split
      · left; rfl
      · right; rfl
  · by_cases hf : tautBand ret TRAP_RET_FAULT_TAG = 0
    · left; exact hf
    · right
      split
      · rfl
      · split
        · next hcond =>
          exact absurd hcond.1.1.2 hf
        · rfl

theorem keel_exit_probe_fault_always_parks (cause task_state : Int) :
    classify_exit_probe_action (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295)) task_state =
    KEEL_RET_PARK := by
  have hne : tautBand (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295)) TRAP_RET_FAULT_TAG ≠ 0 := by
    intro hzero
    dsimp only [TRAP_RET_FAULT_TAG] at hzero
    rw [tautBand_zero_iff, taut_bv_ofInt_bor] at hzero
    have hb := congrArg (fun bv => bv.getLsbD 61) hzero
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h61 : (BitVec.ofInt 64 2305843009213693952).getLsbD 61 = true := by decide
    rw [h61] at hb
    simp at hb
  rcases (keel_exit_probe_action_never_powers_off
    (tautBor TRAP_RET_FAULT_TAG (tautBand cause 4294967295)) task_state).2 with h0 | hpark
  · exact absurd h0 hne
  · exact hpark

theorem keel_sys_exit_always_parks (code : Int) :
    classify_user_exit_action (tautBor TRAP_RET_EXIT_TAG (tautBand code 65535)) = KEEL_RET_PARK := by
  have h := keel_user_exit_action_no_unauth_halt (tautBor TRAP_RET_EXIT_TAG (tautBand code 65535))
  rw [keel_sys_exit_never_machine_halt code] at h
  simpa using h

-- ============================================================================
-- 6. Single-Source Production IPC Proofs (`kernel/ipc.taut`, P1-01/02/03/06)
-- ============================================================================

-- Pinned to `kernel/ipc.taut::ipc_task_can_initiate`
theorem keel_ipc_task_can_initiate_sound (task_state pending_ep : Int) :
    ipc_task_can_initiate task_state pending_ep = true ↔
    ((task_state = 1 ∨ task_state = 2) ∧ pending_ep = NO_EP) := by
  dsimp only [ipc_task_can_initiate]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem keel_ipc_blocked_or_dead_cannot_initiate (task_state pending_ep : Int)
    (hnot : task_state = 0 ∨ task_state = 3 ∨ task_state = 4 ∨ task_state = 5) :
    ipc_task_can_initiate task_state pending_ep = false := by
  rcases hnot with rfl | rfl | rfl | rfl <;> dsimp only [ipc_task_can_initiate] <;> simp

-- Pinned to `kernel/ipc.taut::ipc_reply_endpoint_matches` (KEEL-05 + P1-02 + P1-06)
theorem keel_ipc_reply_ep_match_sound (target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid : Int) :
    ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid = true ↔
    (target_state = 3 ∧ target_pend_ep = ep_id ∧ ep_state = EP_SEND_WAIT ∧ ep_sender_tid = target_tid) := by
  dsimp only [ipc_reply_endpoint_matches]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem keel_ipc_reply_rejects_unrelated_ep
    (target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid : Int)
    (hne : target_pend_ep ≠ ep_id ∨ ep_state ≠ EP_SEND_WAIT ∨ ep_sender_tid ≠ target_tid) :
    ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid = false := by
  cases h : ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid with
  | false => rfl
  | true =>
    rw [keel_ipc_reply_ep_match_sound] at h
    rcases h with ⟨_, hpend, hep, htid⟩
    rcases hne with h0 | h1 | h2
    · exact absurd hpend h0
    · exact absurd hep h1
    · exact absurd htid h2

-- Pinned to `kernel/ipc.taut::ipc_endpoint_matches_terminated_task` (P1-03)
theorem keel_ipc_ep_matches_terminated_sound (ep_state ep_waiter_tid ep_sender_tid dead_tid : Int) :
    ipc_endpoint_matches_terminated_task ep_state ep_waiter_tid ep_sender_tid dead_tid = true ↔
    ((ep_state = EP_RECV_WAIT ∧ ep_waiter_tid = dead_tid) ∨
     (ep_state = EP_SEND_WAIT ∧ ep_sender_tid = dead_tid)) := by
  dsimp only [ipc_endpoint_matches_terminated_task]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

-- Pinned to `kernel/ipc.taut::ipc_decide_send` (P1-01/02/03/06)
theorem keel_ipc_decide_send_sound
    (sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep : Int)
    (block_on_idle : Bool) :
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.DirectRendezvous →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EP_RECV_WAIT ∧
     ep_waiter_tid < 16 ∧ waiter_state = 4 ∧ waiter_pend_ep = ep_id) ∧
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.ParkBlockedSend →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EP_IDLE ∧ block_on_idle = true) ∧
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.BufferInEndpoint →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EP_IDLE ∧ block_on_idle = false) := by
  dsimp only [ipc_decide_send]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · next hep =>
        split at h
        · next hcond =>
          exact ⟨by cases hc : ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all,
                 hep, hcond.1.1, hcond.1.2, hcond.2⟩
        · cases h
      · split at h
        · split at h <;> cases h
        · cases h
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · split at h <;> cases h
      · split at h
        · next hep =>
          split at h
          · next hblk =>
            exact ⟨by cases hc : ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all, hep, hblk⟩
          · cases h
        · cases h
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · split at h <;> cases h
      · split at h
        · next hep =>
          split at h
          · cases h
          · next hnb =>
            exact ⟨by cases hc : ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all,
                   hep, by cases block_on_idle <;> simp_all⟩
        · cases h

-- Pinned to `kernel/ipc.taut::ipc_decide_recv` (P1-01/02/03/06)
theorem keel_ipc_decide_recv_sound
    (recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep : Int)
    (block_on_idle : Bool) :
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.DirectRendezvous →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EP_SEND_WAIT ∧
     ep_sender_tid < 16 ∧ sender_state = 3 ∧ sender_pend_ep = ep_id) ∧
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.ConsumeBuffered →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EP_BUFFERED) ∧
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.ParkBlockedRecv →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EP_IDLE ∧ block_on_idle = true) := by
  dsimp only [ipc_decide_recv]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · cases h
      · split at h
        · next hep =>
          split at h
          · next hcond =>
            exact ⟨by cases hc : ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all,
                   hep, hcond.1.1, hcond.1.2, hcond.2⟩
          · cases h
        · split at h <;> cases h
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · next hep =>
        exact ⟨by cases hc : ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all, hep⟩
      · split at h
        · split at h <;> cases h
        · split at h <;> cases h
  · intro h
    split at h
    · cases h
    · next hinit =>
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
        · split at h
          · next hcond =>
            exact ⟨by cases hc : ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all,
                   hcond.1, hcond.2⟩
          · cases h

-- Pinned to `kernel/ipc.taut::ipc_decide_reply` (P1-06)
theorem keel_ipc_decide_reply_sound
    (caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid : Int) :
    ipc_decide_reply caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid =
      IpcReplyDecision.DeliverAndWake →
    ipc_task_can_initiate caller_state caller_pend_ep = true ∧
    ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid = true := by
  intro h
  dsimp only [ipc_decide_reply] at h
  split at h
  · next hcond => exact hcond
  · cases h

-- P1-03 Compositional Corollary: A Dead task (`state = 5`) is NEVER woken by Send, Recv, or Reply!
theorem keel_ipc_dead_never_revived
    (caller_state caller_pend_ep ep_id ep_state peer_tid peer_pend_ep : Int) (block_on_idle : Bool) :
    ipc_decide_send caller_state caller_pend_ep ep_id ep_state peer_tid 5 peer_pend_ep block_on_idle ≠
      IpcSendDecision.DirectRendezvous ∧
    ipc_decide_recv caller_state caller_pend_ep ep_id ep_state peer_tid 5 peer_pend_ep block_on_idle ≠
      IpcRecvDecision.DirectRendezvous ∧
    ipc_decide_reply caller_state caller_pend_ep 5 peer_pend_ep ep_id ep_state peer_tid peer_tid ≠
      IpcReplyDecision.DeliverAndWake := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h4 := ((keel_ipc_decide_send_sound caller_state caller_pend_ep ep_id ep_state peer_tid 5 peer_pend_ep block_on_idle).1 h).2.2.2.1
    omega
  · intro h
    have h3 := ((keel_ipc_decide_recv_sound caller_state caller_pend_ep ep_id ep_state peer_tid 5 peer_pend_ep block_on_idle).1 h).2.2.2.1
    omega
  · intro h
    have hm := (keel_ipc_decide_reply_sound caller_state caller_pend_ep 5 peer_pend_ep ep_id ep_state peer_tid peer_tid h).2
    rw [keel_ipc_reply_ep_match_sound] at hm
    omega

-- ============================================================================
-- 7. Dual-Target RV64 & AArch64 Architectural Contracts (P1-04 + P2-06)
-- ============================================================================

theorem keel_arch_rv64_trap_and_ram_contract :
    boot.arch_is_user_syscall_cause 8 = true ∧
    boot.arch_syscall_pc_step_for_cause 8 = 4 ∧
    boot.arch_uart_base = 268435456 ∧
    boot.frame_pool_in_ram boot.arch_default_frame_pool_base 256 boot.arch_ram_base boot.arch_ram_end = true := by
  decide

theorem keel_arch_a64_trap_and_ram_contract :
    boot_a64.arch_is_user_syscall_cause (tautShl 21 26) = true ∧
    boot_a64.arch_syscall_pc_step_for_cause (tautShl 21 26) = 0 ∧
    boot_a64.arch_uart_base = 150994944 ∧
    boot_a64.frame_pool_in_ram boot_a64.arch_default_frame_pool_base 256 boot_a64.arch_ram_base boot_a64.arch_ram_end = true ∧
    boot_a64.frame_pool_in_ram 2149580800 256 boot_a64.arch_ram_base boot_a64.arch_ram_end = false := by
  decide

-- ============================================================================
-- 8. Exact-Type Machine-Checked Discharges for ALL 37 RV64 Exported Obligations (P1-07)
--    ZERO stripped obligations: every `taut_obl_prop_*` from `TautSpecDefs.lean`
--    is type-checked directly by Lean 4 here AND verified in `AxiomAudit.lean`!
-- ============================================================================

theorem keel_discharge_classify_user_exit_action_ensures_0 :
    taut_obl_prop_classify_user_exit_action_ensures_0 := by
  intro ret
  exact keel_user_exit_action_no_unauth_halt ret

theorem keel_discharge_classify_exit_probe_action_ensures_0 :
    taut_obl_prop_classify_exit_probe_action_ensures_0 := by
  intro ret task_state
  exact (keel_exit_probe_action_never_powers_off ret task_state).1

theorem keel_discharge_classify_exit_probe_action_ensures_1 :
    taut_obl_prop_classify_exit_probe_action_ensures_1 := by
  intro ret task_state
  exact (keel_exit_probe_action_never_powers_off ret task_state).2

theorem keel_discharge_cap_attenuate_rights_ensures_0 :
    taut_obl_prop_cap_attenuate_rights_ensures_0 := by
  intro parent requested
  exact keel_cap_attenuate_monotonic parent requested

theorem keel_discharge_cap_attenuate_rights_ensures_1 :
    taut_obl_prop_cap_attenuate_rights_ensures_1 := by
  intro parent requested
  exact keel_cap_attenuate_bounded parent requested

theorem keel_discharge_frame_alloc_can_take_ensures_0 :
    taut_obl_prop_frame_alloc_can_take_ensures_0 := by
  intro total free_n used_n w0 w1 w2 w3 idx
  dsimp only
  by_cases h : frame_alloc_can_take total free_n used_n w0 w1 w2 w3 idx = true
  · right
    have hr := frame_alloc_can_take_sound total free_n used_n w0 w1 w2 w3 idx h
    exact ⟨⟨⟨⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2.1⟩, hr.2.2.2.2.2.1⟩, hr.2.2.2.2.2.2.1⟩,
      by rw [hr.2.2.2.2.2.2.2]; decide⟩
  · left; exact h

theorem keel_discharge_frame_free_can_release_ensures_0 :
    taut_obl_prop_frame_free_can_release_ensures_0 := by
  intro total free_n used_n w0 w1 w2 w3 idx
  dsimp only
  by_cases h : frame_free_can_release total free_n used_n w0 w1 w2 w3 idx = true
  · right
    have hr := frame_free_can_release_sound total free_n used_n w0 w1 w2 w3 idx h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2.1⟩, hr.2.2.2.2.2.1⟩, hr.2.2.2.2.2.2.1⟩,
      hr.2.2.2.2.2.2.2.1⟩, hr.2.2.2.2.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_frame_range_valid_ensures_0 :
    taut_obl_prop_frame_range_valid_ensures_0 := by
  intro base_phys total
  dsimp only
  by_cases h : frame_range_valid base_phys total = true
  · right
    have hr := keel_frame_range_valid_sound base_phys total h
    exact ⟨⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2.1⟩, hr.2.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_frame_pool_in_ram_ensures_0 :
    taut_obl_prop_frame_pool_in_ram_ensures_0 := by
  intro base_phys total ram_lo ram_hi
  dsimp only
  by_cases h : frame_pool_in_ram base_phys total ram_lo ram_hi = true
  · right
    have hr := keel_frame_pool_in_ram_sound base_phys total ram_lo ram_hi h
    exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_send_ensures_0 :
    taut_obl_prop_ipc_decide_send_ensures_0 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.DirectRendezvous
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).1 h
    exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_send_ensures_1 :
    taut_obl_prop_ipc_decide_send_ensures_1 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.ParkBlockedSend
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).2.1 h
    exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_send_ensures_2 :
    taut_obl_prop_ipc_decide_send_ensures_2 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.BufferInEndpoint
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).2.2 h
    exact ⟨⟨hr.1, hr.2.1⟩, by rw [hr.2.2]; decide⟩
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_0 :
    taut_obl_prop_ipc_decide_recv_ensures_0 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.DirectRendezvous
  · right
    have hr := (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).1 h
    exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_1 :
    taut_obl_prop_ipc_decide_recv_ensures_1 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.ConsumeBuffered
  · right
    exact (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).2.1 h
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_2 :
    taut_obl_prop_ipc_decide_recv_ensures_2 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.ParkBlockedRecv
  · right
    have hr := (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).2.2 h
    exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_reply_ensures_0 :
    taut_obl_prop_ipc_decide_reply_ensures_0 := by
  intro caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid _hreq
  dsimp only
  by_cases h : ipc_decide_reply caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid =
      IpcReplyDecision.DeliverAndWake
  · right
    exact keel_ipc_decide_reply_sound caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid h
  · left; exact h

theorem keel_discharge_sv39_vpn0_raw_ensures_0 :
    taut_obl_prop_sv39_vpn0_raw_ensures_0 := by
  intro va; exact keel_sv39_vpn0_bounds va

theorem keel_discharge_sv39_vpn1_raw_ensures_0 :
    taut_obl_prop_sv39_vpn1_raw_ensures_0 := by
  intro va; exact keel_sv39_vpn1_bounds va

theorem keel_discharge_sv39_vpn2_raw_ensures_0 :
    taut_obl_prop_sv39_vpn2_raw_ensures_0 := by
  intro va; exact keel_sv39_vpn2_bounds va

theorem keel_discharge_sv39_vpn0_ensures_0 :
    taut_obl_prop_sv39_vpn0_ensures_0 := by
  intro va; exact keel_sv39_vpn0_wrapper_bounds va

theorem keel_discharge_sv39_vpn1_ensures_0 :
    taut_obl_prop_sv39_vpn1_ensures_0 := by
  intro va; exact keel_sv39_vpn1_wrapper_bounds va

theorem keel_discharge_sv39_vpn2_ensures_0 :
    taut_obl_prop_sv39_vpn2_ensures_0 := by
  intro va; exact keel_sv39_vpn2_wrapper_bounds va

theorem keel_discharge_sv39_make_leaf_raw_ensures_0 :
    taut_obl_prop_sv39_make_leaf_raw_ensures_0 := by
  intro ppn r w x u h0 h1 h2
  exact keel_sv39_make_leaf_wx ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_make_leaf_raw_ensures_1 :
    taut_obl_prop_sv39_make_leaf_raw_ensures_1 := by
  intro ppn r w x u h0 h1 h2
  exact keel_sv39_make_leaf_valid_leaf ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_pte_record_raw_ensures_0 :
    taut_obl_prop_sv39_pte_record_raw_ensures_0 := by
  intro ppn r w x u h0 h1 h2
  exact keel_sv39_record_raw_wx ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_pte_record_raw_ensures_1 :
    taut_obl_prop_sv39_pte_record_raw_ensures_1 := by
  intro ppn r w x u h0 h1 h2
  exact keel_sv39_record_raw_valid_leaf ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_raw_is_valid_leaf_ensures_0 :
    taut_obl_prop_sv39_raw_is_valid_leaf_ensures_0 := by
  intro raw; exact keel_sv39_raw_valid_leaf_check raw

theorem keel_discharge_sv39_raw_is_wx_safe_ensures_0 :
    taut_obl_prop_sv39_raw_is_wx_safe_ensures_0 := by
  intro raw; exact keel_sv39_raw_wx_check raw

theorem keel_discharge_a64_make_leaf_raw_ensures_0 :
    taut_obl_prop_a64_make_leaf_raw_ensures_0 := by
  intro ppn writable executable user h0
  dsimp only
  rw [tautBand_shr53_eq_ushr53]
  exact keel_a64_make_leaf_wx ppn writable executable user h0

theorem keel_discharge_a64_make_device_leaf_raw_ensures_0 :
    taut_obl_prop_a64_make_device_leaf_raw_ensures_0 := by
  intro ppn
  dsimp only
  rw [tautBand_shr53_eq_ushr53]
  exact (keel_a64_device_leaf_nx ppn).1

theorem keel_discharge_a64_make_device_leaf_raw_ensures_1 :
    taut_obl_prop_a64_make_device_leaf_raw_ensures_1 := by
  intro ppn
  exact (keel_a64_device_leaf_nx ppn).2

theorem keel_discharge_a64_pte_record_raw_ensures_0 :
    taut_obl_prop_a64_pte_record_raw_ensures_0 := by
  intro ppn writable executable user h0
  dsimp only
  rw [tautBand_shr53_eq_ushr53]
  exact keel_a64_record_raw_wx ppn writable executable user h0

theorem keel_discharge_a64_raw_is_wx_safe_ensures_0 :
    taut_obl_prop_a64_raw_is_wx_safe_ensures_0 := by
  intro raw; exact keel_a64_raw_wx_check raw

theorem keel_discharge_syscall_cap_allowed_ensures_0 :
    taut_obl_prop_syscall_cap_allowed_ensures_0 := by
  intro op cap_valid cap_rights
  dsimp only
  rcases keel_syscall_cap_gate_sound op cap_valid cap_rights with h0 | h1 | h2
  · left; left; exact h0
  · left; right; exact h1
  · right; exact h2

theorem keel_discharge_syscall_halt_allowed_ensures_0 :
    taut_obl_prop_syscall_halt_allowed_ensures_0 := by
  intro cap_valid cap_kind cap_rights
  dsimp only
  by_cases h : syscall_halt_allowed cap_valid cap_kind cap_rights = true
  · right
    rw [keel_syscall_halt_gate_sound] at h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · left; exact h

theorem keel_discharge_console_line_classify_byte_ensures_0 :
    taut_obl_prop_console_line_classify_byte_ensures_0 := by
  intro cur_len max_len cr_pending truncated ch _hreq
  dsimp only [console_line_classify_byte]
  by_cases h1 : cr_pending = true ∧ ch = 10
  · simp [h1]
  · simp only [h1, ite_false]
    split
    · left; decide
    · split
      · left; decide
      · split
        · split <;> (left; decide)
        · split
          · split
            · next hok =>
              right
              exact ⟨by cases truncated <;> simp_all, hok.2⟩
            · left; decide
          · left; decide

theorem keel_discharge_console_line_classify_byte_ensures_1 :
    taut_obl_prop_console_line_classify_byte_ensures_1 := by
  intro cur_len max_len cr_pending truncated ch _hreq
  dsimp only [console_line_classify_byte]
  by_cases h1 : cr_pending = true ∧ ch = 10
  · simp [h1]
  · simp only [h1, ite_false]
    split
    · left; decide
    · split
      · left; decide
      · split
        · split
          · next hok =>
            right
            exact ⟨by cases truncated <;> simp_all, hok.2⟩
          · left; decide
        · split
          · split <;> (left; decide)
          · left; decide

-- ============================================================================
-- 9. Exact-Type Machine-Checked Discharges for ALL 37 AArch64 Exported Obligations (P1-07)
--    ZERO textual-correspondence shortcut: Lean 4's kernel independently type-checks
--    EVERY `boot_a64.taut_obl_prop_*` here AND in `AxiomAudit.lean`!
-- ============================================================================

theorem keel_discharge_a64_classify_user_exit_action_ensures_0 :
    boot_a64.taut_obl_prop_classify_user_exit_action_ensures_0 :=
  keel_discharge_classify_user_exit_action_ensures_0

theorem keel_discharge_a64_classify_exit_probe_action_ensures_0 :
    boot_a64.taut_obl_prop_classify_exit_probe_action_ensures_0 :=
  keel_discharge_classify_exit_probe_action_ensures_0

theorem keel_discharge_a64_classify_exit_probe_action_ensures_1 :
    boot_a64.taut_obl_prop_classify_exit_probe_action_ensures_1 :=
  keel_discharge_classify_exit_probe_action_ensures_1

theorem keel_discharge_a64_cap_attenuate_rights_ensures_0 :
    boot_a64.taut_obl_prop_cap_attenuate_rights_ensures_0 :=
  keel_discharge_cap_attenuate_rights_ensures_0

theorem keel_discharge_a64_cap_attenuate_rights_ensures_1 :
    boot_a64.taut_obl_prop_cap_attenuate_rights_ensures_1 :=
  keel_discharge_cap_attenuate_rights_ensures_1

theorem keel_discharge_a64_frame_alloc_can_take_ensures_0 :
    boot_a64.taut_obl_prop_frame_alloc_can_take_ensures_0 :=
  keel_discharge_frame_alloc_can_take_ensures_0

theorem keel_discharge_a64_frame_free_can_release_ensures_0 :
    boot_a64.taut_obl_prop_frame_free_can_release_ensures_0 :=
  keel_discharge_frame_free_can_release_ensures_0

theorem keel_discharge_a64_frame_range_valid_ensures_0 :
    boot_a64.taut_obl_prop_frame_range_valid_ensures_0 :=
  keel_discharge_frame_range_valid_ensures_0

theorem keel_discharge_a64_frame_pool_in_ram_ensures_0 :
    boot_a64.taut_obl_prop_frame_pool_in_ram_ensures_0 :=
  keel_discharge_frame_pool_in_ram_ensures_0

theorem keel_discharge_a64_ipc_decide_send_ensures_0 :
    boot_a64.taut_obl_prop_ipc_decide_send_ensures_0 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_send]
  split
  · left; decide
  · next hinit =>
    split
    · split
      · next hcond =>
        right
        exact ⟨⟨⟨⟨by cases hc : boot_a64.ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all,
          by assumption⟩, hcond.1.1⟩, hcond.1.2⟩, hcond.2⟩
      · left; decide
    · split
      · split <;> (left; decide)
      · left; decide

theorem keel_discharge_a64_ipc_decide_send_ensures_1 :
    boot_a64.taut_obl_prop_ipc_decide_send_ensures_1 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_send]
  split
  · left; decide
  · next hinit =>
    split
    · split <;> (left; decide)
    · split
      · next hep =>
        split
        · next hblk =>
          right
          exact ⟨⟨by cases hc : boot_a64.ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all, hep⟩, hblk⟩
        · left; decide
      · left; decide

theorem keel_discharge_a64_ipc_decide_send_ensures_2 :
    boot_a64.taut_obl_prop_ipc_decide_send_ensures_2 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_send]
  split
  · left; decide
  · next hinit =>
    split
    · split <;> (left; decide)
    · split
      · next hep =>
        split
        · left; decide
        · next hblk =>
          right
          exact ⟨⟨by cases hc : boot_a64.ipc_task_can_initiate sender_state sender_pend_ep <;> simp_all, hep⟩, hblk⟩
      · left; decide

theorem keel_discharge_a64_ipc_decide_recv_ensures_0 :
    boot_a64.taut_obl_prop_ipc_decide_recv_ensures_0 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_recv]
  split
  · left; decide
  · next hinit =>
    split
    · left; decide
    · split
      · next hep =>
        split
        · next hcond =>
          right
          exact ⟨⟨⟨⟨by cases hc : boot_a64.ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all,
            hep⟩, hcond.1.1⟩, hcond.1.2⟩, hcond.2⟩
        · left; decide
      · split <;> (left; decide)

theorem keel_discharge_a64_ipc_decide_recv_ensures_1 :
    boot_a64.taut_obl_prop_ipc_decide_recv_ensures_1 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_recv]
  split
  · left; decide
  · next hinit =>
    split
    · next hep =>
      right
      exact ⟨by cases hc : boot_a64.ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all, hep⟩
    · split
      · split <;> (left; decide)
      · split <;> (left; decide)

theorem keel_discharge_a64_ipc_decide_recv_ensures_2 :
    boot_a64.taut_obl_prop_ipc_decide_recv_ensures_2 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle
  dsimp only [boot_a64.ipc_decide_recv]
  split
  · left; decide
  · next hinit =>
    split
    · left; decide
    · split
      · split <;> (left; decide)
      · split
        · next hcond =>
          right
          exact ⟨⟨by cases hc : boot_a64.ipc_task_can_initiate recv_state recv_pend_ep <;> simp_all,
            hcond.1⟩, hcond.2⟩
        · left; decide

theorem keel_discharge_a64_ipc_decide_reply_ensures_0 :
    boot_a64.taut_obl_prop_ipc_decide_reply_ensures_0 := by
  intro caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid _hreq
  dsimp only [boot_a64.ipc_decide_reply]
  split
  · next hcond => right; exact hcond
  · left; decide

theorem keel_discharge_a64_sv39_vpn0_raw_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn0_raw_ensures_0 :=
  keel_discharge_sv39_vpn0_raw_ensures_0

theorem keel_discharge_a64_sv39_vpn1_raw_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn1_raw_ensures_0 :=
  keel_discharge_sv39_vpn1_raw_ensures_0

theorem keel_discharge_a64_sv39_vpn2_raw_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn2_raw_ensures_0 :=
  keel_discharge_sv39_vpn2_raw_ensures_0

theorem keel_discharge_a64_sv39_vpn0_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn0_ensures_0 :=
  keel_discharge_sv39_vpn0_ensures_0

theorem keel_discharge_a64_sv39_vpn1_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn1_ensures_0 :=
  keel_discharge_sv39_vpn1_ensures_0

theorem keel_discharge_a64_sv39_vpn2_ensures_0 :
    boot_a64.taut_obl_prop_sv39_vpn2_ensures_0 :=
  keel_discharge_sv39_vpn2_ensures_0

theorem keel_discharge_a64_sv39_make_leaf_raw_ensures_0 :
    boot_a64.taut_obl_prop_sv39_make_leaf_raw_ensures_0 :=
  keel_discharge_sv39_make_leaf_raw_ensures_0

theorem keel_discharge_a64_sv39_make_leaf_raw_ensures_1 :
    boot_a64.taut_obl_prop_sv39_make_leaf_raw_ensures_1 :=
  keel_discharge_sv39_make_leaf_raw_ensures_1

theorem keel_discharge_a64_sv39_pte_record_raw_ensures_0 :
    boot_a64.taut_obl_prop_sv39_pte_record_raw_ensures_0 :=
  keel_discharge_sv39_pte_record_raw_ensures_0

theorem keel_discharge_a64_sv39_pte_record_raw_ensures_1 :
    boot_a64.taut_obl_prop_sv39_pte_record_raw_ensures_1 :=
  keel_discharge_sv39_pte_record_raw_ensures_1

theorem keel_discharge_a64_sv39_raw_is_valid_leaf_ensures_0 :
    boot_a64.taut_obl_prop_sv39_raw_is_valid_leaf_ensures_0 :=
  keel_discharge_sv39_raw_is_valid_leaf_ensures_0

theorem keel_discharge_a64_sv39_raw_is_wx_safe_ensures_0 :
    boot_a64.taut_obl_prop_sv39_raw_is_wx_safe_ensures_0 :=
  keel_discharge_sv39_raw_is_wx_safe_ensures_0

theorem keel_discharge_a64_a64_make_leaf_raw_ensures_0 :
    boot_a64.taut_obl_prop_a64_make_leaf_raw_ensures_0 :=
  keel_discharge_a64_make_leaf_raw_ensures_0

theorem keel_discharge_a64_a64_make_device_leaf_raw_ensures_0 :
    boot_a64.taut_obl_prop_a64_make_device_leaf_raw_ensures_0 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_0

theorem keel_discharge_a64_a64_make_device_leaf_raw_ensures_1 :
    boot_a64.taut_obl_prop_a64_make_device_leaf_raw_ensures_1 :=
  keel_discharge_a64_make_device_leaf_raw_ensures_1

theorem keel_discharge_a64_a64_pte_record_raw_ensures_0 :
    boot_a64.taut_obl_prop_a64_pte_record_raw_ensures_0 :=
  keel_discharge_a64_pte_record_raw_ensures_0

theorem keel_discharge_a64_a64_raw_is_wx_safe_ensures_0 :
    boot_a64.taut_obl_prop_a64_raw_is_wx_safe_ensures_0 :=
  keel_discharge_a64_raw_is_wx_safe_ensures_0

theorem keel_discharge_a64_syscall_cap_allowed_ensures_0 :
    boot_a64.taut_obl_prop_syscall_cap_allowed_ensures_0 :=
  keel_discharge_syscall_cap_allowed_ensures_0

theorem keel_discharge_a64_syscall_halt_allowed_ensures_0 :
    boot_a64.taut_obl_prop_syscall_halt_allowed_ensures_0 :=
  keel_discharge_syscall_halt_allowed_ensures_0

theorem keel_discharge_a64_console_line_classify_byte_ensures_0 :
    boot_a64.taut_obl_prop_console_line_classify_byte_ensures_0 := by
  intro cur_len max_len cr_pending truncated ch _hreq
  dsimp only [boot_a64.console_line_classify_byte]
  by_cases h1 : cr_pending = true ∧ ch = 10
  · simp [h1]
  · simp only [h1, ite_false]
    split
    · left; decide
    · split
      · left; decide
      · split
        · split <;> (left; decide)
        · split
          · split
            · next hok =>
              right
              exact ⟨by cases truncated <;> simp_all, hok.2⟩
            · left; decide
          · left; decide

theorem keel_discharge_a64_console_line_classify_byte_ensures_1 :
    boot_a64.taut_obl_prop_console_line_classify_byte_ensures_1 := by
  intro cur_len max_len cr_pending truncated ch _hreq
  dsimp only [boot_a64.console_line_classify_byte]
  by_cases h1 : cr_pending = true ∧ ch = 10
  · simp [h1]
  · simp only [h1, ite_false]
    split
    · left; decide
    · split
      · left; decide
      · split
        · split
          · next hok =>
            right
            exact ⟨by cases truncated <;> simp_all, hok.2⟩
          · left; decide
        · split
          · split <;> (left; decide)
          · left; decide


-- ============================================================================
-- 14. M3 Tiered OS: MCS `SchedContext` & Zero-Copy `SharedRing` Metatheory
-- ============================================================================

theorem keel_sched_ctx_params_valid_sound (budget period : Int) :
    sched_ctx_params_valid budget period = true ↔
      (period > 0 ∧ period ≤ SCHED_MAX_TICKS ∧ budget > 0 ∧ budget ≤ period) := by
  dsimp only [sched_ctx_params_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h; exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

theorem keel_sched_ctx_state_valid_sound (budget period consumed : Int) :
    sched_ctx_state_valid budget period consumed = true ↔
      (sched_ctx_params_valid budget period = true ∧ consumed ≤ budget) := by
  dsimp only [sched_ctx_state_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem keel_sched_ctx_charge_preserves_budget_bound (budget period consumed delta : Int)
    (h : sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.Charged) :
    sched_ctx_state_valid budget period consumed = true ∧
      delta > 0 ∧ delta ≤ SCHED_MAX_TICKS ∧ consumed + delta ≤ budget := by
  dsimp only [sched_ctx_decide_charge] at h
  split at h
  · cases h
  · next h1 =>
    split at h
    · cases h
    · next h2 =>
      have hsv : sched_ctx_state_valid budget period consumed = true := by
        cases hc : sched_ctx_state_valid budget period consumed <;> simp_all
      have hdpos : delta > 0 := by
        cases Decidable.em (delta > 0) with
        | inl hp => exact hp
        | inr hnp => exact False.elim (h1 (Or.inr hnp))
      exact ⟨hsv, hdpos, by omega, by omega⟩

theorem keel_sched_ctx_charge_exhausted_preempts (budget period consumed delta : Int)
    (hsv : sched_ctx_state_valid budget period consumed = true)
    (hexh : consumed = budget)
    (hd : delta > 0) :
    sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.BudgetExhausted := by
  have hp := (keel_sched_ctx_params_valid_sound budget period).mp
    ((keel_sched_ctx_state_valid_sound budget period consumed).mp hsv).1
  dsimp only [sched_ctx_decide_charge]
  split
  · next hbad =>
    exfalso
    rcases hbad with (((hbad | hbad) | hbad) | hbad)
    · exact hbad hsv
    · omega
    · omega
    · exact hbad hd
  · split
    · rfl
    · next h2 =>
      exfalso
      exact h2 (Or.inr (by omega))

theorem keel_sched_ctx_next_consumed_bound (budget period consumed delta : Int)
    (_h_req_0 : sched_ctx_state_valid budget period consumed = true)
    (h_req_1 : (delta > 0 ∧ delta ≤ SCHED_MAX_TICKS) ∧ consumed + delta ≤ budget) :
    sched_ctx_next_consumed budget period consumed delta ≤ budget ∧
      sched_ctx_next_consumed budget period consumed delta = consumed + delta := by
  dsimp only [sched_ctx_next_consumed]
  exact ⟨h_req_1.2, rfl⟩

theorem keel_sched_ctx_refill_requires_full_period (budget period elapsed : Int) :
    sched_ctx_can_refill budget period elapsed = true ↔
      (sched_ctx_params_valid budget period = true ∧ elapsed ≥ period) := by
  dsimp only [sched_ctx_can_refill]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem keel_sched_ctx_attenuate_monotonic_utilization
    (parent_budget parent_period req_budget req_period : Int)
    (hp : sched_ctx_params_valid parent_budget parent_period = true)
    (hnonzero : sched_ctx_attenuate_budget parent_budget parent_period req_budget req_period ≠ 0) :
    let cb := sched_ctx_attenuate_budget parent_budget parent_period req_budget req_period
    cb > 0 ∧ cb ≤ parent_budget ∧ req_period ≥ parent_period ∧ req_period ≤ SCHED_MAX_TICKS ∧
      cb ≤ req_budget ∧ cb ≤ req_period ∧ cb * parent_period ≤ parent_budget * req_period := by
  have hpv := (keel_sched_ctx_params_valid_sound parent_budget parent_period).mp hp
  dsimp only [sched_ctx_attenuate_budget] at hnonzero ⊢
  split at hnonzero
  · exact False.elim (hnonzero rfl)
  · next hrej =>
    simp only [hrej, ite_false]
    have hrb : req_budget > 0 := by
      cases Decidable.em (req_budget > 0) with
      | inl hpos => exact hpos
      | inr hnp => exact False.elim (hrej (Or.inl (Or.inl hnp)))
    have hrp_ge : req_period ≥ parent_period := by
      cases Decidable.em (req_period < parent_period) with
      | inl hlt => exact False.elim (hrej (Or.inl (Or.inr hlt)))
      | inr hge => omega
    have hrp_le : req_period ≤ SCHED_MAX_TICKS := by
      cases Decidable.em (req_period > SCHED_MAX_TICKS) with
      | inl hgt => exact False.elim (hrej (Or.inr hgt))
      | inr hle => omega
    split
    · next hle =>
      have h1 : req_budget * parent_period ≤ parent_budget * parent_period :=
        Int.mul_le_mul_of_nonneg_right hle (by omega)
      have h2 : parent_budget * parent_period ≤ parent_budget * req_period :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact ⟨hrb, hle, hrp_ge, hrp_le, Int.le_refl _, by omega, Int.le_trans h1 h2⟩
    · next hgt =>
      have h2 : parent_budget * parent_period ≤ parent_budget * req_period :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      exact ⟨hpv.2.2.1, Int.le_refl _, hrp_ge, hrp_le, by omega, by omega, h2⟩

theorem keel_sched_ctx_attenuated_ok_sound
    (parent_budget parent_period child_budget child_period : Int) :
    sched_ctx_attenuated_ok parent_budget parent_period child_budget child_period = true →
      sched_ctx_params_valid parent_budget parent_period = true ∧
        sched_ctx_params_valid child_budget child_period = true ∧
        child_budget ≤ parent_budget ∧
        child_period ≥ parent_period ∧
        child_budget * parent_period ≤ parent_budget * child_period := by
  intro h
  dsimp only [sched_ctx_attenuated_ok] at h
  split at h
  · simp at h
  · next hok =>
    have hmul : child_budget * parent_period ≤ parent_budget * child_period := by
      simpa [decide_eq_true_eq] using h
    have hp : sched_ctx_params_valid parent_budget parent_period = true := by
      cases hc : sched_ctx_params_valid parent_budget parent_period <;> simp_all
    have hch : sched_ctx_params_valid child_budget child_period = true := by
      cases hc : sched_ctx_params_valid child_budget child_period <;> simp_all
    have hcb : child_budget ≤ parent_budget := by
      cases Decidable.em (child_budget > parent_budget) with
      | inl hgt => exact False.elim (hok (Or.inl (Or.inr hgt)))
      | inr hle => omega
    have hcp : child_period ≥ parent_period := by
      cases Decidable.em (child_period < parent_period) with
      | inl hlt => exact False.elim (hok (Or.inr hlt))
      | inr hge => omega
    exact ⟨hp, hch, hcb, hcp, hmul⟩

theorem keel_sched_ctx_derive_chain_monotonic
    (b0 p0 b1 p1 b2 p2 : Int)
    (h01 : sched_ctx_attenuated_ok b0 p0 b1 p1 = true)
    (h12 : sched_ctx_attenuated_ok b1 p1 b2 p2 = true) :
    sched_ctx_attenuated_ok b0 p0 b2 p2 = true := by
  have a01 := keel_sched_ctx_attenuated_ok_sound b0 p0 b1 p1 h01
  have a12 := keel_sched_ctx_attenuated_ok_sound b1 p1 b2 p2 h12
  have hp0 := (keel_sched_ctx_params_valid_sound b0 p0).mp a01.1
  have hp2 := (keel_sched_ctx_params_valid_sound b2 p2).mp a12.2.1
  have hmul1 : b2 * p0 ≤ b0 * p0 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hmul2 : b0 * p0 ≤ b0 * p2 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hmul : b2 * p0 ≤ b0 * p2 := Int.le_trans hmul1 hmul2
  dsimp only [sched_ctx_attenuated_ok]
  split
  · next hbad =>
    exfalso
    rcases hbad with (((((((hbad | hbad) | hbad) | hbad) | hbad) | hbad) | hbad) | hbad)
    · exact hbad a01.1
    · exact hbad a12.2.1
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · simp [hmul]

-- Zero-Copy `SharedRing` Metatheory (32-bit io_uring Rollover & Slot Disjointness)

theorem keel_ring_slot_in_bounds (pos : Int) :
    0 ≤ ring_slot_raw pos ∧ ring_slot_raw pos < 16 := by
  dsimp only [ring_slot_raw]
  have h := tautBand_nonneg_mask_le pos 15 (by omega)
  omega

theorem keel_ring_slot_eq_emod16 (pos : Int)
    (hlo : 0 ≤ pos) (hhi : pos ≤ RING_POS_MAX) :
    ring_slot_raw pos = pos % 16 := by
  dsimp only [ring_slot_raw, tautBand, RING_POS_MAX] at hhi ⊢
  have hpos_nat : (BitVec.ofInt 64 pos).toNat = pos.toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have hm_nat : (BitVec.ofInt 64 15).toNat = 15 := by decide
  have hand : (BitVec.ofInt 64 pos &&& BitVec.ofInt 64 15).toNat = pos.toNat % 16 := by
    rw [BitVec.toNat_and, hpos_nat, hm_nat]
    simpa using (Nat.and_two_pow_sub_one_eq_mod pos.toNat 4)
  have hlt16 : pos.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [BitVec.toInt_eq_toNat_cond, hand]
  have hcond : 2 * (pos.toNat % 16) < 2^64 := by omega
  simp only [hcond, ite_true]
  omega

theorem keel_ring_next_pos_wrap (pos : Int)
    (hlo : 0 ≤ pos) (hhi : pos ≤ RING_POS_MAX) :
    0 ≤ ring_next_pos pos ∧ ring_next_pos pos ≤ RING_POS_MAX ∧
      ring_next_pos pos = (pos + 1) % RING_POS_MOD := by
  dsimp only [ring_next_pos, RING_POS_MAX, RING_POS_MOD] at hhi ⊢
  by_cases h : pos = 4294967295 <;> simp [h] <;> omega

theorem keel_ring_state_valid_sound (head tail : Int) :
    ring_state_valid head tail = true ↔
      (head ≤ RING_POS_MAX ∧ tail ≤ RING_POS_MAX ∧ ring_count_raw head tail ≤ 16) := by
  dsimp only [ring_state_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem keel_ring_full_rejects_push (head tail : Int)
    (hfull : ring_count_raw head tail = 16) :
    ring_can_push head tail = false := by
  dsimp only [ring_can_push]
  rw [hfull]
  simp

theorem keel_ring_empty_rejects_pop (head : Int)
    (hlo : 0 ≤ head) (hhi : head ≤ RING_POS_MAX) :
    ring_can_pop head head = false := by
  dsimp only [ring_can_pop, ring_count_raw, RING_POS_MAX, RING_POS_MOD] at hhi ⊢
  have h1 : ¬ (head > 4294967295) := by omega
  simp [h1]

theorem keel_ring_count_wrap_conservation (head tail : Int)
    (hh0 : 0 ≤ head) (ht0 : 0 ≤ tail)
    (hpush : ring_can_push head tail = true) :
    ring_count_raw head (ring_next_pos tail) = ring_count_raw head tail + 1 := by
  dsimp only [ring_can_push] at hpush
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpush
  dsimp only [ring_count_raw, ring_next_pos, RING_POS_MAX, RING_POS_MOD] at hpush ⊢
  repeat (first | omega | split)

theorem keel_ring_pop_wrap_conservation (head tail : Int)
    (hh0 : 0 ≤ head) (ht0 : 0 ≤ tail)
    (hpop : ring_can_pop head tail = true) :
    ring_count_raw (ring_next_pos head) tail = ring_count_raw head tail - 1 := by
  dsimp only [ring_can_pop] at hpop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpop
  dsimp only [ring_count_raw, ring_next_pos, RING_POS_MAX, RING_POS_MOD] at hpop ⊢
  repeat (first | omega | split)

theorem keel_ring_mpsc_claim_disjoint (head tail claim_tail k : Int)
    (hh0 : 0 ≤ head) (_ht0 : 0 ≤ tail) (hc0 : 0 ≤ claim_tail)
    (hclaim : ring_mpsc_can_claim head tail claim_tail = true)
    (hk0 : 0 ≤ k) (hklt : k < ring_count_raw head claim_tail) :
    ring_slot_raw claim_tail ≠ ring_slot_raw ((head + k) % RING_POS_MOD) := by
  dsimp only [ring_mpsc_can_claim] at hclaim
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hclaim
  have h_hmax : head ≤ RING_POS_MAX := hclaim.1.1.1.1.1
  have h_cmax : claim_tail ≤ RING_POS_MAX := hclaim.1.1.1.2
  have h_clt : ring_count_raw head claim_tail < 16 := hclaim.2
  have hslot_c := keel_ring_slot_eq_emod16 claim_tail hc0 h_cmax
  have hmod_bounds : 0 ≤ (head + k) % RING_POS_MOD ∧ (head + k) % RING_POS_MOD ≤ RING_POS_MAX := by
    dsimp only [RING_POS_MOD, RING_POS_MAX]
    omega
  have hslot_k := keel_ring_slot_eq_emod16 ((head + k) % RING_POS_MOD) hmod_bounds.1 hmod_bounds.2
  rw [hslot_c, hslot_k]
  dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD] at hklt h_clt h_hmax h_cmax ⊢
  omega

-- ============================================================================
-- 15. M3 Exact-Type Lean 4 Discharges (RV64 `boot` & AArch64 `boot_a64`)
-- ============================================================================

theorem keel_discharge_ring_slot_raw_ensures_0 :
    boot.taut_obl_prop_ring_slot_raw_ensures_0 := by
  intro pos
  exact (keel_ring_slot_in_bounds pos).2

theorem keel_discharge_ring_slot_ensures_0 :
    boot.taut_obl_prop_ring_slot_ensures_0 := by
  intro pos _h_alias
  dsimp only [boot.ring_slot]
  exact (keel_ring_slot_in_bounds pos).2

theorem keel_discharge_sched_ctx_decide_charge_ensures_0 :
    boot.taut_obl_prop_sched_ctx_decide_charge_ensures_0 := by
  intro budget period consumed delta
  by_cases h : boot.sched_ctx_decide_charge budget period consumed delta = boot.SchedChargeDecision.Charged
  · right
    have res := keel_sched_ctx_charge_preserves_budget_bound budget period consumed delta h
    exact ⟨⟨⟨res.1, res.2.1⟩, res.2.2.1⟩, res.2.2.2⟩
  · left; exact h

theorem keel_discharge_sched_ctx_next_consumed_ensures_0 :
    boot.taut_obl_prop_sched_ctx_next_consumed_ensures_0 := by
  intro budget period consumed delta h_req_0 h_req_1
  exact keel_sched_ctx_next_consumed_bound budget period consumed delta h_req_0 h_req_1

theorem keel_discharge_sched_ctx_attenuate_budget_ensures_0 :
    boot.taut_obl_prop_sched_ctx_attenuate_budget_ensures_0 := by
  intro parent_budget parent_period req_budget req_period h_req_0
  have hpv := (keel_sched_ctx_params_valid_sound parent_budget parent_period).mp h_req_0
  dsimp only [boot.sched_ctx_attenuate_budget]
  split
  · omega
  · split <;> omega

theorem keel_discharge_sched_ctx_attenuate_budget_ensures_1 :
    boot.taut_obl_prop_sched_ctx_attenuate_budget_ensures_1 := by
  intro parent_budget parent_period req_budget req_period h_req_0
  by_cases hz : boot.sched_ctx_attenuate_budget parent_budget parent_period req_budget req_period = 0
  · left; exact hz
  · right
    have hm := keel_sched_ctx_attenuate_monotonic_utilization parent_budget parent_period req_budget req_period h_req_0 hz
    exact ⟨⟨⟨hm.2.2.1, hm.2.2.2.1⟩, hm.2.2.2.2.1⟩, hm.2.2.2.2.2.1⟩

theorem keel_discharge_sched_ctx_attenuated_ok_ensures_0 :
    boot.taut_obl_prop_sched_ctx_attenuated_ok_ensures_0 := by
  intro parent_budget parent_period child_budget child_period
  by_cases h : boot.sched_ctx_attenuated_ok parent_budget parent_period child_budget child_period = true
  · right
    have hs := keel_sched_ctx_attenuated_ok_sound parent_budget parent_period child_budget child_period h
    exact ⟨⟨⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩, hs.2.2.2.1⟩, hs.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_a64_ring_slot_raw_ensures_0 :
    boot_a64.taut_obl_prop_ring_slot_raw_ensures_0 :=
  keel_discharge_ring_slot_raw_ensures_0

theorem keel_discharge_a64_ring_slot_ensures_0 :
    boot_a64.taut_obl_prop_ring_slot_ensures_0 :=
  keel_discharge_ring_slot_ensures_0

theorem keel_discharge_a64_sched_ctx_decide_charge_ensures_0 :
    boot_a64.taut_obl_prop_sched_ctx_decide_charge_ensures_0 := by
  intro budget period consumed delta
  dsimp only [boot_a64.sched_ctx_decide_charge]
  split
  · left; decide
  · next h1 =>
    split
    · left; decide
    · next h2 =>
      right
      have hsv : boot_a64.sched_ctx_state_valid budget period consumed = true := by
        cases hc : boot_a64.sched_ctx_state_valid budget period consumed <;> simp_all
      have hdpos : delta > 0 := by
        cases Decidable.em (delta > 0) with
        | inl hp => exact hp
        | inr hnp => exact False.elim (h1 (Or.inr hnp))
      exact ⟨⟨⟨hsv, hdpos⟩, by omega⟩, by omega⟩

theorem keel_discharge_a64_sched_ctx_next_consumed_ensures_0 :
    boot_a64.taut_obl_prop_sched_ctx_next_consumed_ensures_0 :=
  keel_discharge_sched_ctx_next_consumed_ensures_0

theorem keel_discharge_a64_sched_ctx_attenuate_budget_ensures_0 :
    boot_a64.taut_obl_prop_sched_ctx_attenuate_budget_ensures_0 :=
  keel_discharge_sched_ctx_attenuate_budget_ensures_0

theorem keel_discharge_a64_sched_ctx_attenuate_budget_ensures_1 :
    boot_a64.taut_obl_prop_sched_ctx_attenuate_budget_ensures_1 :=
  keel_discharge_sched_ctx_attenuate_budget_ensures_1

theorem keel_discharge_a64_sched_ctx_attenuated_ok_ensures_0 :
    boot_a64.taut_obl_prop_sched_ctx_attenuated_ok_ensures_0 :=
  keel_discharge_sched_ctx_attenuated_ok_ensures_0

-- ============================================================================
-- 16. R3 & R4 Permanent Formal Regression Proofs (`core/ring.taut`)
-- ============================================================================

-- Pinned to `core/ring.taut::ring_cursor_next` (R3 permanent formal regression proof):
-- Strictly bounds 64-bit monotonic cursor advancement within `RING_CURSOR_MAX`, and proves
-- `RING_CURSOR_MAX` itself cannot advance without exceeding the bound!
theorem keel_ring_cursor_next_bounded (cursor : Int)
    (h_lo : 0 ≤ cursor) (h_lt : cursor < RING_CURSOR_MAX) :
    ring_cursor_next cursor ≤ RING_CURSOR_MAX ∧
    ring_cursor_next cursor = cursor + 1 ∧
    ring_cursor_next RING_CURSOR_MAX > RING_CURSOR_MAX := by
  dsimp only [ring_cursor_next, RING_CURSOR_MAX] at h_lt ⊢
  omega

-- Pinned to `core/ring.taut::ring_classify_publish_snapshot` (R4 permanent formal regression proof):
-- Proves directly on the live production snapshot classifier:
--   (1) Any valid ticket `< RING_CURSOR_MAX` encountering a torn snapshot (`head2 ≠ head`,
--       including `(head=0, tail=15, claim=17, head2=1, ticket=15)`) returns `2` (`RetryTorn`) — NEVER `3` (`InvalidSlot`)!
--   (2) Any consistent ordered snapshot (`head2 = head`, `head ≤ tail ≤ claim ≤ RING_CURSOR_MAX`,
--       `claim ≤ head + 16`) with a valid unpublished reservation (`tail ≤ ticket < claim`)
--       returns `0` (`ReadyToPublish`) or `1` (`WouldBlock`) — NEVER `3` (`InvalidSlot`)!
--   (3) Any unreserved (`ticket ≥ claim`) or stale (`ticket < tail`) ticket with stable `head2 = head`
--       fails closed with `3` (`InvalidSlot`)!
theorem keel_ring_publish_torn_snapshot_retries
    (head tail claim head2 ticket : Int) :
    (ticket < RING_CURSOR_MAX → head2 ≠ head →
      ring_classify_publish_snapshot head tail claim head2 ticket = 2) ∧
    (head2 = head → head ≤ tail → tail ≤ claim → claim ≤ RING_CURSOR_MAX →
      tail ≤ head + 16 → claim ≤ head + 16 →
      tail ≤ ticket → ticket < claim →
      (ring_classify_publish_snapshot head tail claim head2 ticket = 0 ∨
       ring_classify_publish_snapshot head tail claim head2 ticket = 1)) ∧
    (head2 = head → (ticket ≥ claim ∨ ticket < tail) →
      ring_classify_publish_snapshot head tail claim head2 ticket = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlt hne
    dsimp only [ring_classify_publish_snapshot]
    have hnge : ¬ (ticket ≥ RING_CURSOR_MAX) := by omega
    simp [hnge, hne]
  · intro heq hht htc hcm hth hch htt htc2
    dsimp only [ring_classify_publish_snapshot]
    have hnge : ¬ (ticket ≥ RING_CURSOR_MAX) := by omega
    have hord : ring_cursors_ordered head tail claim = true := by
      dsimp only [ring_cursors_ordered]
      simp [hht, htc, hcm, hth, hch]
    have hinv : ¬ (ticket ≥ claim ∨ ticket < tail) := by omega
    rw [if_neg hnge, if_neg (by omega), if_neg (by simp [hord]), if_neg hinv]
    by_cases hteq : tail = ticket
    · left; rw [if_neg (by omega)]
    · right; rw [if_pos hteq]
  · intro heq hbad
    dsimp only [ring_classify_publish_snapshot]
    by_cases hge : ticket ≥ RING_CURSOR_MAX
    · simp [hge]
    · by_cases hord : ring_cursors_ordered head tail claim = true
      · simp [hge, heq, hord, hbad]
      · simp [hge, heq, hord]

-- ============================================================================
-- 17. M4 Static `.rodata` XIP ROMFS Proofs & Exact-Type Discharges (`core/romfs.taut`)
-- ============================================================================

-- Pinned to `core/romfs.taut::romfs_slice_in_bounds`
theorem keel_romfs_slice_in_bounds_sound (off slice_len total_len : Int) :
    romfs_slice_in_bounds off slice_len total_len = true ↔
      (off ≤ total_len ∧ slice_len ≤ total_len ∧ off + slice_len ≤ total_len) := by
  dsimp only [romfs_slice_in_bounds]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

-- Pinned to `core/romfs.taut::romfs_entry_bounds_ok`
theorem keel_romfs_all_entries_in_bounds (id : Int)
    (hlo : 0 ≤ id) (hhi : id < 4) :
    romfs_entry_bounds_ok id = true ∧
      romfs_entry_name_off id + romfs_entry_name_len id ≤ romfs_entry_data_off id ∧
      romfs_entry_data_off id + romfs_entry_data_len id ≤ ROMFS_BLOB_LEN := by
  have hcases : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

-- Proves every consecutive asset pair in the packed `.rodata` XIP blob is strictly non-overlapping!
theorem keel_romfs_entries_disjoint (i j : Int)
    (hi : 0 ≤ i ∧ i < 4) (hj : 0 ≤ j ∧ j < 4) (hlt : i < j) :
    romfs_entry_data_off i + romfs_entry_data_len i ≤ romfs_entry_name_off j := by
  have hci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hcj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hci with rfl | rfl | rfl | rfl <;>
    rcases hcj with rfl | rfl | rfl | rfl <;>
    first | omega | decide

-- Pinned to `core/romfs.taut::romfs_byte_offset`
theorem keel_romfs_byte_offset_in_bounds (id rel_off : Int)
    (hid : 0 ≤ id ∧ id < 4) (hrel : 0 ≤ rel_off ∧ rel_off < romfs_entry_data_len id) :
    0 ≤ romfs_byte_offset id rel_off ∧ romfs_byte_offset id rel_off < ROMFS_BLOB_LEN := by
  have hcases : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (dsimp only [romfs_byte_offset, romfs_entry_data_off, romfs_entry_data_len, ROMFS_BLOB_LEN] at hrel ⊢; omega)

-- Pinned to `core/romfs.taut::romfs_name_byte_offset`
theorem keel_romfs_name_offset_in_bounds (id rel_off : Int)
    (hid : 0 ≤ id ∧ id < 4) (hrel : 0 ≤ rel_off ∧ rel_off < romfs_entry_name_len id) :
    0 ≤ romfs_name_byte_offset id rel_off ∧ romfs_name_byte_offset id rel_off < ROMFS_BLOB_LEN := by
  have hcases : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (dsimp only [romfs_name_byte_offset, romfs_entry_name_off, romfs_entry_name_len, ROMFS_BLOB_LEN] at hrel ⊢; omega)

-- Pinned to `core/romfs.taut::romfs_read_byte_at`
-- Directly proves on the live exported `.rodata` byte array that all 4 static asset names are
-- pairwise distinct (differing in length or first byte), guaranteeing deterministic injective lookup!
theorem keel_romfs_names_injective (i j : Int)
    (hi : 0 ≤ i ∧ i < 4) (hj : 0 ≤ j ∧ j < 4) (hne : i ≠ j) :
    romfs_entry_name_len i ≠ romfs_entry_name_len j ∨
      romfs_read_byte_at (romfs_name_byte_offset i 0) ≠ romfs_read_byte_at (romfs_name_byte_offset j 0) := by
  have hci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hcj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hci with rfl | rfl | rfl | rfl <;>
    rcases hcj with rfl | rfl | rfl | rfl <;>
    first | (exfalso; exact hne rfl) | (left; decide) | (right; decide)

-- Helper: pure Nat modular reduction of `romfs_checksum_step` (zero 2^64 BitVec unfolding needed!).
private theorem romfs_checksum_step_nat (a c : Nat) (ha : a < 4294967296) (hc : c < 256) :
    romfs_checksum_step (a : Int) (c : Int) = (((a * 33) % 4294967296 ^^^ c : Nat) : Int) := by
  have hmul32_eq :
      tautBand ((a : Int) * 33) 4294967295 = (((a * 33) % 4294967296 : Nat) : Int) := by
    dsimp only [tautBand]
    have hmul_int : (a : Int) * 33 = ((a * 33 : Nat) : Int) := by omega
    rw [hmul_int, BitVec.ofInt_natCast]
    have hmask : BitVec.ofInt 64 4294967295 = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
    rw [hmask, BitVec.toInt_eq_toNat_cond]
    have htoNat :
        (BitVec.ofNat 64 (a * 33) &&& BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = (a * 33) % 4294967296 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hsub : (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
      rw [hsub, Nat.and_two_pow_sub_one_eq_mod]
      have hmod_lt : a * 33 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hmod_lt]
    rw [htoNat]
    have hlt63 : 2 * ((a * 33) % 4294967296) < 2 ^ 64 := by
      have : (a * 33) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
      omega
    simp [hlt63]
  dsimp only [romfs_checksum_step]
  rw [hmul32_eq]
  dsimp only [tautBxor]
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_cond]
  have hlt1 : (a * 33) % 4294967296 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hxor_toNat :
      (BitVec.ofNat 64 ((a * 33) % 4294967296) ^^^ BitVec.ofNat 64 c).toNat =
        ((a * 33) % 4294967296) ^^^ c := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm1 : ((a * 33) % 4294967296) % 2 ^ 64 = (a * 33) % 4294967296 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : c % 2 ^ 64 = c := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]
  rw [hxor_toNat]
  have hxor_lt32 : ((a * 33) % 4294967296) ^^^ c < 2 ^ 32 :=
    Nat.xor_lt_two_pow hlt1 (by omega)
  have hlt63 : 2 * (((a * 33) % 4294967296) ^^^ c) < 2 ^ 64 := by omega
  simp [hlt63]

-- Pinned to `core/romfs.taut::romfs_checksum_step`
-- Substantive width-sensitive 32-bit modular correspondence: proves that the exported 64-bit
-- `romfs_checksum_step` matches an independent 32-bit `BitVec 32` DJB2-XOR specification
-- `((acc_32 * 33) ^^^ b_32).toNat` for ALL `0 ≤ acc < 2^32` and `0 ≤ b < 256`, and always stays
-- strictly inside `[0, 2^32)` (eliminating any 32-bit MCU vs 64-bit host arithmetic drift!).
theorem keel_romfs_checksum_step_u32_sound (acc b : Int)
    (ha0 : 0 ≤ acc) (ha1 : acc < 4294967296)
    (hb0 : 0 ≤ b) (hb1 : b < 256) :
    romfs_checksum_step acc b =
      ((((BitVec.ofInt 32 acc * 33#32) ^^^ BitVec.ofInt 32 b).toNat : Nat) : Int) ∧
    0 ≤ romfs_checksum_step acc b ∧
    romfs_checksum_step acc b < 4294967296 := by
  obtain ⟨a, rfl⟩ : ∃ n : Nat, acc = (n : Int) := ⟨acc.toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ n : Nat, b = (n : Int) := ⟨b.toNat, by omega⟩
  have ha_nat : a < 4294967296 := by omega
  have hc_nat : c < 256 := by omega
  have hstep := romfs_checksum_step_nat a c ha_nat hc_nat
  have hspec32 :
      ((BitVec.ofInt 32 (a : Int) * 33#32) ^^^ BitVec.ofInt 32 (c : Int)).toNat =
        ((a * 33) % 4294967296) ^^^ c := by
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    rw [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm_a : a % 2 ^ 32 = a := Nat.mod_eq_of_lt (by omega)
    have hm_33 : 33 % 2 ^ 32 = 33 := by decide
    have hm_c : c % 2 ^ 32 = c := Nat.mod_eq_of_lt (by omega)
    rw [hm_a, hm_33, hm_c]
  have hlt_mod : (a * 33) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hxor_lt : ((a * 33) % 2 ^ 32) ^^^ c < 2 ^ 32 :=
    Nat.xor_lt_two_pow hlt_mod (by omega)
  rw [hstep, hspec32]
  exact ⟨rfl, by omega, by omega⟩

-- Independent recursive fold specification for `romfs_asset_checksum` over live exported `.rodata` bytes.
def romfs_fold_checksum (id : Int) : Nat → Int
  | 0 => ROMFS_CHECKSUM_SEED
  | n + 1 =>
      romfs_checksum_step (romfs_fold_checksum id n)
        (romfs_read_byte_at (romfs_byte_offset id (n : Int)))

private theorem romfs_read_byte_at_range (idx : Int) :
    0 ≤ romfs_read_byte_at idx ∧ romfs_read_byte_at idx < 256 := by
  dsimp only [romfs_read_byte_at, tautIdx]
  split
  · exact ⟨by decide, by decide⟩
  · have hbound : ∀ (xs : List Int) (i : Nat), (∀ x ∈ xs, 0 ≤ x ∧ x < 256) → 0 ≤ xs.getD i 0 ∧ xs.getD i 0 < 256 := by
      intro xs
      induction xs with
      | nil => intro i _; simp [List.getD]
      | cons y ys ihl =>
          intro i hall
          cases i with
          | zero =>
              have hy := hall y (List.Mem.head ys)
              simpa [List.getD] using hy
          | succ m =>
              have htail := ihl m (fun x hx => hall x (List.Mem.tail y hx))
              simpa [List.getD] using htail
    exact hbound _ _ (by decide)

private def romfs_fold_nat (id : Int) : Nat → Nat
  | 0 => 5381
  | n + 1 =>
      ((romfs_fold_nat id n * 33) % 4294967296) ^^^
        (romfs_read_byte_at (romfs_byte_offset id (n : Int))).toNat

private theorem romfs_fold_nat_lt (id : Int) (n : Nat) :
    romfs_fold_nat id n < 4294967296 := by
  induction n with
  | zero =>
      unfold romfs_fold_nat
      decide
  | succ k ih =>
      unfold romfs_fold_nat
      have hr := romfs_read_byte_at_range (romfs_byte_offset id (k : Int))
      have hlt_mod : (romfs_fold_nat id k * 33) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hxor_lt : ((romfs_fold_nat id k * 33) % 2 ^ 32) ^^^ (romfs_read_byte_at (romfs_byte_offset id (k : Int))).toNat < 2 ^ 32 :=
        Nat.xor_lt_two_pow hlt_mod (by omega)
      exact hxor_lt

private theorem romfs_fold_checksum_eq_nat (id : Int) (n : Nat) :
    romfs_fold_checksum id n = (romfs_fold_nat id n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold romfs_fold_checksum romfs_fold_nat
      rw [ih]
      have hr := romfs_read_byte_at_range (romfs_byte_offset id (k : Int))
      have hb_eq :
          romfs_read_byte_at (romfs_byte_offset id (k : Int)) =
            ((romfs_read_byte_at (romfs_byte_offset id (k : Int))).toNat : Int) := by
        omega
      rw [hb_eq]
      exact romfs_checksum_step_nat (romfs_fold_nat id k) _ (romfs_fold_nat_lt id k) (by omega)

-- Directly verifies exact 32-bit golden checksums of ALL 4 `.rodata` XIP assets in Lean 4's kernel,
-- matching the live RV32 & ARMv7E-M QEMU UART banner digest `crc=0x258abad9`!
theorem keel_romfs_asset_checksums_exact :
    romfs_fold_checksum 0 14 = 0x258ABAD9 ∧
    romfs_fold_checksum 1 11 = 0xB8EB9326 ∧
    romfs_fold_checksum 2 19 = 0x06A5EDE9 ∧
    romfs_fold_checksum 3 13 = 0xB26FA9E0 := by
  rw [romfs_fold_checksum_eq_nat, romfs_fold_checksum_eq_nat,
      romfs_fold_checksum_eq_nat, romfs_fold_checksum_eq_nat]
  exact ⟨by decide, by decide, by decide, by decide⟩

-- Exact-Type Discharges for M4 ROMFS Obligations (RV64 `boot` & AArch64 `boot_a64`)

theorem keel_discharge_romfs_byte_offset_ensures_0 :
    boot.taut_obl_prop_romfs_byte_offset_ensures_0 := by
  intro id rel_off h_req_0
  dsimp only [boot.romfs_byte_offset, boot.romfs_entry_data_off, boot.romfs_entry_data_len] at h_req_0 ⊢
  repeat (first | omega | split)

theorem keel_discharge_romfs_name_byte_offset_ensures_0 :
    boot.taut_obl_prop_romfs_name_byte_offset_ensures_0 := by
  intro id rel_off h_req_0
  dsimp only [boot.romfs_name_byte_offset, boot.romfs_entry_name_off, boot.romfs_entry_name_len] at h_req_0 ⊢
  repeat (first | omega | split)

theorem keel_discharge_a64_romfs_byte_offset_ensures_0 :
    boot_a64.taut_obl_prop_romfs_byte_offset_ensures_0 :=
  keel_discharge_romfs_byte_offset_ensures_0

theorem keel_discharge_a64_romfs_name_byte_offset_ensures_0 :
    boot_a64.taut_obl_prop_romfs_name_byte_offset_ensures_0 :=
  keel_discharge_romfs_name_byte_offset_ensures_0
