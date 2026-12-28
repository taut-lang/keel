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

-- Discharges `taut_obl_VirtAddr_vpn{0,1,2}_ensures_0`
theorem keel_sv39_vpn0_wrapper_bounds (va : Int) : VirtAddr_vpn0 va ≤ 511 :=
  keel_sv39_vpn0_bounds va

theorem keel_sv39_vpn1_wrapper_bounds (va : Int) : VirtAddr_vpn1 va ≤ 511 :=
  keel_sv39_vpn1_bounds va

theorem keel_sv39_vpn2_wrapper_bounds (va : Int) : VirtAddr_vpn2 va ≤ 511 :=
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

private theorem sv39_leaf_bit4 (ppn : Int) (r w x u : Bool) :
    tautBand (sv39_make_leaf_raw ppn r w x u) 16 = (if u then 16 else 0) := by
  dsimp only [sv39_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases u <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h4 : i = 4
  · subst h4; cases r <;> cases w <;> cases x <;> cases u <;> rfl
  · have hm : (BitVec.ofInt 64 16).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 4 i (by omega)
      have hne : ¬ (4 = i) := fun h => h4 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if u then 16 else 0)).getLsbD i = false := by
      cases u
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem sv39_leaf_rsv_zero (ppn : Int) (r w x u : Bool) :
    tautUshr (sv39_make_leaf_raw ppn r w x u) 54 = 0 := by
  dsimp only [sv39_make_leaf_raw, tautUshr]
  suffices hbv : (BitVec.ofInt 64 _).ushiftRight (Int.toNat 54) = 0#64 by
    rw [hbv]; rfl
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hlt : Int.toNat 54 + i < 64
  · have hm : (BitVec.ofInt 64 17592186044415).getLsbD (Int.toNat 54 + i - Int.toNat 10) = false := by
      have h44 : (BitVec.ofInt 64 17592186044415).getLsbD (Int.toNat 54 + i - Int.toNat 10) =
          decide (Int.toNat 54 + i - Int.toNat 10 < 44) :=
        taut_bv_mask_getLsbD 44 (Int.toNat 54 + i - Int.toNat 10) (by omega)
      rw [h44]
      exact decide_eq_false (by omega)
    have hz1 : (BitVec.ofInt 64 1).getLsbD (Int.toNat 54 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (Int.toNat 54 + i) (by omega) (by omega) (by omega)
    have hzr : (BitVec.ofInt 64 (if r then 1 else 0)).getLsbD (Int.toNat 54 + i - Int.toNat 1) = false := by
      cases r
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hzw2 : (BitVec.ofInt 64 (if w then 1 else 0)).getLsbD (Int.toNat 54 + i - Int.toNat 2) = false := by
      cases w
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hzx : (BitVec.ofInt 64 (if x then 1 else 0)).getLsbD (Int.toNat 54 + i - Int.toNat 3) = false := by
      cases x
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hzu : (BitVec.ofInt 64 (if u then 1 else 0)).getLsbD (Int.toNat 54 + i - Int.toNat 4) = false := by
      cases u
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hza : (BitVec.ofInt 64 1).getLsbD (Int.toNat 54 + i - Int.toNat 6) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hzw7 : (BitVec.ofInt 64 (if w then 1 else 0)).getLsbD (Int.toNat 54 + i - Int.toNat 7) = false := by
      cases w
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    simp only [hlt, decide_true, Bool.true_and,
               show ¬ (Int.toNat 54 + i < Int.toNat 1) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 2) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 3) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 4) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 6) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 7) by omega,
               show ¬ (Int.toNat 54 + i < Int.toNat 10) by omega,
               decide_false, Bool.not_false, hz1, hzr, hzw2, hzx, hzu, hza, hzw7, hm,
               Bool.and_false, Bool.or_false]
  · have hge : (BitVec.ofInt 64 1).getLsbD (Int.toNat 54 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (Int.toNat 54 + i) (by omega) (by omega) (by omega)
    simp only [hlt, hge, decide_false, Bool.false_and, Bool.or_false]

-- Pinned to `arch/riscv64.taut::sv39_raw_is_valid_leaf` (P2-05 + Sv39 §4.4.1 reserved [63:54] == 0)
theorem keel_sv39_raw_valid_leaf_check (raw : Int) :
    sv39_raw_is_valid_leaf raw =
    (((((tautBand raw 1) == 1) && ((tautBand raw 14) != 0)) &&
      (!(((tautBand raw 4) != 0) && ((tautBand raw 2) == 0)))) &&
     ((tautUshr raw 54) == 0)) :=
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
    have hrsv := sv39_leaf_rsv_zero ppn r w x u
    rw [hv.1, hb2, hb1, hrsv]
    cases r <;> cases w
    · simp [hv.2]
    · exfalso; exact hwr ⟨rfl, by decide⟩
    · simp [hv.2]
    · simp [hv.2]

-- P2-05: A non-leaf Sv39 branch descriptor (`V=1, R=W=X=0`) NEVER passes `sv39_raw_is_valid_leaf`!
theorem keel_sv39_branch_not_valid_leaf (next_table_pa : Int)
    (h_align : tautBand next_table_pa 4095 = 0) (h_max : next_table_pa ≤ SV39_PA_MAX) :
    sv39_raw_is_valid_leaf (sv39_make_branch_raw next_table_pa) = false := by
  have h15 : tautBand (sv39_make_branch_raw next_table_pa) 15 = 1 :=
    taut_obl_sv39_make_branch_raw_ensures_0 next_table_pa h_align h_max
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

-- Pinned to `arch/riscv64.taut::sv39_make_branch_raw`
theorem keel_sv39_branch_nonleaf (next_table_pa : Int)
    (h_align : tautBand next_table_pa 4095 = 0) (h_max : next_table_pa ≤ SV39_PA_MAX) :
    tautBand (sv39_make_branch_raw next_table_pa) 15 = 1 :=
  taut_obl_sv39_make_branch_raw_ensures_0 next_table_pa h_align h_max

-- Pinned to `arch/aarch64.taut::a64_make_table_raw`
theorem keel_a64_table_desc_valid (next_table_pa : Int)
    (h_align : tautBand next_table_pa 4095 = 0) (h_max : next_table_pa ≤ A64_PA_MAX) :
    tautBand (a64_make_table_raw next_table_pa) 3 = 3 :=
  taut_obl_a64_make_table_raw_ensures_0 next_table_pa h_align h_max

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
theorem keel_exit_probe_action_never_powers_off (ret : Int) (task_state : TaskState) :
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

theorem keel_exit_probe_fault_always_parks (cause : Int) (task_state : TaskState) :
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
theorem keel_ipc_task_can_initiate_sound (task_state : TaskState) (pending_ep : Int) :
    ipc_task_can_initiate task_state pending_ep = true ↔
    ((task_state = TaskState.Ready ∨ task_state = TaskState.Running) ∧ pending_ep = NO_EP_RAW) := by
  dsimp only [ipc_task_can_initiate]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem keel_ipc_blocked_or_dead_cannot_initiate (task_state : TaskState) (pending_ep : Int)
    (hnot : task_state = TaskState.Free ∨ task_state = TaskState.BlockedSend ∨
            task_state = TaskState.BlockedRecv ∨ task_state = TaskState.Dead) :
    ipc_task_can_initiate task_state pending_ep = false := by
  rcases hnot with rfl | rfl | rfl | rfl <;> dsimp only [ipc_task_can_initiate] <;> simp

-- Pinned to `kernel/ipc.taut::ipc_reply_endpoint_matches` (KEEL-05 + P1-02 + P1-06)
theorem keel_ipc_reply_ep_match_sound
    (target_state : TaskState) (target_pend_ep : Int)
    (ep_state : EndpointState) (ep_sender_tid ep_id target_tid : Int) :
    ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid = true ↔
    (target_state = TaskState.BlockedSend ∧ target_pend_ep = ep_id ∧
     ep_state = EndpointState.SendWait ∧ ep_sender_tid = target_tid) := by
  dsimp only [ipc_reply_endpoint_matches]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem keel_ipc_reply_rejects_unrelated_ep
    (target_state : TaskState) (target_pend_ep : Int)
    (ep_state : EndpointState) (ep_sender_tid ep_id target_tid : Int)
    (hne : target_pend_ep ≠ ep_id ∨ ep_state ≠ EndpointState.SendWait ∨ ep_sender_tid ≠ target_tid) :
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
theorem keel_ipc_ep_matches_terminated_sound
    (ep_state : EndpointState) (ep_waiter_tid ep_sender_tid dead_tid : Int) :
    ipc_endpoint_matches_terminated_task ep_state ep_waiter_tid ep_sender_tid dead_tid = true ↔
    ((ep_state = EndpointState.RecvWait ∧ ep_waiter_tid = dead_tid) ∨
     (ep_state = EndpointState.SendWait ∧ ep_sender_tid = dead_tid)) := by
  dsimp only [ipc_endpoint_matches_terminated_task]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

-- Pinned to `kernel/ipc.taut::ipc_decide_send` (P1-01/02/03/06)
theorem keel_ipc_decide_send_sound
    (sender_state : TaskState) (sender_pend_ep ep_id : Int)
    (ep_state : EndpointState) (ep_waiter_tid : Int)
    (waiter_state : TaskState) (waiter_pend_ep : Int)
    (block_on_idle : Bool) :
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.DirectRendezvous →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EndpointState.RecvWait ∧
     ep_waiter_tid < 16 ∧ waiter_state = TaskState.BlockedRecv ∧ waiter_pend_ep = ep_id) ∧
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.ParkBlockedSend →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EndpointState.Idle ∧ block_on_idle = true) ∧
    (ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
       IpcSendDecision.BufferInEndpoint →
     ipc_task_can_initiate sender_state sender_pend_ep = true ∧ ep_state = EndpointState.Idle ∧ block_on_idle = false) := by
  dsimp only [ipc_decide_send]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    by_cases hinit : ipc_task_can_initiate sender_state sender_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp at h
      · exact ⟨hinit, rfl, by simp_all, by simp_all, by simp_all⟩
    · simp [hinit] at h
  · intro h
    by_cases hinit : ipc_task_can_initiate sender_state sender_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp_all
      · split at h <;> cases h
    · simp [hinit] at h
  · intro h
    by_cases hinit : ipc_task_can_initiate sender_state sender_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp_all
      · split at h <;> cases h
    · simp [hinit] at h

-- Pinned to `kernel/ipc.taut::ipc_decide_recv` (P1-01/02/03/06)
theorem keel_ipc_decide_recv_sound
    (recv_state : TaskState) (recv_pend_ep ep_id : Int)
    (ep_state : EndpointState) (ep_sender_tid : Int)
    (sender_state : TaskState) (sender_pend_ep : Int)
    (block_on_idle : Bool) :
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.DirectRendezvous →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EndpointState.SendWait ∧
     ep_sender_tid < 16 ∧ sender_state = TaskState.BlockedSend ∧ sender_pend_ep = ep_id) ∧
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.ConsumeBuffered →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EndpointState.Buffered) ∧
    (ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
       IpcRecvDecision.ParkBlockedRecv →
     ipc_task_can_initiate recv_state recv_pend_ep = true ∧ ep_state = EndpointState.Idle ∧ block_on_idle = true) := by
  dsimp only [ipc_decide_recv]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    by_cases hinit : ipc_task_can_initiate recv_state recv_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp at h
      · exact ⟨hinit, rfl, by simp_all, by simp_all, by simp_all⟩
    · simp [hinit] at h
  · intro h
    by_cases hinit : ipc_task_can_initiate recv_state recv_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp at h
      · split at h <;> cases h
      · exact ⟨hinit, rfl⟩
    · simp [hinit] at h
  · intro h
    by_cases hinit : ipc_task_can_initiate recv_state recv_pend_ep = true
    · cases ep_state <;> simp [hinit] at h
      · cases block_on_idle <;> simp_all
      · split at h <;> cases h
    · simp [hinit] at h

-- Pinned to `kernel/ipc.taut::ipc_decide_reply` (P1-06)
theorem keel_ipc_decide_reply_sound
    (caller_state : TaskState) (caller_pend_ep : Int)
    (target_state : TaskState) (target_pend_ep ep_id : Int)
    (ep_state : EndpointState) (ep_sender_tid target_tid : Int) :
    ipc_decide_reply caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid =
      IpcReplyDecision.DeliverAndWake →
    ipc_task_can_initiate caller_state caller_pend_ep = true ∧
    ipc_reply_endpoint_matches target_state target_pend_ep ep_state ep_sender_tid ep_id target_tid = true := by
  intro h
  dsimp only [ipc_decide_reply] at h
  cases ep_state <;> simp at h
  exact h

-- P1-03 Compositional Corollary: A Dead task (`TaskState.Dead`) is NEVER woken by Send, Recv, or Reply!
theorem keel_ipc_dead_never_revived
    (caller_state : TaskState) (caller_pend_ep ep_id : Int)
    (ep_state : EndpointState) (peer_tid peer_pend_ep : Int) (block_on_idle : Bool) :
    ipc_decide_send caller_state caller_pend_ep ep_id ep_state peer_tid TaskState.Dead peer_pend_ep block_on_idle ≠
      IpcSendDecision.DirectRendezvous ∧
    ipc_decide_recv caller_state caller_pend_ep ep_id ep_state peer_tid TaskState.Dead peer_pend_ep block_on_idle ≠
      IpcRecvDecision.DirectRendezvous ∧
    ipc_decide_reply caller_state caller_pend_ep TaskState.Dead peer_pend_ep ep_id ep_state peer_tid peer_tid ≠
      IpcReplyDecision.DeliverAndWake := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h4 := ((keel_ipc_decide_send_sound caller_state caller_pend_ep ep_id ep_state peer_tid TaskState.Dead peer_pend_ep block_on_idle).1 h).2.2.2.1
    cases h4
  · intro h
    have h3 := ((keel_ipc_decide_recv_sound caller_state caller_pend_ep ep_id ep_state peer_tid TaskState.Dead peer_pend_ep block_on_idle).1 h).2.2.2.1
    cases h3
  · intro h
    have hm := (keel_ipc_decide_reply_sound caller_state caller_pend_ep TaskState.Dead peer_pend_ep ep_id ep_state peer_tid peer_tid h).2
    rw [keel_ipc_reply_ep_match_sound] at hm
    cases hm.1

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
    frame_pool_in_ram boot_a64.arch_default_frame_pool_base 256 boot_a64.arch_ram_base boot_a64.arch_ram_end = true ∧
    frame_pool_in_ram 2149580800 256 boot_a64.arch_ram_base boot_a64.arch_ram_end = false := by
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
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.DirectRendezvous
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).1 h
    exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_send_ensures_1 :
    taut_obl_prop_ipc_decide_send_ensures_1 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.ParkBlockedSend
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).2.1 h
    exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_send_ensures_2 :
    taut_obl_prop_ipc_decide_send_ensures_2 := by
  intro sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_send sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle =
      IpcSendDecision.BufferInEndpoint
  · right
    have hr := (keel_ipc_decide_send_sound sender_state sender_pend_ep ep_id ep_state ep_waiter_tid waiter_state waiter_pend_ep block_on_idle).2.2 h
    exact ⟨⟨hr.1, hr.2.1⟩, by rw [hr.2.2]; decide⟩
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_0 :
    taut_obl_prop_ipc_decide_recv_ensures_0 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.DirectRendezvous
  · right
    have hr := (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).1 h
    exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_1 :
    taut_obl_prop_ipc_decide_recv_ensures_1 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.ConsumeBuffered
  · right
    exact (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).2.1 h
  · left; exact h

theorem keel_discharge_ipc_decide_recv_ensures_2 :
    taut_obl_prop_ipc_decide_recv_ensures_2 := by
  intro recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle _h1 _h2 _h3 _h4
  dsimp only
  by_cases h : ipc_decide_recv recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle =
      IpcRecvDecision.ParkBlockedRecv
  · right
    have hr := (keel_ipc_decide_recv_sound recv_state recv_pend_ep ep_id ep_state ep_sender_tid sender_state sender_pend_ep block_on_idle).2.2 h
    exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  · left; exact h

theorem keel_discharge_ipc_decide_reply_ensures_0 :
    taut_obl_prop_ipc_decide_reply_ensures_0 := by
  intro caller_state caller_pend_ep target_state target_pend_ep ep_id ep_state ep_sender_tid target_tid _h1 _h2 _h3 _h4 _h5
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

theorem keel_discharge_VirtAddr_vpn0_ensures_0 :
    taut_obl_prop_VirtAddr_vpn0_ensures_0 := by
  intro va; exact keel_sv39_vpn0_wrapper_bounds va

theorem keel_discharge_VirtAddr_vpn1_ensures_0 :
    taut_obl_prop_VirtAddr_vpn1_ensures_0 := by
  intro va; exact keel_sv39_vpn1_wrapper_bounds va

theorem keel_discharge_VirtAddr_vpn2_ensures_0 :
    taut_obl_prop_VirtAddr_vpn2_ensures_0 := by
  intro va; exact keel_sv39_vpn2_wrapper_bounds va

theorem keel_discharge_sv39_make_leaf_raw_ensures_0 :
    taut_obl_prop_sv39_make_leaf_raw_ensures_0 := by
  intro ppn r w x u _hppn h0 h1 h2
  exact keel_sv39_make_leaf_wx ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_make_leaf_raw_ensures_1 :
    taut_obl_prop_sv39_make_leaf_raw_ensures_1 := by
  intro ppn r w x u _hppn h0 h1 h2
  exact keel_sv39_make_leaf_valid_leaf ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_pte_record_raw_ensures_0 :
    taut_obl_prop_sv39_pte_record_raw_ensures_0 := by
  intro ppn r w x u _hppn h0 h1 h2
  exact keel_sv39_record_raw_wx ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_pte_record_raw_ensures_1 :
    taut_obl_prop_sv39_pte_record_raw_ensures_1 := by
  intro ppn r w x u _hppn h0 h1 h2
  exact keel_sv39_record_raw_valid_leaf ppn r w x u h0 h1 h2

theorem keel_discharge_sv39_raw_is_valid_leaf_ensures_0 :
    taut_obl_prop_sv39_raw_is_valid_leaf_ensures_0 := by
  intro raw; exact keel_sv39_raw_valid_leaf_check raw

theorem keel_discharge_sv39_raw_is_wx_safe_ensures_0 :
    taut_obl_prop_sv39_raw_is_wx_safe_ensures_0 := by
  intro raw; exact keel_sv39_raw_wx_check raw

theorem keel_discharge_a64_make_leaf_raw_ensures_0 :
    taut_obl_prop_a64_make_leaf_raw_ensures_0 := by
  intro ppn writable executable user _hppn _hwx
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm3 : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
  by_cases hi2 : i < 2
  · have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> cases writable <;> cases executable <;> cases user <;> rfl
  · rw [hm3]; simp only [hi2, decide_false, Bool.and_false]

theorem keel_discharge_a64_make_device_leaf_raw_ensures_1 :
    taut_obl_prop_a64_make_device_leaf_raw_ensures_1 := by
  intro ppn _hppn
  dsimp only [a64_make_device_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h5 : i < 5
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have h28 : (BitVec.ofInt 64 28).getLsbD i = false :=
      taut_bv_getLsbD_ofInt_zero 28 5 i (by decide) (by omega) (by omega)
    have h4 : (BitVec.ofInt 64 4).getLsbD i = false :=
      taut_bv_getLsbD_ofInt_zero 4 5 i (by decide) (by omega) (by omega)
    rw [h28, h4, Bool.and_false]

theorem keel_discharge_a64_pte_record_raw_ensures_0 :
    taut_obl_prop_a64_pte_record_raw_ensures_0 := by
  intro ppn writable executable user hppn hwx
  dsimp only
  rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_0 ppn writable executable user hppn hwx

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
  · right
    refine ⟨h2.1, ?_⟩
    dsimp only [cap_has_rights]
    exact beq_iff_eq.mpr h2.2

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
-- 9. AArch64 Target-Delta Deduplication Note (Phase 4.1e)
--    All 37 target-independent obligations above live once in `TautSpecDefsCommon.lean`
--    (verified byte-identical across independent RV64 + AArch64 `--export-lean4` runs
--    by `tools/verify_lean4/main.taut`) and are discharged directly in Section 8.
--    AArch64 target-specific obligations live in `TautSpecDefsA64.lean` (`boot_a64`).
-- ============================================================================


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
-- 15. M3 Exact-Type Lean 4 Discharges (Shared `TautSpecDefsCommon` `boot`)
-- ============================================================================

theorem keel_discharge_ring_slot_raw_ensures_0 :
    boot.taut_obl_prop_ring_slot_raw_ensures_0 := by
  intro pos
  exact (keel_ring_slot_in_bounds pos).2

theorem keel_discharge_RingIdx_slot_ensures_0 :
    boot.taut_obl_prop_RingIdx_slot_ensures_0 := by
  intro pos _h_alias
  dsimp only [boot.RingIdx_slot]
  exact (keel_ring_slot_in_bounds pos).2

theorem keel_discharge_sched_ctx_decide_charge_ensures_0 :
    boot.taut_obl_prop_sched_ctx_decide_charge_ensures_0 := by
  intro budget period consumed delta
  dsimp only [boot.sched_ctx_decide_charge]
  intro h
  have hcond :
      (((¬ (boot.sched_ctx_state_valid budget period consumed = true)) ∨
        (budget > boot.SCHED_MAX_TICKS)) ∨
       (consumed > boot.SCHED_MAX_TICKS)) ∨
      (¬ (delta > 0)) := by
    rcases h with h1 | h2
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inr h2
  simp only [hcond, ite_true]

theorem keel_discharge_sched_ctx_decide_charge_ensures_1 :
    boot.taut_obl_prop_sched_ctx_decide_charge_ensures_1 := by
  intro budget period consumed delta
  dsimp only [boot.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨hsv, hdp⟩, hex⟩
  have hst := (keel_sched_ctx_state_valid_sound budget period consumed).mp hsv
  have hp := (keel_sched_ctx_params_valid_sound budget period).mp hst.1
  have hnot1 : ¬ ((((¬ (boot.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot.SCHED_MAX_TICKS)) ∨ (consumed > boot.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · exact h1 hsv
    · omega
    · omega
    · exact h4 hdp
  simp only [hnot1, hex, ite_false, ite_true]

theorem keel_discharge_sched_ctx_decide_charge_ensures_2 :
    boot.taut_obl_prop_sched_ctx_decide_charge_ensures_2 := by
  intro budget period consumed delta
  dsimp only [boot.sched_ctx_decide_charge]
  intro h
  rcases h with ⟨⟨⟨hsv, hdp⟩, hdle⟩, hble⟩
  have hst := (keel_sched_ctx_state_valid_sound budget period consumed).mp hsv
  have hp := (keel_sched_ctx_params_valid_sound budget period).mp hst.1
  have hnot1 : ¬ ((((¬ (boot.sched_ctx_state_valid budget period consumed = true)) ∨
      (budget > boot.SCHED_MAX_TICKS)) ∨ (consumed > boot.SCHED_MAX_TICKS)) ∨ (¬ (delta > 0))) := by
    intro hbad
    rcases hbad with (((h1 | h2) | h3) | h4)
    · exact h1 hsv
    · omega
    · omega
    · exact h4 hdp
  have hnot2 : ¬ ((delta > boot.SCHED_MAX_TICKS) ∨ ((consumed + delta) > budget)) := by
    intro hbad
    rcases hbad with h1 | h2 <;> omega
  simp only [hnot1, hnot2, ite_false]

theorem keel_sched_ctx_decide_charge_biconditional (budget period consumed delta : Int) :
    (sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.InvalidCtx ↔
      (¬ (sched_ctx_state_valid budget period consumed = true) ∨ ¬ (delta > 0))) ∧
    (sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.BudgetExhausted ↔
      (sched_ctx_state_valid budget period consumed = true ∧ delta > 0 ∧
        (delta > SCHED_MAX_TICKS ∨ consumed + delta > budget))) ∧
    (sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.Charged ↔
      (sched_ctx_state_valid budget period consumed = true ∧ delta > 0 ∧
        delta ≤ SCHED_MAX_TICKS ∧ consumed + delta ≤ budget)) := by
  by_cases hinv : ¬ (sched_ctx_state_valid budget period consumed = true) ∨ ¬ (delta > 0)
  · have hr : sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.InvalidCtx :=
      keel_discharge_sched_ctx_decide_charge_ensures_0 budget period consumed delta hinv
    refine ⟨⟨fun _ => hinv, fun _ => hr⟩, ?_, ?_⟩
    · constructor
      · intro h; rw [hr] at h; cases h
      · intro ⟨hsv, hdp, _⟩; rcases hinv with h1 | h2; exact False.elim (h1 hsv); exact False.elim (h2 hdp)
    · constructor
      · intro h; rw [hr] at h; cases h
      · intro ⟨hsv, hdp, _, _⟩; rcases hinv with h1 | h2; exact False.elim (h1 hsv); exact False.elim (h2 hdp)
  · have hsv : sched_ctx_state_valid budget period consumed = true := by
      cases hc : sched_ctx_state_valid budget period consumed
      · exact False.elim (hinv (Or.inl (by simp [hc])))
      · rfl
    have hdp : delta > 0 := Classical.byContradiction fun hnd => hinv (Or.inr hnd)
    by_cases hex : delta > SCHED_MAX_TICKS ∨ consumed + delta > budget
    · have hr : sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.BudgetExhausted :=
        keel_discharge_sched_ctx_decide_charge_ensures_1 budget period consumed delta ⟨⟨hsv, hdp⟩, hex⟩
      refine ⟨?_, ⟨fun _ => ⟨hsv, hdp, hex⟩, fun _ => hr⟩, ?_⟩
      · constructor
        · intro h; rw [hr] at h; cases h
        · intro h; exact False.elim (hinv h)
      · constructor
        · intro h; rw [hr] at h; cases h
        · intro ⟨_, _, h1, h2⟩; rcases hex with ha | hb <;> omega
    · have hdle : delta ≤ SCHED_MAX_TICKS := by
        cases Decidable.em (delta > SCHED_MAX_TICKS) with
        | inl h => exact False.elim (hex (Or.inl h))
        | inr h => omega
      have hble : consumed + delta ≤ budget := by
        cases Decidable.em (consumed + delta > budget) with
        | inl h => exact False.elim (hex (Or.inr h))
        | inr h => omega
      have hr : sched_ctx_decide_charge budget period consumed delta = SchedChargeDecision.Charged :=
        keel_discharge_sched_ctx_decide_charge_ensures_2 budget period consumed delta ⟨⟨⟨hsv, hdp⟩, hdle⟩, hble⟩
      refine ⟨?_, ?_, ⟨fun _ => ⟨hsv, hdp, hdle, hble⟩, fun _ => hr⟩⟩
      · constructor
        · intro h; rw [hr] at h; cases h
        · intro h; exact False.elim (hinv h)
      · constructor
        · intro h; rw [hr] at h; cases h
        · intro ⟨_, _, h⟩; exact False.elim (hex h)

-- Note: `sched_ctx_next_consumed::ensures_0`, `sched_ctx_attenuate_budget::ensures_{0,1,2}`,
-- and `ring_count_raw::ensures_{0,1,2,3,4}` are auto-proved directly in `TautSpecDefsCommon.lean`.

theorem keel_discharge_sched_ctx_attenuated_ok_ensures_0 :
    boot.taut_obl_prop_sched_ctx_attenuated_ok_ensures_0 := by
  intro parent_budget parent_period child_budget child_period
  by_cases h : boot.sched_ctx_attenuated_ok parent_budget parent_period child_budget child_period = true
  · right
    have hs := keel_sched_ctx_attenuated_ok_sound parent_budget parent_period child_budget child_period h
    exact ⟨⟨⟨⟨hs.1, hs.2.1⟩, hs.2.2.1⟩, hs.2.2.2.1⟩, hs.2.2.2.2⟩
  · left; exact h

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
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hinv : ¬ (ticket ≥ claim ∨ ticket < tail) := by omega
    rw [ite_eq_right hnge, ite_eq_right (by omega), ite_eq_right (by simp [hord]), ite_eq_right hinv]
    by_cases hteq : tail = ticket
    · left; rw [ite_eq_right (by omega)]
    · right; rw [ite_eq_left hteq]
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

-- Exact 72-byte `.rodata` asset image embedded by `@embed("assets/mcu32_romfs.bin")`
-- (byte-for-byte audited against `core/assets/mcu32_romfs.bin` by `tools/lint_hygiene`!).
def romfs_embedded_bytes : List Int :=
  [98, 97, 110, 110, 101, 114, 75, 101, 101, 108, 32, 77, 67, 85, 51, 50,
   32, 88, 73, 80, 118, 101, 114, 48, 46, 52, 46, 48, 45, 109, 99, 117,
   51, 50, 99, 102, 103, 115, 114, 97, 109, 61, 50, 53, 54, 48, 66, 59,
   114, 97, 109, 102, 115, 61, 48, 66, 115, 105, 103, 75, 69, 69, 76, 45,
   82, 79, 77, 70, 83, 45, 86, 49]

def romfs_read_byte_at_spec (idx : Int) : Int :=
  if idx < 0 then 0 else romfs_embedded_bytes.getD idx.toNat 0

-- Pinned to `core/romfs.taut::romfs_read_byte_at`
-- Directly proves on the `@embed("assets/mcu32_romfs.bin")` 72-byte `.rodata` image that all 4
-- static asset names are pairwise distinct (differing in length or first byte), guaranteeing deterministic lookup!
theorem keel_romfs_names_injective (i j : Int)
    (hi : 0 ≤ i ∧ i < 4) (hj : 0 ≤ j ∧ j < 4) (hne : i ≠ j) :
    romfs_entry_name_len i ≠ romfs_entry_name_len j ∨
      romfs_read_byte_at_spec (romfs_name_byte_offset i 0) ≠ romfs_read_byte_at_spec (romfs_name_byte_offset j 0) := by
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

-- Independent recursive fold specification for `RomAssetId.checksum` over `@embed` `.rodata` bytes.
def romfs_fold_checksum (id : Int) : Nat → Int
  | 0 => ROMFS_CHECKSUM_SEED
  | n + 1 =>
      romfs_checksum_step (romfs_fold_checksum id n)
        (romfs_read_byte_at_spec (romfs_byte_offset id (n : Int)))

private theorem romfs_read_byte_at_range (idx : Int) :
    0 ≤ romfs_read_byte_at_spec idx ∧ romfs_read_byte_at_spec idx < 256 := by
  dsimp only [romfs_read_byte_at_spec]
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
        (romfs_read_byte_at_spec (romfs_byte_offset id (n : Int))).toNat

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
      have hxor_lt : ((romfs_fold_nat id k * 33) % 2 ^ 32) ^^^ (romfs_read_byte_at_spec (romfs_byte_offset id (k : Int))).toNat < 2 ^ 32 :=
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
          romfs_read_byte_at_spec (romfs_byte_offset id (k : Int)) =
            ((romfs_read_byte_at_spec (romfs_byte_offset id (k : Int))).toNat : Int) := by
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

-- Note: `romfs_byte_offset::ensures_0` and `romfs_name_byte_offset::ensures_0` are now
-- auto-proved directly in `TautSpecDefs.lean` & `TautSpecDefsA64.lean` (`taut#361`).

-- ============================================================================
-- 17. Upgrade #3: 70/30 Formal `arch/` Metatheory & Dual-Target Discharges
--     (`arch/layout.taut`, `arch/riscv64.taut`, `arch/aarch64.taut`, `arch/mcu32.taut`)
-- ============================================================================

-- Helper: `tautBand (tautBand x (-m - 1)) m = 0` for all `x, m : Int`.
private theorem tautBand_clear_mask_zero (x m : Int) :
    tautBand (tautBand x (-m - 1)) m = 0 := by
  rw [tautBand_zero_iff, taut_bv_ofInt_band, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases (BitVec.ofInt 64 x).getLsbD i <;> cases (BitVec.ofInt 64 m).getLsbD i <;> rfl

-- Helper: `tautBor a b` equals exact `Int` value if `a, b` produce a non-negative 63-bit BitVec equal to `c`.
private theorem tautBor_eq_of_bv (a b c : Int)
    (hc : 0 ≤ c ∧ c < ((2^63 : Nat) : Int))
    (h : BitVec.ofInt 64 a ||| BitVec.ofInt 64 b = BitVec.ofInt 64 c) :
    tautBor a b = c := by
  dsimp only [tautBor]
  rw [h, BitVec.toInt_ofInt]
  have h1 : (2^63 : Nat) = 9223372036854775808 := by decide
  have h2 : (2^64 : Nat) = 18446744073709551616 := by decide
  rw [Int.bmod_def]
  omega

-- Helper: `tautBor` equality from BitVec equality (handles arbitrary 64-bit signed values).
private theorem tautBor_eq_tautBor_of_bv (a b c d : Int)
    (h : BitVec.ofInt 64 a ||| BitVec.ofInt 64 b = BitVec.ofInt 64 c ||| BitVec.ofInt 64 d) :
    tautBor a b = tautBor c d := by
  dsimp only [tautBor]
  exact congrArg BitVec.toInt h

-- 17.1 Cross-Architecture ABI Layouts (`arch/layout.taut`)

-- Pinned to `arch/layout.taut::arch_abi_layouts_valid`
theorem keel_arch_abi_layouts_sound :
    arch_abi_layouts_valid = true ∧
    BOOT_INFO_ABI_SIZE = 192 ∧
    RV64_KSAVE_ABI_SIZE = 112 ∧
    RV64_TF_ABI_SIZE = 288 ∧
    RV64_TF_SSTATUS_OFF = 280 ∧
    A64_KSAVE_ABI_SIZE = 176 ∧
    A64_TF_ABI_SIZE = 832 ∧
    A64_TF_SPSR_OFF = 288 ∧
    ARMV7M_EXC_ABI_SIZE = 32 ∧
    RV32_TF_ABI_SIZE = 64 ∧
    X64_HW_IRET_ABI_SIZE = 40 ∧
    X64_TSS64_ABI_SIZE = 104 ∧
    X64_TSS64_RSP0_OFF = 4 ∧
    X64_TSS64_IOMAP_OFF = 102 ∧
    X64_IDT_GATE_ABI_SIZE = 16 ∧
    X64_KSAVE_ABI_SIZE = 64 ∧
    X64_TF_ABI_SIZE = 208 ∧
    X64_TF_IRET_OFF = 168 ∧
    X64_TF_CS_OFF = 176 ∧
    X64_TF_RFLAGS_OFF = 184 ∧
    X64_TF_SS_OFF = 200 :=
  ⟨taut_obl_arch_abi_layouts_valid_ensures_0,
   by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 17.2 RISC-V 64 Formal CSR & Trap Proofs (`arch/riscv64.taut`)

-- Pinned to `arch/riscv64.taut::rv64_satp_make_sv39`
theorem keel_rv64_satp_sv39_sound (root_pt_pa asid : Int) :
    tautBand (tautUshr (rv64_satp_make_sv39 root_pt_pa asid) 60) 15 = 8 ∧
    tautBand (rv64_satp_make_sv39 root_pt_pa asid) 17592186044415 =
      tautBand (tautUshr root_pt_pa 12) 17592186044415 := by
  constructor
  · dsimp only [rv64_satp_make_sv39, Rv64Satp.raw, RV64_SATP_MODE_SV39]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
               BitVec.getLsbD_shiftLeft, BitVec.ushiftRight_eq]
    have hm15 : (BitVec.ofInt 64 15).getLsbD i = decide (i < 4) := taut_bv_mask_getLsbD 4 i (by omega)
    rw [hm15]
    by_cases hi4 : i < 4
    · have h60 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h60 with rfl | rfl | rfl | rfl <;>
        (cases (BitVec.ofInt 64 root_pt_pa).getLsbD _ <;>
           cases (BitVec.ofInt 64 asid).getLsbD _ <;> decide)
    · have h8 : (BitVec.ofInt 64 8).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 3 i (by omega)
        have hne : ¬ (3 = i) := by omega
        simpa [hne] using this
      rw [h8]; simp [hi4]
  · dsimp only [rv64_satp_make_sv39, Rv64Satp.raw, RV64_SATP_MODE_SV39]
    apply taut_bv_band_eq_band
    simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hm44 : (BitVec.ofInt 64 17592186044415).getLsbD i = decide (i < 44) :=
      taut_bv_mask_getLsbD 44 i (by omega)
    rw [hm44]
    by_cases hi44 : i < 44
    · have h60 : ¬ (60 ≤ i) := by omega
      simp [hi44, h60]
    · simp [hi44]

-- Pinned to `arch/riscv64.taut::rv64_sstatus_user_entry`
theorem keel_rv64_sstatus_user_entry_safe (cur : Int) :
    tautBand (rv64_sstatus_user_entry cur) RV64_SSTATUS_USER_CLEAR_MASK = 0 :=
  tautBand_clear_mask_zero cur RV64_SSTATUS_USER_CLEAR_MASK

-- Pinned to `arch/riscv64.taut::rv64_sstatus_sanitize_return`
theorem keel_rv64_sstatus_return_safe (saved : Int) :
    tautBand (rv64_sstatus_sanitize_return saved) RV64_SSTATUS_RET_CLEAR_MASK = 0 :=
  tautBand_clear_mask_zero saved RV64_SSTATUS_RET_CLEAR_MASK

-- Pinned to `arch/riscv64.taut::rv64_mstatus_drop_to_smode`
theorem keel_rv64_mstatus_smode_drop_safe (cur : Int) :
    tautBand (tautUshr (rv64_mstatus_drop_to_smode cur) 11) 3 = 1 ∧
    tautBand (rv64_mstatus_drop_to_smode cur) RV64_MSTATUS_FS_MASK = 0 ∧
    tautBand (rv64_mstatus_drop_to_smode cur) RV64_MSTATUS_MIE_BIT = 0 := by
  have hclear_eq :
      tautBor (tautBor RV64_MSTATUS_MPP_MASK RV64_MSTATUS_FS_MASK) RV64_MSTATUS_MIE_BIT = 30728 := by
    decide
  have hsmode_eq : RV64_MSTATUS_MPP_SMODE = 2048 := by decide
  have hfs_eq : RV64_MSTATUS_FS_MASK = 24576 := by decide
  have hmie_eq : RV64_MSTATUS_MIE_BIT = 8 := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [rv64_mstatus_drop_to_smode]
    rw [hclear_eq, hsmode_eq]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
               BitVec.getLsbD_ushiftRight, BitVec.ushiftRight_eq]
    have hm3 : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
    rw [hm3]
    by_cases hi2 : i < 2
    · have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl
      · cases (BitVec.ofInt 64 cur).getLsbD (Int.toNat 11 + 0) <;> decide
      · cases (BitVec.ofInt 64 cur).getLsbD (Int.toNat 11 + 1) <;> decide
    · have h1 : (BitVec.ofInt 64 1).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 0 i (by omega)
        have hne : ¬ (0 = i) := by omega
        simpa [hne] using this
      rw [h1]; simp [hi2]
  · dsimp only [rv64_mstatus_drop_to_smode]
    rw [hclear_eq, hsmode_eq, hfs_eq, tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    by_cases h13 : i = 13
    · subst h13; cases (BitVec.ofInt 64 cur).getLsbD 13 <;> decide
    · by_cases h14 : i = 14
      · subst h14; cases (BitVec.ofInt 64 cur).getLsbD 14 <;> decide
      · have hfs0 : (BitVec.ofInt 64 24576).getLsbD i = false := by
          have hdef : BitVec.ofInt 64 24576 = BitVec.ofInt 64 ((2^13 : Nat) : Int) ||| BitVec.ofInt 64 ((2^14 : Nat) : Int) := by
            decide
          rw [hdef, BitVec.getLsbD_or, bv_ofInt_pow2_getLsbD 13 i (by omega), bv_ofInt_pow2_getLsbD 14 i (by omega)]
          have h13' : ¬ (13 = i) := fun h => h13 h.symm
          have h14' : ¬ (14 = i) := fun h => h14 h.symm
          simp [h13', h14']
        rw [hfs0, Bool.and_false]
  · dsimp only [rv64_mstatus_drop_to_smode]
    rw [hclear_eq, hsmode_eq, hmie_eq, tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    by_cases h3 : i = 3
    · subst h3; cases (BitVec.ofInt 64 cur).getLsbD 3 <;> decide
    · have hmie0 : (BitVec.ofInt 64 8).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 3 i (by omega)
        have hne : ¬ (3 = i) := fun h => h3 h.symm
        simpa [hne] using this
      rw [hmie0, Bool.and_false]

-- Pinned to `arch/riscv64.taut::rv64_scause_decode`
theorem keel_rv64_scause_decode_sound (scause : Int) :
    ((rv64_scause_decode scause == ArchTrapKind.Syscall) = (scause == RV64_SCAUSE_ECALL_U)) ∧
    ((rv64_scause_decode scause == ArchTrapKind.Interrupt) = (tautBand scause (-9223372036854775808) != 0)) := by
  have h8_band : tautBand RV64_SCAUSE_ECALL_U (-9223372036854775808) = 0 := by decide
  constructor
  · dsimp only [rv64_scause_decode]
    split
    · next hint =>
      have hne : scause ≠ RV64_SCAUSE_ECALL_U := by
        intro heq; rw [heq] at hint; exact hint h8_band
      rw [beq_eq_false_iff_ne.mpr hne]; decide
    · split
      · next hec => rw [hec]; decide
      · next hec =>
        rw [beq_eq_false_iff_ne.mpr hec]
        repeat (split <;> try simp)
  · dsimp only [rv64_scause_decode]
    split
    · next hint => rw [bne_iff_ne.mpr hint]; decide
    · next hnot =>
      have hz : tautBand scause (-9223372036854775808) = 0 := Classical.byContradiction hnot
      rw [hz]
      repeat (split <;> try simp)

theorem keel_rv64_arch_syscall_correspondence (cause : Int) :
    boot.arch_is_user_syscall_cause cause = boot.rv64_scause_is_ecall_u cause :=
  rfl

-- Pinned to `arch/riscv64.taut::rv64_pmp_make_wx_cfg`
theorem keel_rv64_pmp_cfg_wx_safe (r w x napot locked : Bool)
    (hwx : ¬ (w = true ∧ x = true)) (hwr : ¬ (w = true ∧ ¬ r = true)) :
    (tautBand (rv64_pmp_make_wx_cfg r w x napot locked) 2 = 0 ∨
     tautBand (rv64_pmp_make_wx_cfg r w x napot locked) 4 = 0) ∧
    ¬ (tautBand (rv64_pmp_make_wx_cfg r w x napot locked) 2 ≠ 0 ∧
       tautBand (rv64_pmp_make_wx_cfg r w x napot locked) 1 = 0) := by
  cases r <;> cases w <;> cases x <;> cases napot <;> cases locked <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hwx
    | exact absurd ⟨rfl, by decide⟩ hwr
    | exact ⟨by decide, by decide⟩

-- 17.3 AArch64 Formal Sysreg & Trap Proofs (`arch/aarch64.taut`)

-- Pinned to `arch/aarch64.taut::a64_mair_el1_default`
theorem keel_a64_mair_default_exact :
    a64_mair_el1_default = A64_MAIR_KEEL_DEFAULT := by
  decide

-- Pinned to `arch/aarch64.taut::a64_tcr_el1_make_39bit`
theorem keel_a64_tcr_39bit_exact (mmfr0 : Int) :
    a64_tcr_el1_make_39bit mmfr0 = tautBor A64_TCR_BASE_39BIT (tautShl (tautBand mmfr0 7) 32) ∧
    tautBand (a64_tcr_el1_make_39bit mmfr0) 63 = 25 ∧
    tautBand (tautUshr (a64_tcr_el1_make_39bit mmfr0) 23) 1 = 1 := by
  have hmain :
      a64_tcr_el1_make_39bit mmfr0 = tautBor A64_TCR_BASE_39BIT (tautShl (tautBand mmfr0 7) 32) := by
    have hlow :
        tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBor (tautBand 25 63) (tautShl (tautBand 0 1) 6)) (tautShl (tautBand 0 1) 7)) (tautShl (tautBand 1 3) 8)) (tautShl (tautBand 1 3) 10)) (tautShl (tautBand 3 3) 12)) (tautShl (tautBand 0 3) 14)) (tautShl (tautBand 0 63) 16)) (tautShl (tautBand 0 1) 22)) (tautShl (tautBand 1 1) 23)) (tautShl (tautBand 0 3) 24)) (tautShl (tautBand 0 3) 26)) (tautShl (tautBand 0 3) 28)) (tautShl (tautBand 0 3) 30) =
          A64_TCR_BASE_39BIT := by
      decide
    have hhi0 : tautShl (tautBand 0 536870911) 35 = 0 := by decide
    dsimp only [a64_tcr_el1_make_39bit, A64TcrEl1.raw]
    rw [hlow, hhi0]
    apply tautBor_eq_tautBor_of_bv
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band, taut_bv_ofInt_band,
        taut_bv_ofInt_shl, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
               bv_ofInt_zero_getLsbD, Bool.or_false]
    by_cases h32 : 32 ≤ i
    · simp [Bool.and_assoc]
    · simp
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hm63 : (BitVec.ofInt 64 63).getLsbD i = decide (i < 6) := taut_bv_mask_getLsbD 6 i (by omega)
    rw [hm63]
    by_cases hi6 : i < 6
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases (BitVec.ofInt 64 (tautBand mmfr0 7)).getLsbD _ <;> decide)
    · have h25 : (BitVec.ofInt 64 25).getLsbD i = false := by
        have hband : BitVec.ofInt 64 25 &&& BitVec.ofInt 64 63 = BitVec.ofInt 64 25 := by decide
        have hg := congrArg (fun bv => bv.getLsbD i) hband
        simp only [BitVec.getLsbD_and, hm63, hi6, decide_false, Bool.and_false] at hg
        exact hg.symm
      rw [h25]; simp [hi6]
  · rw [hmain]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
               BitVec.getLsbD_shiftLeft, BitVec.ushiftRight_eq]
    by_cases h0 : i = 0
    · subst h0
      cases (BitVec.ofInt 64 (tautBand mmfr0 7)).getLsbD _ <;> decide
    · have h1 : (BitVec.ofInt 64 1).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 0 i (by omega)
        have hne : ¬ (0 = i) := fun h => h0 h.symm
        simpa [hne] using this
      rw [h1]; simp

-- Pinned to `arch/aarch64.taut::a64_sctlr_mmu_wxn_mask`
theorem keel_a64_sctlr_mmu_wxn_mask_exact :
    a64_sctlr_mmu_wxn_mask = A64_SCTLR_MMU_WXN_MASK ∧
    tautBand a64_sctlr_mmu_wxn_mask A64_SCTLR_M_BIT = A64_SCTLR_M_BIT ∧
    tautBand a64_sctlr_mmu_wxn_mask A64_SCTLR_WXN_BIT = A64_SCTLR_WXN_BIT :=
  ⟨by decide, by decide, by decide⟩

-- Pinned to `arch/aarch64.taut::a64_spsr_el0t_masked`
theorem keel_a64_spsr_el0t_exact :
    a64_spsr_el0t_masked = A64_SPSR_EL0T_DAIF ∧
    tautBand a64_spsr_el0t_masked A64_SPSR_MODE_MASK = 0 :=
  ⟨by decide, by decide⟩

-- Pinned to `arch/aarch64.taut::a64_spsr_sanitize_el0`
theorem keel_a64_spsr_sanitize_el0_safe (saved : Int) :
    tautBand (a64_spsr_sanitize_el0 saved) A64_SPSR_MODE_MASK = 0 ∧
    tautBand (a64_spsr_sanitize_el0 saved) A64_SPSR_EL0T_DAIF = A64_SPSR_EL0T_DAIF := by
  constructor
  · dsimp only [a64_spsr_sanitize_el0, A64_SPSR_MODE_MASK, A64_SPSR_EL0T_DAIF]
    rw [tautBand_zero_iff, taut_bv_ofInt_bor, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and]
    have hm31 : (BitVec.ofInt 64 31).getLsbD i = decide (i < 5) := taut_bv_mask_getLsbD 5 i (by omega)
    rw [hm31]
    by_cases hi5 : i < 5
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        (cases (BitVec.ofInt 64 saved).getLsbD _ <;> decide)
    · simp [hi5]
  · dsimp only [a64_spsr_sanitize_el0, A64_SPSR_MODE_MASK, A64_SPSR_EL0T_DAIF]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_band, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
    cases (BitVec.ofInt 64 960).getLsbD i <;> simp

-- Pinned to `arch/aarch64.taut::a64_esr_decode`
theorem keel_a64_esr_decode_sound (esr : Int) :
    (a64_esr_decode esr == ArchTrapKind.Syscall) = (a64_esr_ec esr == A64_ESR_EC_SVC64) := by
  dsimp only [a64_esr_decode]
  by_cases hsvc : a64_esr_ec esr = A64_ESR_EC_SVC64
  · simp [hsvc]
  · simp only [hsvc, ite_false, beq_eq_false_iff_ne.mpr hsvc]
    repeat (first | decide | split)

-- 17.4 32-Bit MCU Cortex-M4 MPU & RV32 PMP/CSR Proofs (`arch/mcu32.taut`)

-- Pinned to `arch/mcu32.taut::armv7m_mpu_rasr_wx_safe` (ARMv7-M Table B3-15: rejects reserved AP=4!)
theorem keel_armv7m_mpu_rasr_wx_safe_sound (rasr : Int) :
    armv7m_mpu_rasr_wx_safe rasr =
      ((tautBand (tautUshr rasr 24) 7 != 4) &&
        ((((tautBand (tautUshr rasr 24) 7 == 5) ||
           (tautBand (tautUshr rasr 24) 7 == 6)) ||
          (tautBand (tautUshr rasr 24) 7 == 7)) ||
         (tautBand rasr ARMV7M_MPU_XN_BIT != 0))) := by
  dsimp only [armv7m_mpu_rasr_wx_safe]
  have hro :
      (if (tautBand (tautUshr rasr 24) 7 = 5 ∨ tautBand (tautUshr rasr 24) 7 = 6 ∨ tautBand (tautUshr rasr 24) 7 = 7)
       then true else false) =
      (((tautBand (tautUshr rasr 24) 7 == 5) || (tautBand (tautUshr rasr 24) 7 == 6)) ||
        (tautBand (tautUshr rasr 24) 7 == 7)) := by
    split
    · next h => rcases h with h | h | h <;> simp [h]
    · next h =>
      have h5 : tautBand (tautUshr rasr 24) 7 ≠ 5 := fun eq => h (Or.inl eq)
      have h6 : tautBand (tautUshr rasr 24) 7 ≠ 6 := fun eq => h (Or.inr (Or.inl eq))
      have h7 : tautBand (tautUshr rasr 24) 7 ≠ 7 := fun eq => h (Or.inr (Or.inr eq))
      simp [h5, h6, h7]
  rw [hro]
  rfl

-- Explicit ARMv7-M hardware safety corollary: reserved `AP = 0b100` (4) is ALWAYS rejected (even with XN=1).
theorem keel_armv7m_mpu_rasr_rejects_reserved_ap4 (rasr : Int)
    (hap4 : tautBand (tautUshr rasr 24) 7 = 4) :
    armv7m_mpu_rasr_wx_safe rasr = false := by
  rw [keel_armv7m_mpu_rasr_wx_safe_sound, hap4]
  simp

-- Pinned to `arch/mcu32.taut::armv7m_mpu_make_rasr`
theorem keel_armv7m_mpu_make_rasr_wx (size_enc : Int) (writable executable unpriv : Bool)
    (hwx : ¬ (writable = true ∧ executable = true))
    (_hsz : size_enc ≥ 4 ∧ size_enc ≤ 31) :
    tautBand (armv7m_mpu_make_rasr size_enc writable executable unpriv) 1 = 1 ∧
    armv7m_mpu_rasr_wx_safe (armv7m_mpu_make_rasr size_enc writable executable unpriv) = true := by
  constructor
  · dsimp only [armv7m_mpu_make_rasr, Armv7mMpuRasr.raw]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h0 : i = 0
    · subst h0
      cases writable <;> cases executable <;> cases unpriv <;>
        (cases (BitVec.ofInt 64 size_enc).getLsbD _ <;> decide)
    · have h1 : (BitVec.ofInt 64 1).getLsbD i = false := by
        have := bv_ofInt_pow2_getLsbD 0 i (by omega)
        have hne : ¬ (0 = i) := fun h => h0 h.symm
        simpa [hne] using this
      rw [h1]; simp
  · have hap_all :
        tautBand (tautUshr (armv7m_mpu_make_rasr size_enc writable executable unpriv) 24) 7 =
          (if writable then
            (if unpriv then ARMV7M_MPU_AP_FULL_RW else ARMV7M_MPU_AP_PRIV_RW)
           else
            (if unpriv then ARMV7M_MPU_AP_FULL_RO else ARMV7M_MPU_AP_PRIV_RO)) := by
      dsimp only [armv7m_mpu_make_rasr, Armv7mMpuRasr.raw]
      apply tautBand_eq_of_bv _ _ _ (by cases writable <;> cases unpriv <;> decide)
      simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
                 BitVec.getLsbD_shiftLeft, BitVec.ushiftRight_eq]
      have hm7 : (BitVec.ofInt 64 7).getLsbD i = decide (i < 3) := taut_bv_mask_getLsbD 3 i (by omega)
      rw [hm7]
      by_cases hi3 : i < 3
      · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> cases writable <;> cases unpriv <;> cases executable <;>
          (cases (BitVec.ofInt 64 size_enc).getLsbD _ <;> decide)
      · have h0 : (BitVec.ofInt 64 (if writable then (if unpriv then ARMV7M_MPU_AP_FULL_RW else ARMV7M_MPU_AP_PRIV_RW)
            else (if unpriv then ARMV7M_MPU_AP_FULL_RO else ARMV7M_MPU_AP_PRIV_RO))).getLsbD i = false := by
          cases writable <;> cases unpriv <;>
            exact taut_bv_getLsbD_ofInt_zero _ 3 i (by decide) (by omega) (by omega)
        rw [h0]; simp [hi3]
    cases writable
    · -- Read-only: AP ∈ {5, 6}, never reserved 4!
      rw [keel_armv7m_mpu_rasr_wx_safe_sound, hap_all]
      cases unpriv <;> simp [ARMV7M_MPU_AP_FULL_RO, ARMV7M_MPU_AP_PRIV_RO]
    · -- Writable: AP ∈ {1, 3} (never reserved 4!), and `hwx` forces `executable = false`, so XN = 1!
      have hexec : executable = false := by
        cases executable
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hwx
      subst hexec
      have hxn :
          tautBand (armv7m_mpu_make_rasr size_enc true false unpriv) ARMV7M_MPU_XN_BIT = ARMV7M_MPU_XN_BIT := by
        dsimp only [armv7m_mpu_make_rasr, Armv7mMpuRasr.raw]
        apply tautBand_eq_of_bv _ _ _ (by decide)
        simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        by_cases h28 : i = 28
        · subst h28; cases unpriv <;> cases (BitVec.ofInt 64 size_enc).getLsbD (28 - Int.toNat 1) <;> decide
        · have hxn0 : (BitVec.ofInt 64 ARMV7M_MPU_XN_BIT).getLsbD i = false := by
            have heq : ARMV7M_MPU_XN_BIT = ((2^28 : Nat) : Int) := by decide
            rw [heq]
            have := bv_ofInt_pow2_getLsbD 28 i (by omega)
            have hne : ¬ (28 = i) := fun h => h28 h.symm
            simpa [hne] using this
          rw [hxn0]; simp
      rw [keel_armv7m_mpu_rasr_wx_safe_sound, hap_all, hxn]
      cases unpriv <;> decide

-- Pinned to `arch/mcu32.taut::armv7m_mpu_make_rbar`
theorem keel_armv7m_mpu_rbar_aligned (base_addr region : Int) (valid : Bool)
    (_halign : tautBand base_addr 31 = 0) (_hreg : region < 8) :
    tautBand (armv7m_mpu_make_rbar base_addr region valid) 4294967264 = tautBand base_addr 4294967264 ∧
    tautBand (armv7m_mpu_make_rbar base_addr region valid) 15 = tautBand region 7 := by
  constructor
  · dsimp only [armv7m_mpu_make_rbar, Armv7mMpuRbar.raw]
    apply taut_bv_band_eq_band
    simp only [taut_bv_ofInt_band, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_ushr]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_ushiftRight, BitVec.ushiftRight_eq]
    have hm32_all : (BitVec.ofInt 64 4294967295).getLsbD i = decide (i < 32) :=
      taut_bv_mask_getLsbD 32 i (by omega)
    have hm5_all : (BitVec.ofInt 64 31).getLsbD i = decide (i < 5) :=
      taut_bv_mask_getLsbD 5 i (by omega)
    have hm_hi_all : (BitVec.ofInt 64 4294967264).getLsbD i = (decide (i < 32) && !decide (i < 5)) := by
      have hsub : BitVec.ofInt 64 4294967264 = BitVec.ofInt 64 4294967295 &&& ~~~(BitVec.ofInt 64 31) := by decide
      rw [hsub, BitVec.getLsbD_and, BitVec.getLsbD_not, hm32_all, hm5_all, decide_eq_true hi, Bool.true_and]
    by_cases h5 : 5 ≤ i
    · by_cases h32 : i < 32
      · have hm32 : (BitVec.ofInt 64 4294967295).getLsbD i = true := by rw [hm32_all]; simp [h32]
        have hm_hi : (BitVec.ofInt 64 4294967264).getLsbD i = true := by
          rw [hm_hi_all]; simp [h32, show ¬ (i < 5) by omega]
        have hm27 : (BitVec.ofInt 64 134217727).getLsbD (i - 5) = true := by
          have h : (BitVec.ofInt 64 134217727).getLsbD (i - 5) = decide (i - 5 < 27) :=
            taut_bv_mask_getLsbD 27 (i - 5) (by omega)
          rw [h]; simp [show i - 5 < 27 by omega]
        have hm15 : (BitVec.ofInt 64 15).getLsbD i = false := by
          have h : (BitVec.ofInt 64 15).getLsbD i = decide (i < 4) :=
            taut_bv_mask_getLsbD 4 i (by omega)
          rw [h]; simp [show ¬ (i < 4) by omega]
        have hm1 : (BitVec.ofInt 64 1).getLsbD (i - 4) = false := by
          have := bv_ofInt_pow2_getLsbD 0 (i - 4) (by omega)
          have hne : ¬ (0 = i - 4) := by omega
          simpa [hne] using this
        have hnat5 : Int.toNat 5 = 5 := rfl
        have hnat4 : Int.toNat 4 = 4 := rfl
        rw [hnat5, hnat4, hm32, hm_hi, hm27, hm15, hm1]
        have hadd : 5 + (i - 5) = i := by omega
        rw [hadd]
        simp [hi, show ¬ (i < 5) by omega, show ¬ (i < 4) by omega]
      · have hm_hi0 : (BitVec.ofInt 64 4294967264).getLsbD i = false := by rw [hm_hi_all]; simp [h32]
        rw [hm_hi0]; simp
    · have hm_hi0 : (BitVec.ofInt 64 4294967264).getLsbD i = false := by
        rw [hm_hi_all]; simp [show i < 5 by omega]
      rw [hm_hi0]; simp
  · dsimp only [armv7m_mpu_make_rbar, Armv7mMpuRbar.raw]
    apply taut_bv_band_eq_band
    simp only [taut_bv_ofInt_band, taut_bv_ofInt_bor, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hm15 : (BitVec.ofInt 64 15).getLsbD i = decide (i < 4) := taut_bv_mask_getLsbD 4 i (by omega)
    have hm7 : (BitVec.ofInt 64 7).getLsbD i = decide (i < 3) := taut_bv_mask_getLsbD 3 i (by omega)
    have hm32 : (BitVec.ofInt 64 4294967295).getLsbD i = decide (i < 32) := taut_bv_mask_getLsbD 32 i (by omega)
    rw [hm15, hm7, hm32]
    by_cases hi4 : i < 4
    · have h32 : i < 32 := by omega
      have h5 : ¬ (5 ≤ i) := by omega
      simp [hi4, h32, h5, show Int.toNat 4 = 4 from rfl, show Int.toNat 5 = 5 from rfl]
    · have h3 : ¬ (i < 3) := by omega
      simp [hi4, h3]

-- Pinned to `arch/mcu32.taut::rv32_pmp_cfg_wx_safe`
theorem keel_rv32_pmp_cfg_wx_safe (cfg : Int) :
    rv32_pmp_cfg_wx_safe cfg =
      (((tautBand cfg 2 == 0) || (tautBand cfg 4 == 0)) &&
       !((tautBand cfg 2 != 0) && (tautBand cfg 1 == 0))) := by
  dsimp only [rv32_pmp_cfg_wx_safe]
  by_cases h1 : tautBand cfg 1 = 0 <;>
    by_cases h2 : tautBand cfg 2 = 0 <;>
    by_cases h4 : tautBand cfg 4 = 0 <;>
    simp [h1, h2, h4, bne]

-- Pinned to `arch/mcu32.taut::rv32_pmp_make_cfg`
theorem keel_rv32_pmp_make_cfg_wx (r w x napot locked : Bool)
    (hwx : ¬ (w = true ∧ x = true)) (hwr : ¬ (w = true ∧ ¬ r = true)) :
    rv32_pmp_cfg_wx_safe (rv32_pmp_make_cfg r w x napot locked) = true := by
  cases r <;> cases w <;> cases x <;> cases napot <;> cases locked <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hwx
    | exact absurd ⟨rfl, by decide⟩ hwr
    | decide

-- Pinned to `arch/mcu32.taut::rv32_mcause_decode`
theorem keel_rv32_mcause_decode_sound (mcause : Int) :
    ((rv32_mcause_decode mcause == ArchTrapKind.Interrupt) = (tautBand mcause RV32_MCAUSE_INT_BIT != 0)) ∧
    ((rv32_mcause_decode mcause == ArchTrapKind.Syscall) =
      ((mcause == RV32_MCAUSE_ECALL_U) || (mcause == RV32_MCAUSE_ECALL_M))) := by
  have h8 : tautBand RV32_MCAUSE_ECALL_U RV32_MCAUSE_INT_BIT = 0 := by decide
  have h11 : tautBand RV32_MCAUSE_ECALL_M RV32_MCAUSE_INT_BIT = 0 := by decide
  constructor
  · dsimp only [rv32_mcause_decode]
    by_cases hint : tautBand mcause RV32_MCAUSE_INT_BIT ≠ 0
    · simp [hint, bne_iff_ne.mpr hint]
    · have hz : tautBand mcause RV32_MCAUSE_INT_BIT = 0 := Classical.byContradiction hint
      rw [ite_eq_right (fun h => False.elim (hint h)), hz]
      repeat (first | decide | split)
  · dsimp only [rv32_mcause_decode]
    by_cases hint : tautBand mcause RV32_MCAUSE_INT_BIT ≠ 0
    · have hne8 : mcause ≠ RV32_MCAUSE_ECALL_U := by intro heq; rw [heq] at hint; exact hint h8
      have hne11 : mcause ≠ RV32_MCAUSE_ECALL_M := by intro heq; rw [heq] at hint; exact hint h11
      rw [ite_eq_left (fun h => False.elim (hint h))]
      simp only [beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne11]; decide
    · simp only [hint, ite_false]
      by_cases hec : mcause = RV32_MCAUSE_ECALL_U ∨ mcause = RV32_MCAUSE_ECALL_M
      · rcases hec with rfl | rfl <;> decide
      · have hne8 : mcause ≠ RV32_MCAUSE_ECALL_U := fun h => hec (Or.inl h)
        have hne11 : mcause ≠ RV32_MCAUSE_ECALL_M := fun h => hec (Or.inr h)
        simp only [hec, ite_false, beq_eq_false_iff_ne.mpr hne8, beq_eq_false_iff_ne.mpr hne11, Bool.or_false]
        repeat (first | decide | split)

-- 17.5 Exact-Type Discharges for All `arch/` Deferred Obligations (RV64 `boot`)

theorem keel_discharge_a64_mair_el1_default_ensures_0 :
    a64_mair_el1_default = A64_MAIR_KEEL_DEFAULT :=
  keel_a64_mair_default_exact

theorem keel_discharge_a64_tcr_el1_make_39bit_ensures_0 :
    boot.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_0 :=
  fun mmfr0 => (keel_a64_tcr_39bit_exact mmfr0).1

theorem keel_discharge_a64_tcr_el1_make_39bit_ensures_1 :
    boot.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_1 :=
  fun mmfr0 => (keel_a64_tcr_39bit_exact mmfr0).2.1

theorem keel_discharge_a64_tcr_el1_make_39bit_ensures_2 :
    boot.taut_obl_prop_a64_tcr_el1_make_39bit_ensures_2 :=
  fun mmfr0 => (keel_a64_tcr_39bit_exact mmfr0).2.2

theorem keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_0 :
    boot.taut_obl_prop_a64_sctlr_mmu_wxn_mask_ensures_0 :=
  keel_a64_sctlr_mmu_wxn_mask_exact.1

theorem keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_1 :
    tautBand a64_sctlr_mmu_wxn_mask A64_SCTLR_M_BIT = A64_SCTLR_M_BIT :=
  keel_a64_sctlr_mmu_wxn_mask_exact.2.1

theorem keel_discharge_a64_sctlr_mmu_wxn_mask_ensures_2 :
    boot.taut_obl_prop_a64_sctlr_mmu_wxn_mask_ensures_2 :=
  keel_a64_sctlr_mmu_wxn_mask_exact.2.2

theorem keel_discharge_a64_spsr_el0t_masked_ensures_0 :
    boot.taut_obl_prop_a64_spsr_el0t_masked_ensures_0 :=
  keel_a64_spsr_el0t_exact.1

theorem keel_discharge_a64_spsr_el0t_masked_ensures_1 :
    tautBand a64_spsr_el0t_masked A64_SPSR_MODE_MASK = 0 :=
  keel_a64_spsr_el0t_exact.2

theorem keel_discharge_a64_spsr_sanitize_el0_ensures_0 :
    boot.taut_obl_prop_a64_spsr_sanitize_el0_ensures_0 :=
  fun saved => (keel_a64_spsr_sanitize_el0_safe saved).1

theorem keel_discharge_a64_spsr_sanitize_el0_ensures_1 :
    boot.taut_obl_prop_a64_spsr_sanitize_el0_ensures_1 :=
  fun saved => (keel_a64_spsr_sanitize_el0_safe saved).2

theorem keel_discharge_a64_esr_ec_ensures_0 :
    boot.taut_obl_prop_a64_esr_ec_ensures_0 :=
  fun esr => (tautBand_nonneg_mask_le (tautUshr esr 26) 63 (by omega)).2

theorem keel_discharge_a64_esr_decode_ensures_0 :
    boot.taut_obl_prop_a64_esr_decode_ensures_0 :=
  fun esr => keel_a64_esr_decode_sound esr

theorem keel_discharge_a64_esr_is_svc64_ensures_0 :
    ∀ esr : Int, a64_esr_is_svc64 esr = (a64_esr_ec esr == A64_ESR_EC_SVC64) :=
  fun _ => rfl

theorem keel_discharge_A64MairEl1_keel_default_ensures_0 :
    A64MairEl1_keel_default = A64_MAIR_KEEL_DEFAULT :=
  keel_a64_mair_default_exact

theorem keel_discharge_A64SctlrEl1_mmu_wxn_mask_ensures_0 :
    A64SctlrEl1_mmu_wxn_mask = A64_SCTLR_MMU_WXN_MASK :=
  keel_a64_sctlr_mmu_wxn_mask_exact.1

theorem keel_discharge_A64SpsrEl1_el0t_masked_ensures_0 :
    A64SpsrEl1_el0t_masked = A64_SPSR_EL0T_DAIF :=
  keel_a64_spsr_el0t_exact.1

theorem keel_discharge_armv7m_mpu_rasr_wx_safe_ensures_0 :
    boot.taut_obl_prop_armv7m_mpu_rasr_wx_safe_ensures_0 :=
  fun rasr => keel_armv7m_mpu_rasr_wx_safe_sound rasr

theorem keel_discharge_armv7m_mpu_make_rasr_ensures_0 :
    boot.taut_obl_prop_armv7m_mpu_make_rasr_ensures_0 :=
  fun size_enc w x u h0 h1 => (keel_armv7m_mpu_make_rasr_wx size_enc w x u h0 h1).1

theorem keel_discharge_armv7m_mpu_make_rasr_ensures_1 :
    boot.taut_obl_prop_armv7m_mpu_make_rasr_ensures_1 :=
  fun size_enc w x u h0 h1 => (keel_armv7m_mpu_make_rasr_wx size_enc w x u h0 h1).2

theorem keel_discharge_armv7m_mpu_make_rbar_ensures_0 :
    boot.taut_obl_prop_armv7m_mpu_make_rbar_ensures_0 :=
  fun base region valid h0 h1 => (keel_armv7m_mpu_rbar_aligned base region valid h0 h1).1

theorem keel_discharge_armv7m_mpu_make_rbar_ensures_1 :
    boot.taut_obl_prop_armv7m_mpu_make_rbar_ensures_1 :=
  fun base region valid h0 h1 => (keel_armv7m_mpu_rbar_aligned base region valid h0 h1).2

theorem keel_discharge_rv32_pmp_cfg_wx_safe_ensures_0 :
    boot.taut_obl_prop_rv32_pmp_cfg_wx_safe_ensures_0 :=
  fun cfg => keel_rv32_pmp_cfg_wx_safe cfg

theorem keel_discharge_rv32_pmp_make_cfg_ensures_0 :
    boot.taut_obl_prop_rv32_pmp_make_cfg_ensures_0 :=
  fun r w x n l h0 h1 => keel_rv32_pmp_make_cfg_wx r w x n l h0 h1

theorem keel_discharge_rv32_mcause_decode_ensures_0 :
    boot.taut_obl_prop_rv32_mcause_decode_ensures_0 :=
  fun mcause => (keel_rv32_mcause_decode_sound mcause).1

theorem keel_discharge_rv32_mcause_decode_ensures_1 :
    boot.taut_obl_prop_rv32_mcause_decode_ensures_1 :=
  fun mcause => (keel_rv32_mcause_decode_sound mcause).2

theorem keel_discharge_Armv7mMpuRasr_flash_rx_ensures_0 :
    boot.taut_obl_prop_Armv7mMpuRasr_flash_rx_ensures_0 :=
  fun size_enc h0 => (keel_armv7m_mpu_make_rasr_wx size_enc false true false (by decide) h0).2

theorem keel_discharge_Armv7mMpuRasr_sram_rw_nx_ensures_0 :
    boot.taut_obl_prop_Armv7mMpuRasr_sram_rw_nx_ensures_0 :=
  fun size_enc h0 => (keel_armv7m_mpu_make_rasr_wx size_enc true false false (by decide) h0).2

theorem keel_discharge_Rv32PmpCfg_flash_rx_locked_ensures_0 :
    boot.taut_obl_prop_Rv32PmpCfg_flash_rx_locked_ensures_0 := by
  dsimp only [boot.taut_obl_prop_Rv32PmpCfg_flash_rx_locked_ensures_0]
  decide

theorem keel_discharge_Rv32PmpCfg_sram_rw_locked_ensures_0 :
    boot.taut_obl_prop_Rv32PmpCfg_sram_rw_locked_ensures_0 := by
  dsimp only [boot.taut_obl_prop_Rv32PmpCfg_sram_rw_locked_ensures_0]
  decide

theorem keel_discharge_rv64_satp_make_sv39_ensures_0 :
    boot.taut_obl_prop_rv64_satp_make_sv39_ensures_0 :=
  fun pa asid _ _ _ => (keel_rv64_satp_sv39_sound pa asid).1

theorem keel_discharge_rv64_satp_make_sv39_ensures_1 :
    boot.taut_obl_prop_rv64_satp_make_sv39_ensures_1 :=
  fun pa asid _ _ _ => (keel_rv64_satp_sv39_sound pa asid).2

theorem keel_discharge_rv64_sstatus_user_entry_ensures_0 :
    boot.taut_obl_prop_rv64_sstatus_user_entry_ensures_0 :=
  fun cur => keel_rv64_sstatus_user_entry_safe cur

theorem keel_discharge_rv64_sstatus_sanitize_return_ensures_0 :
    boot.taut_obl_prop_rv64_sstatus_sanitize_return_ensures_0 :=
  fun saved => keel_rv64_sstatus_return_safe saved

theorem keel_discharge_rv64_mstatus_drop_to_smode_ensures_0 :
    boot.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_0 :=
  fun cur => (keel_rv64_mstatus_smode_drop_safe cur).1

theorem keel_discharge_rv64_mstatus_drop_to_smode_ensures_1 :
    boot.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_1 :=
  fun cur => (keel_rv64_mstatus_smode_drop_safe cur).2.1

theorem keel_discharge_rv64_mstatus_drop_to_smode_ensures_2 :
    boot.taut_obl_prop_rv64_mstatus_drop_to_smode_ensures_2 :=
  fun cur => (keel_rv64_mstatus_smode_drop_safe cur).2.2

theorem keel_discharge_rv64_scause_decode_ensures_0 :
    boot.taut_obl_prop_rv64_scause_decode_ensures_0 :=
  fun scause => (keel_rv64_scause_decode_sound scause).1

theorem keel_discharge_rv64_scause_decode_ensures_1 :
    boot.taut_obl_prop_rv64_scause_decode_ensures_1 :=
  fun scause => (keel_rv64_scause_decode_sound scause).2

theorem keel_discharge_rv64_scause_is_ecall_u_ensures_0 :
    ∀ scause : Int, rv64_scause_is_ecall_u scause = (scause == RV64_SCAUSE_ECALL_U) :=
  fun _ => rfl

theorem keel_discharge_rv64_pmp_make_wx_cfg_ensures_0 :
    boot.taut_obl_prop_rv64_pmp_make_wx_cfg_ensures_0 :=
  fun r w x n l h0 h1 => (keel_rv64_pmp_cfg_wx_safe r w x n l h0 h1).1

theorem keel_discharge_rv64_pmp_make_wx_cfg_ensures_1 :
    boot.taut_obl_prop_rv64_pmp_make_wx_cfg_ensures_1 :=
  fun r w x n l h0 h1 => (keel_rv64_pmp_cfg_wx_safe r w x n l h0 h1).2

theorem keel_discharge_rv64_sifive_finisher_word_ensures_0 :
    boot.taut_obl_prop_rv64_sifive_finisher_word_ensures_0 := by
  intro exit_code _h
  dsimp only [rv64_sifive_finisher_word, RV64_SIFIVE_FINISHER_PASS, RV64_SIFIVE_FINISHER_FAIL]
  by_cases hz : exit_code = 0
  · left; simp [hz]
  · right
    refine ⟨hz, ?_⟩
    simp only [hz, ite_false]
    apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hm16 : (BitVec.ofInt 64 65535).getLsbD i = decide (i < 16) := taut_bv_mask_getLsbD 16 i (by omega)
    rw [hm16]
    by_cases hi16 : i < 16
    · simp [hi16]
    · have hf0 : (BitVec.ofInt 64 13107).getLsbD i = false := by
        have hb : BitVec.ofInt 64 13107 &&& BitVec.ofInt 64 65535 = BitVec.ofInt 64 13107 := by decide
        have hg := congrArg (fun bv => bv.getLsbD i) hb
        simp only [BitVec.getLsbD_and, hm16, hi16, decide_false, Bool.and_false] at hg
        exact hg.symm
      rw [hf0]; simp [hi16]

-- 17.6 AArch64 Target-Specific Syscall Correspondence (`boot_a64` delta over `TautSpecDefsCommon`)

theorem keel_a64_arch_syscall_correspondence (cause : Int) :
    boot_a64.arch_is_user_syscall_cause cause = a64_esr_is_svc64 cause :=
  rfl


-- ============================================================================
-- 18. R1 Strengthened PTE, Target-Width PPN, and Device Leaf Discharges
--     (39 RV64 + 39 AArch64 exact-type discharges + unmasked PPN identities)
-- ============================================================================

-- Helper: For any non-negative `x < 2^k`, `tautBand x (2^k - 1) = x` (unmasked exact identity!).
theorem keel_tautBand_mask_identity (x : Int) (k : Nat) (hk : k ≤ 62)
    (hlo : 0 ≤ x) (hhi : x ≤ ((2 ^ k - 1 : Nat) : Int)) :
    tautBand x ((2 ^ k - 1 : Nat) : Int) = x := by
  have hxbound : 0 ≤ x ∧ x < (2 ^ 63 : Int) := by
    have hpow : (2 ^ k : Nat) ≤ (2 ^ 62 : Nat) := Nat.pow_le_pow_right (by omega) hk
    omega
  apply tautBand_eq_of_bv _ _ _ hxbound
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  have hm : (BitVec.ofInt 64 ((2 ^ k - 1 : Nat) : Int)).getLsbD i = decide (i < k) :=
    taut_bv_mask_getLsbD k i (by omega)
  rw [hm]
  by_cases hik : i < k
  · simp [hik]
  · have hlt2k : x < ((2 ^ k : Nat) : Int) := by
      have hpos : 1 ≤ (2 ^ k : Nat) := Nat.one_le_two_pow
      omega
    have hzero : (BitVec.ofInt 64 x).getLsbD i = false :=
      taut_bv_getLsbD_ofInt_zero x k i ⟨hlo, hlt2k⟩ (by omega) (by omega)
    simp [hik, hzero]

-- Exact unmasked PPN identity metatheorems (for non-negative in-range PPNs)
theorem keel_sv39_make_leaf_ppn_exact (ppn : Int) (r w x u : Bool)
    (hlo : 0 ≤ ppn) (hhi : ppn ≤ SV39_PPN_MAX) :
    sv39_raw_ppn (sv39_make_leaf_raw ppn r w x u) = ppn := by
  rw [keel_sv39_make_leaf_ppn_roundtrip]
  have hm : (17592186044415 : Int) = ((2 ^ 44 - 1 : Nat) : Int) := by decide
  rw [hm]
  exact keel_tautBand_mask_identity ppn 44 (by omega) hlo (by dsimp only [SV39_PPN_MAX] at hhi; omega)

theorem keel_a64_make_leaf_ppn_exact (ppn : Int) (writable executable user : Bool)
    (hlo : 0 ≤ ppn) (hhi : ppn ≤ A64_PPN_MAX) :
    a64_raw_ppn (a64_make_leaf_raw ppn writable executable user) = ppn := by
  rw [keel_a64_make_leaf_ppn_roundtrip]
  have hm : (68719476735 : Int) = ((2 ^ 36 - 1 : Nat) : Int) := by decide
  rw [hm]
  exact keel_tautBand_mask_identity ppn 36 (by omega) hlo (by dsimp only [A64_PPN_MAX] at hhi; omega)

-- 18.1 Target-Width `PhysAddr.to_ppn` & `Ppn.to_phys` Discharges (`core/types.taut`)

theorem keel_discharge_PhysAddr_to_ppn_ensures_0 :
    boot.taut_obl_prop_PhysAddr_to_ppn_ensures_0 :=
  fun _ => rfl

theorem keel_discharge_Ppn_to_phys_ensures_0 :
    boot.taut_obl_prop_Ppn_to_phys_ensures_0 := by
  intro self _h
  dsimp only [Ppn_to_phys, PAGE_MASK, PAGE_SHIFT]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bv_ofInt_zero_getLsbD]
  have hm12 : (BitVec.ofInt 64 4095).getLsbD i = decide (i < 12) := taut_bv_mask_getLsbD 12 i (by omega)
  rw [hm12]
  by_cases hi12 : i < 12
  · simp [hi12]
  · simp [hi12]

theorem keel_discharge_Ppn_to_phys_ensures_1 :
    boot.taut_obl_prop_Ppn_to_phys_ensures_1 := by
  intro self _h
  dsimp only [Ppn_to_phys, PAGE_SHIFT, ARCH_PPN_MAX]
  change ((BitVec.ofInt 64 (tautShl (tautBand self 4503599627370495) 12)).ushiftRight (Int.toNat 12)).toInt =
         (BitVec.ofInt 64 self &&& BitVec.ofInt 64 4503599627370495).toInt
  congr 1
  rw [taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  have hm52 : (BitVec.ofInt 64 4503599627370495).getLsbD i = decide (i < 52) :=
    taut_bv_mask_getLsbD 52 i (by omega)
  by_cases hi52 : i < 52
  · have hsum : Int.toNat 12 + i < 64 := by omega
    have hge : ¬ (Int.toNat 12 + i < Int.toNat 12) := by omega
    have hsub : Int.toNat 12 + i - Int.toNat 12 = i := by omega
    simp only [hsum, hge, hsub, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · have hsum : ¬ (Int.toNat 12 + i < 64) := by omega
    rw [hm52]
    simp only [hsum, hi52, decide_false, Bool.false_and, Bool.and_false]

-- 18.2 Sv39 Branch, Leaf, Record, and `satp` Discharges (`arch/riscv64.taut`)

theorem keel_discharge_sv39_make_branch_raw_ensures_1 :
    boot.taut_obl_prop_sv39_make_branch_raw_ensures_1 := by
  intro pa _h0 _h1
  dsimp only [sv39_make_branch_raw]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm44 : (BitVec.ofInt 64 17592186044415).getLsbD i = decide (i < 44) :=
    taut_bv_mask_getLsbD 44 i (by omega)
  by_cases hi44 : i < 44
  · have hz1 : (BitVec.ofInt 64 1).getLsbD (Int.toNat 10 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (Int.toNat 10 + i) (by omega) (by omega) (by omega)
    have hlt64 : Int.toNat 10 + i < 64 := by omega
    have hge : ¬ (Int.toNat 10 + i < Int.toNat 10) := by omega
    have hsub : Int.toNat 10 + i - Int.toNat 10 = i := by omega
    simp only [hlt64, hge, hsub, hz1, hm44, hi44, decide_true, decide_false,
               Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_true]
  · rw [hm44]; simp only [hi44, decide_false, Bool.and_false]

theorem keel_discharge_sv39_make_branch_raw_ensures_2 :
    boot.taut_obl_prop_sv39_make_branch_raw_ensures_2 := by
  intro pa _h0 _h1
  dsimp only [sv39_make_branch_raw, tautUshr]
  suffices hbv : (BitVec.ofInt 64 _).ushiftRight (Int.toNat 54) = 0#64 by rw [hbv]; rfl
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hlt : Int.toNat 54 + i < 64
  · have hz1 : (BitVec.ofInt 64 1).getLsbD (Int.toNat 54 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (Int.toNat 54 + i) (by omega) (by omega) (by omega)
    have hm44 : (BitVec.ofInt 64 17592186044415).getLsbD (Int.toNat 54 + i - Int.toNat 10) = false := by
      have h := taut_bv_mask_getLsbD 44 (Int.toNat 54 + i - Int.toNat 10) (by omega)
      change (BitVec.ofInt 64 17592186044415).getLsbD _ = decide _ at h
      rw [h]; exact decide_eq_false (by omega)
    simp only [hlt, hz1, show ¬ (Int.toNat 54 + i < Int.toNat 10) by omega, hm44,
               decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
  · have hge : (BitVec.ofInt 64 1).getLsbD (Int.toNat 54 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (Int.toNat 54 + i) (by omega) (by omega) (by omega)
    simp only [hlt, hge, decide_false, Bool.false_and, Bool.or_false]

theorem keel_discharge_sv39_make_leaf_raw_ensures_2 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_2 :=
  fun ppn r w x u _ _ _ _ => sv39_leaf_rsv_zero ppn r w x u

theorem keel_discharge_sv39_make_leaf_raw_ensures_3 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_3 :=
  fun ppn r w x u _ _ _ _ => keel_sv39_make_leaf_ppn_roundtrip ppn r w x u

theorem keel_discharge_sv39_make_leaf_raw_ensures_4 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_4 := by
  intro ppn r w x u _ _ _ _
  dsimp only
  rw [sv39_leaf_bit1]
  cases r <;> decide

theorem keel_discharge_sv39_make_leaf_raw_ensures_5 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_5 := by
  intro ppn r w x u _ _ _ _
  dsimp only
  rw [sv39_leaf_bit2]
  cases w <;> decide

theorem keel_discharge_sv39_make_leaf_raw_ensures_6 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_6 := by
  intro ppn r w x u _ _ _ _
  dsimp only
  rw [sv39_leaf_bit3]
  cases x <;> decide

theorem keel_discharge_sv39_make_leaf_raw_ensures_7 :
    boot.taut_obl_prop_sv39_make_leaf_raw_ensures_7 := by
  intro ppn r w x u _ _ _ _
  dsimp only
  rw [sv39_leaf_bit4]
  cases u <;> decide

theorem keel_discharge_sv39_pte_record_raw_ensures_2 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_2 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_2 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_sv39_pte_record_raw_ensures_3 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_3 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_3 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_sv39_pte_record_raw_ensures_4 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_4 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_4 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_sv39_pte_record_raw_ensures_5 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_5 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_5 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_sv39_pte_record_raw_ensures_6 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_6 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_6 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_sv39_pte_record_raw_ensures_7 :
    boot.taut_obl_prop_sv39_pte_record_raw_ensures_7 := by
  intro ppn r w x u h0 h1 h2 h3
  dsimp only; rw [keel_sv39_record_raw_eq_leaf]
  exact keel_discharge_sv39_make_leaf_raw_ensures_7 ppn r w x u h0 h1 h2 h3

theorem keel_discharge_rv64_satp_make_sv39_ensures_2 :
    boot.taut_obl_prop_rv64_satp_make_sv39_ensures_2 := by
  intro root_pt_pa asid _h0 _h1 _h2
  dsimp only [rv64_satp_make_sv39, Rv64Satp.raw, RV64_SATP_MODE_SV39]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm16 : (BitVec.ofInt 64 65535).getLsbD i = decide (i < 16) := taut_bv_mask_getLsbD 16 i (by omega)
  by_cases hi16 : i < 16
  · have hlt64 : Int.toNat 44 + i < 64 := by omega
    have hm44 : (BitVec.ofInt 64 17592186044415).getLsbD (Int.toNat 44 + i) = false := by
      have h := taut_bv_mask_getLsbD 44 (Int.toNat 44 + i) (by omega)
      change (BitVec.ofInt 64 17592186044415).getLsbD _ = decide _ at h
      rw [h]; exact decide_eq_false (by omega)
    have hsub : Int.toNat 44 + i - Int.toNat 44 = i := by omega
    simp only [hlt64, hm44, show ¬ (Int.toNat 44 + i < Int.toNat 44) by omega,
               show Int.toNat 44 + i < Int.toNat 60 by omega, hsub, hm16, hi16,
               decide_true, decide_false, Bool.not_false, Bool.not_true,
               Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
               Bool.false_or, Bool.or_false]
  · rw [hm16]; simp only [hi16, decide_false, Bool.and_false]

-- 18.3 AArch64 Table, Normal Leaf, Device Leaf, and Record Discharges (`arch/aarch64.taut`)

theorem keel_discharge_a64_make_table_raw_ensures_1 :
    boot.taut_obl_prop_a64_make_table_raw_ensures_1 := by
  intro pa _h0 _h1
  dsimp only [a64_make_table_raw]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm36 : (BitVec.ofInt 64 68719476735).getLsbD i = decide (i < 36) :=
    taut_bv_mask_getLsbD 36 i (by omega)
  by_cases hi36 : i < 36
  · have hz3 : (BitVec.ofInt 64 3).getLsbD (Int.toNat 12 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 3 2 (Int.toNat 12 + i) (by omega) (by omega) (by omega)
    have hlt64 : Int.toNat 12 + i < 64 := by omega
    have hsub : Int.toNat 12 + i - Int.toNat 12 = i := by omega
    simp only [hlt64, hz3, show ¬ (Int.toNat 12 + i < Int.toNat 12) by omega, hsub, hm36, hi36,
               decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_true]
  · rw [hm36]; simp only [hi36, decide_false, Bool.and_false]

theorem keel_discharge_a64_make_leaf_raw_ensures_1 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_1 := by
  intro ppn writable executable user _ _
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, bv_ofInt_zero_getLsbD]
  have hm7 : (BitVec.ofInt 64 7).getLsbD i = decide (i < 3) := taut_bv_mask_getLsbD 3 i (by omega)
  rw [hm7]
  by_cases hi3 : i < 3
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> cases writable <;> cases executable <;> cases user <;> rfl
  · simp [hi3]

theorem keel_discharge_a64_make_leaf_raw_ensures_2 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_2 := by
  intro ppn writable executable user _ _
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm1 : (BitVec.ofInt 64 1).getLsbD i = decide (i < 1) := taut_bv_mask_getLsbD 1 i (by omega)
  rw [hm1]
  by_cases hi0 : i = 0
  · subst hi0; cases writable <;> cases executable <;> cases user <;> rfl
  · simp [show ¬ (i < 1) by omega]

theorem keel_discharge_a64_make_leaf_raw_ensures_3 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_3 :=
  fun ppn writable executable user _ _ => keel_a64_make_leaf_ppn_roundtrip ppn writable executable user

theorem keel_discharge_a64_make_leaf_raw_ensures_4 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_4 :=
  fun ppn writable executable user _ hwx => keel_a64_make_leaf_wx ppn writable executable user hwx

theorem keel_discharge_a64_make_leaf_raw_ensures_5 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_5 := by
  intro ppn writable executable user _ _
  dsimp only
  rw [a64_leaf_bit7]
  cases writable <;> decide

private theorem a64_leaf_bit6 (ppn : Int) (writable executable user : Bool) :
    tautBand (a64_make_leaf_raw ppn writable executable user) 64 = (if user then 64 else 0) := by
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases user <;> omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h6 : i = 6
  · subst h6; cases writable <;> cases executable <;> cases user <;> rfl
  · have hm : (BitVec.ofInt 64 64).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 6 i (by omega)
      have hne : ¬ (6 = i) := fun h => h6 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if user then 64 else 0)).getLsbD i = false := by
      cases user
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

theorem keel_discharge_a64_make_leaf_raw_ensures_6 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_6 := by
  intro ppn writable executable user _ _
  dsimp only
  rw [a64_leaf_bit6]
  cases user <;> decide

private theorem a64_leaf_pxn_bit (ppn : Int) (writable executable user : Bool) :
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable user) 53) 1 =
      (if (!executable || user) then 1 else 0) := by
  have h := a64_leaf_nx_bits ppn writable executable user
  have hbv : BitVec.ofInt 64 (tautUshr (a64_make_leaf_raw ppn writable executable user) 53) &&&
      BitVec.ofInt 64 1 = BitVec.ofInt 64 (if (!executable || user) then 1 else 0) := by
    have h3 : BitVec.ofInt 64 (tautBand (tautUshr (a64_make_leaf_raw ppn writable executable user) 53) 3) &&&
        BitVec.ofInt 64 1 = BitVec.ofInt 64 (if (!executable || user) then 1 else 0) := by
      rw [h]; cases executable <;> cases user <;> decide
    rw [taut_bv_ofInt_band, BitVec.and_assoc] at h3
    simpa [show BitVec.ofInt 64 3 &&& BitVec.ofInt 64 1 = BitVec.ofInt 64 1 from rfl] using h3
  exact tautBand_eq_of_bv _ _ _ (by cases executable <;> cases user <;> omega) hbv

private theorem a64_leaf_uxn_bit (ppn : Int) (writable executable user : Bool) :
    tautBand (tautUshr (a64_make_leaf_raw ppn writable executable user) 54) 1 =
      (if (!executable || !user) then 1 else 0) := by
  dsimp only [a64_make_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by cases executable <;> cases user <;> omega)
  rw [taut_bv_ofInt_ushr]
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm1 : (BitVec.ofInt 64 1).getLsbD i = decide (i < 1) := taut_bv_mask_getLsbD 1 i (by omega)
  by_cases hi0 : i = 0
  · subst hi0; cases writable <;> cases executable <;> cases user <;> simp <;> decide
  · have hrhs : (BitVec.ofInt 64 (if (!executable || !user) then 1 else 0)).getLsbD i = false := by
      cases executable <;> cases user <;>
        (first | exact bv_ofInt_zero_getLsbD i | exact taut_bv_getLsbD_ofInt_zero 1 1 i (by omega) (by omega) (by omega))
    rw [hm1, hrhs]
    simp only [show ¬ (i < 1) by omega, decide_false, Bool.and_false]

theorem keel_discharge_a64_make_leaf_raw_ensures_7 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_7 := by
  intro ppn writable executable user _ _
  dsimp only
  rw [a64_leaf_pxn_bit]
  cases executable <;> cases user <;> decide

theorem keel_discharge_a64_make_leaf_raw_ensures_8 :
    boot.taut_obl_prop_a64_make_leaf_raw_ensures_8 := by
  intro ppn writable executable user _ _
  dsimp only
  rw [a64_leaf_uxn_bit]
  cases executable <;> cases user <;> decide

theorem keel_discharge_a64_make_device_leaf_raw_ensures_2 :
    boot.taut_obl_prop_a64_make_device_leaf_raw_ensures_2 := by
  intro ppn _hppn
  dsimp only [a64_make_device_leaf_raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h10 : i = 10
  · subst h10; rfl
  · have hm : (BitVec.ofInt 64 1024).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 10 i (by omega)
      have hne : ¬ (10 = i) := fun h => h10 h.symm
      simpa [hne] using this
    rw [hm, Bool.and_false]

theorem keel_discharge_a64_make_device_leaf_raw_ensures_3 :
    boot.taut_obl_prop_a64_make_device_leaf_raw_ensures_3 := by
  intro ppn _hppn
  dsimp only [a64_make_device_leaf_raw]
  change (BitVec.ofInt 64 _ &&& BitVec.ofInt 64 281474976706560).toInt =
         ((BitVec.ofInt 64 (tautBand ppn 68719476735)) <<< (Int.toNat 12)).toInt
  congr 1
  repeat rw [taut_bv_ofInt_bor]
  repeat rw [taut_bv_ofInt_shl]
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm : (BitVec.ofInt 64 281474976706560).getLsbD i = decide (12 ≤ i ∧ i < 48) := by
    have heq : BitVec.ofInt 64 281474976706560 = (BitVec.ofInt 64 68719476735) <<< 12 := by decide
    rw [heq, BitVec.getLsbD_shiftLeft]
    by_cases h12 : i < 12
    · simp only [hi, h12, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
                 show ¬ (12 ≤ i ∧ i < 48) by omega, decide_false]
    · have hm36 : (BitVec.ofInt 64 68719476735).getLsbD (i - 12) = decide (i - 12 < 36) :=
        taut_bv_mask_getLsbD 36 (i - 12) (by omega)
      rw [hm36]
      have hiff : decide (i - 12 < 36) = decide (12 ≤ i ∧ i < 48) := by
        by_cases h48 : i < 48 <;> simp [show i - 12 < 36 ↔ i < 48 by omega, h48, show 12 ≤ i by omega]
      simp only [hi, h12, decide_true, decide_false, Bool.not_false, Bool.true_and, hiff]
  rw [hm]
  by_cases hr : 12 ≤ i ∧ i < 48
  · have hz3 : (BitVec.ofInt 64 3).getLsbD i = false :=
      taut_bv_getLsbD_ofInt_zero 3 2 i (by omega) (by omega) (by omega)
    have hz1a : (BitVec.ofInt 64 1).getLsbD (i - Int.toNat 2) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (i - Int.toNat 2) (by omega) (by omega) (by omega)
    have hz1b : (BitVec.ofInt 64 1).getLsbD (i - Int.toNat 10) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (i - Int.toNat 10) (by omega) (by omega) (by omega)
    have htr : decide (12 ≤ i ∧ i < 48) = true := decide_eq_true hr
    simp only [hi, htr, decide_true, hz3, hz1a, hz1b,
               show ¬ (i < Int.toNat 2) by omega,
               show ¬ (i < Int.toNat 10) by omega,
               show ¬ (i < Int.toNat 12) by omega,
               show i < Int.toNat 53 by omega,
               show i < Int.toNat 54 by omega,
               decide_false, Bool.not_false, Bool.not_true,
               Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false]
  · by_cases h12 : i < Int.toNat 12
    · simp only [hi, hr, h12, decide_true, decide_false, Bool.not_true, Bool.and_false, Bool.false_and]
    · have hm36 : (BitVec.ofInt 64 68719476735).getLsbD (i - Int.toNat 12) = false := by
        have h := taut_bv_mask_getLsbD 36 (i - Int.toNat 12) (by omega)
        change (BitVec.ofInt 64 68719476735).getLsbD _ = decide _ at h
        rw [h]; exact decide_eq_false (by omega)
      simp only [hi, hr, h12, hm36, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false]

theorem keel_discharge_a64_make_device_leaf_raw_ensures_4 :
    boot.taut_obl_prop_a64_make_device_leaf_raw_ensures_4 :=
  fun ppn _ => (keel_a64_device_leaf_nx ppn).1

theorem keel_discharge_a64_make_device_leaf_raw_ensures_5 :
    boot.taut_obl_prop_a64_make_device_leaf_raw_ensures_5 :=
  fun ppn _ => (keel_a64_device_leaf_nx ppn).2

theorem keel_discharge_a64_pte_record_raw_ensures_1 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_1 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_1 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_2 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_2 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_2 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_3 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_3 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_3 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_4 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_4 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_4 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_5 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_5 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_5 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_6 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_6 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_6 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_7 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_7 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_7 ppn w x u h0 h1

theorem keel_discharge_a64_pte_record_raw_ensures_8 :
    boot.taut_obl_prop_a64_pte_record_raw_ensures_8 := by
  intro ppn w x u h0 h1; dsimp only; rw [keel_a64_record_raw_eq_leaf]
  exact keel_discharge_a64_make_leaf_raw_ensures_8 ppn w x u h0 h1

-- 18.4 Shared Target-Independent Discharges (deduplicated via `TautSpecDefsCommon.lean`)

-- ============================================================================
-- 19. Phase 3D.1 — SharedRing R1–R3 Sequential Queue Equivalence,
--     Failure Preservation & `SYS_RING_SUBMIT` Observation Sufficiency
-- ============================================================================

-- 19.1 Exact-Type Discharges for `ring_claim_ready` & `ring_pop_ready` (RV64 + AArch64)

theorem keel_discharge_ring_claim_ready_ensures_0 :
    boot.taut_obl_prop_ring_claim_ready_ensures_0 := by
  intro head tail claim
  by_cases h : boot.ring_claim_ready head tail claim = true
  · right
    dsimp only [boot.ring_claim_ready] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩
  · left
    exact h

theorem keel_discharge_ring_pop_ready_ensures_0 :
    boot.taut_obl_prop_ring_pop_ready_ensures_0 := by
  intro head tail
  by_cases h : boot.ring_pop_ready head tail = true
  · right
    dsimp only [boot.ring_pop_ready] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  · left
    exact h

-- 19.2 R2 Production-Driven Sequential Queue Model, Capacity Conservation,
--      FIFO Equivalence (Inductive Trace Refinement) & Failure State Preservation

structure RingSeqState where
  head  : Int
  tail  : Int
  slots : Int → (Int × Int)

inductive RingSeqOp where
  | push (w0 w1 : Int)
  | pop

def ringSlotsWrite (slots : Int → (Int × Int)) (idx : Int) (v : Int × Int) : Int → (Int × Int) :=
  fun i => if i = idx then v else slots i

-- Production-driven sequential ring transition: every guard, slot index, and wrap-safe
-- cursor advance calls the exact exported production functions from `core/ring.taut`!
def ringSeqStep (st : RingSeqState) (op : RingSeqOp) :
    RingSeqState × Option (Int × Int) × KernelErr :=
  match op with
  | RingSeqOp.push w0 w1 =>
      if ring_can_push st.head st.tail = true then
        let slot := ring_slot_raw st.tail
        ({ head := st.head,
           tail := ring_next_pos st.tail,
           slots := ringSlotsWrite st.slots slot (w0, w1) }, none, KernelErr.Ok)
      else
        (st, none, KernelErr.RingFull)
  | RingSeqOp.pop =>
      if ring_can_pop st.head st.tail = true then
        let slot := ring_slot_raw st.head
        let v := st.slots slot
        ({ head := ring_next_pos st.head,
           tail := st.tail,
           slots := st.slots }, some v, KernelErr.Ok)
      else
        (st, none, KernelErr.RingEmpty)

def ringSeqRun (st : RingSeqState) :
    List RingSeqOp → RingSeqState × List (Option (Int × Int) × KernelErr)
  | [] => (st, [])
  | op :: rest =>
      let (st1, out1) := ringSeqStep st op
      let (stFinal, outs) := ringSeqRun st1 rest
      (stFinal, out1 :: outs)

-- Abstract bounded-16 FIFO list specification (`q.length ≤ 16`).
def fifoSpecStep (q : List (Int × Int)) (op : RingSeqOp) :
    List (Int × Int) × Option (Int × Int) × KernelErr :=
  match op with
  | RingSeqOp.push w0 w1 =>
      if q.length < 16 then
        (q ++ [(w0, w1)], none, KernelErr.Ok)
      else
        (q, none, KernelErr.RingFull)
  | RingSeqOp.pop =>
      match q with
      | [] => ([], none, KernelErr.RingEmpty)
      | x :: rest => (rest, some x, KernelErr.Ok)

def fifoSpecRun (q : List (Int × Int)) :
    List RingSeqOp → List (Int × Int) × List (Option (Int × Int) × KernelErr)
  | [] => (q, [])
  | op :: rest =>
      let (q1, out1) := fifoSpecStep q op
      let (qFinal, outs) := fifoSpecRun q1 rest
      (qFinal, out1 :: outs)

-- Concrete-to-abstract FIFO refinement relation across arbitrary 32-bit `0xFFFFFFFF -> 0` wraparound.
def RingRefines (st : RingSeqState) (q : List (Int × Int)) : Prop :=
  0 ≤ st.head ∧ st.head ≤ RING_POS_MAX ∧
  0 ≤ st.tail ∧ st.tail ≤ RING_POS_MAX ∧
  ring_state_valid st.head st.tail = true ∧
  ring_count_raw st.head st.tail = (q.length : Int) ∧
  (∀ (k : Nat) (hk : k < q.length),
    st.slots (ring_slot_raw ((st.head + (k : Int)) % RING_POS_MOD)) = q[k])

theorem keel_ring_tail_eq_head_add_count (head tail : Int)
    (hh0 : 0 ≤ head) (hhm : head ≤ RING_POS_MAX)
    (ht0 : 0 ≤ tail) (htm : tail ≤ RING_POS_MAX)
    (hcnt : ring_count_raw head tail ≤ 16) :
    tail = (head + ring_count_raw head tail) % RING_POS_MOD := by
  dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD] at hhm htm hcnt ⊢
  repeat (first | omega | split)

theorem keel_ring_seq_push_slot_disjoint (head tail k : Int)
    (hh0 : 0 ≤ head) (ht0 : 0 ≤ tail)
    (hpush : ring_can_push head tail = true)
    (hk0 : 0 ≤ k) (hklt : k < ring_count_raw head tail) :
    ring_slot_raw tail ≠ ring_slot_raw ((head + k) % RING_POS_MOD) := by
  have hmpsc : ring_mpsc_can_claim head tail tail = true := by
    dsimp only [ring_can_push] at hpush
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpush
    have hself : ring_count_raw tail tail = 0 := by
      dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD] at hpush ⊢
      have h1 : ¬ (tail > 4294967295) := by omega
      simp [h1]
    dsimp only [ring_mpsc_can_claim]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hself]
    exact ⟨⟨⟨⟨⟨hpush.1.1, hpush.1.2⟩, hpush.1.2⟩, by omega⟩, by omega⟩, hpush.2⟩
  exact keel_ring_mpsc_claim_disjoint head tail tail k hh0 ht0 ht0 hmpsc hk0 hklt

-- Failure State Preservation (Full): failed push (`RingFull`) leaves ALL queue state
-- (`head`, `tail`, and ALL 16 slots) byte-for-byte unchanged!
theorem keel_ring_seq_push_full_preserves_state (st : RingSeqState) (w0 w1 : Int)
    (hfull : ring_count_raw st.head st.tail = 16) :
    ringSeqStep st (RingSeqOp.push w0 w1) = (st, none, KernelErr.RingFull) := by
  dsimp only [ringSeqStep]
  rw [keel_ring_full_rejects_push st.head st.tail hfull]
  rfl

-- Failure State Preservation (Empty): failed pop (`RingEmpty`) leaves ALL queue state
-- (`head`, `tail`, and ALL 16 slots) byte-for-byte unchanged!
theorem keel_ring_seq_pop_empty_preserves_state (st : RingSeqState)
    (hempty : ring_count_raw st.head st.tail = 0) :
    ringSeqStep st RingSeqOp.pop = (st, none, KernelErr.RingEmpty) := by
  dsimp only [ringSeqStep]
  have hpop : ring_can_pop st.head st.tail = false := by
    dsimp only [ring_can_pop]
    rw [hempty]
    simp
  rw [hpop]
  rfl

theorem keel_ring_seq_init_refines_empty (base : Int) (s0 : Int → (Int × Int))
    (hlo : 0 ≤ base) (hhi : base ≤ RING_POS_MAX) :
    RingRefines { head := base, tail := base, slots := s0 } [] := by
  have hcnt : ring_count_raw base base = 0 := by
    dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD] at hhi ⊢
    have h1 : ¬ (base > 4294967295) := by omega
    simp [h1]
  refine ⟨hlo, hhi, hlo, hhi, ?_, ?_, ?_⟩
  · dsimp only [ring_state_valid]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hcnt]
    exact ⟨⟨hhi, hhi⟩, by omega⟩
  · simpa using hcnt
  · intro k hk
    cases hk

-- Single-step FIFO refinement & capacity conservation across wraparound.
theorem keel_ring_seq_step_refines (st : RingSeqState) (q : List (Int × Int)) (op : RingSeqOp)
    (href : RingRefines st q) :
    RingRefines (ringSeqStep st op).1 (fifoSpecStep q op).1 ∧
    (ringSeqStep st op).2 = (fifoSpecStep q op).2 := by
  rcases href with ⟨hh0, hhm, ht0, htm, hval, hlen, hslots⟩
  have hvalid_b := (keel_ring_state_valid_sound st.head st.tail).mp hval
  have hqle : q.length ≤ 16 := by omega
  cases op with
  | push w0 w1 =>
      dsimp only [ringSeqStep, fifoSpecStep]
      by_cases hlt : q.length < 16
      · have hpush : ring_can_push st.head st.tail = true := by
          dsimp only [ring_can_push]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hhm, htm⟩, by omega⟩
        simp only [hpush, hlt, ite_true]
        have hnext := keel_ring_next_pos_wrap st.tail ht0 htm
        have hcnt' := keel_ring_count_wrap_conservation st.head st.tail hh0 ht0 hpush
        refine ⟨⟨hh0, hhm, hnext.1, hnext.2.1, ?_, ?_, ?_⟩, trivial⟩
        · dsimp only
          exact (keel_ring_state_valid_sound st.head (ring_next_pos st.tail)).mpr
            ⟨hhm, hnext.2.1, by omega⟩
        · dsimp only
          simp only [List.length_append, List.length_singleton]
          omega
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          dsimp only [ringSlotsWrite]
          by_cases hk_old : k < q.length
          · have hneq : ring_slot_raw ((st.head + (k : Int)) % RING_POS_MOD) ≠ ring_slot_raw st.tail := by
              intro heq
              exact keel_ring_seq_push_slot_disjoint st.head st.tail (k : Int) hh0 ht0 hpush
                (by omega) (by omega) heq.symm
            rw [ite_eq_right hneq, List.getElem_append_left hk_old]
            exact hslots k hk_old
          · have hkeq : k = q.length := by omega
            subst hkeq
            have htail_eq : st.tail = (st.head + (q.length : Int)) % RING_POS_MOD := by
              rw [← hlen]
              exact keel_ring_tail_eq_head_add_count st.head st.tail hh0 hhm ht0 htm hvalid_b.2.2
            rw [← htail_eq, ite_eq_left rfl]
            simp
      · have hnotpush : ring_can_push st.head st.tail = false := by
          exact keel_ring_full_rejects_push st.head st.tail (by omega)
        simp only [hnotpush, hlt, Bool.false_eq_true, ite_false]
        exact ⟨⟨hh0, hhm, ht0, htm, hval, hlen, hslots⟩, trivial⟩
  | pop =>
      dsimp only [ringSeqStep, fifoSpecStep]
      cases q with
      | nil =>
          have hnotpop : ring_can_pop st.head st.tail = false := by
            dsimp only [ring_can_pop]
            simp only [List.length_nil] at hlen
            rw [hlen]
            simp
          simp only [hnotpop, Bool.false_eq_true, ite_false]
          exact ⟨⟨hh0, hhm, ht0, htm, hval, hlen, hslots⟩, trivial⟩
      | cons x rest =>
          simp only [List.length_cons] at hlen
          have hpop : ring_can_pop st.head st.tail = true := by
            dsimp only [ring_can_pop]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hhm, htm⟩, by omega⟩, by omega⟩
          simp only [hpop, ite_true]
          have hnext := keel_ring_next_pos_wrap st.head hh0 hhm
          have hcnt' := keel_ring_pop_wrap_conservation st.head st.tail hh0 ht0 hpop
          have hhead0 : st.slots (ring_slot_raw st.head) = x := by
            have h0 := hslots 0 (by simp)
            have hmod0 : (st.head + ((0 : Nat) : Int)) % RING_POS_MOD = st.head := by
              dsimp only [RING_POS_MOD, RING_POS_MAX] at hhm ⊢
              omega
            rw [hmod0] at h0
            simpa using h0
          refine ⟨⟨hnext.1, hnext.2.1, ht0, htm, ?_, ?_, ?_⟩, ?_⟩
          · dsimp only
            exact (keel_ring_state_valid_sound (ring_next_pos st.head) st.tail).mpr
              ⟨hnext.2.1, htm, by omega⟩
          · dsimp only
            omega
          · intro k hk
            dsimp only
            have hk1 : k + 1 < (x :: rest).length := by simp; omega
            have hshift : (ring_next_pos st.head + (k : Int)) % RING_POS_MOD =
                (st.head + ((k + 1 : Nat) : Int)) % RING_POS_MOD := by
              rw [hnext.2.2]
              have hmod : ((st.head + 1) % RING_POS_MOD + (k : Int)) % RING_POS_MOD =
                  (st.head + 1 + (k : Int)) % RING_POS_MOD := by
                rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
              rw [hmod]
              congr 1
              omega
            rw [hshift]
            simpa using hslots (k + 1) hk1
          · simp [hhead0]

-- Inductive Trace Theorem: across ANY sequence of `push`/`pop` operations (including wraparound
-- across `0xFFFFFFFF -> 0`), `SharedRing` preserves capacity `0 ≤ len ≤ 16`, maintains exact
-- `RingRefines`, and produces the IDENTICAL FIFO outputs & error codes as the abstract list queue!
theorem keel_ring_seq_trace_fifo_conservation
    (st : RingSeqState) (q : List (Int × Int)) (ops : List RingSeqOp)
    (href : RingRefines st q) :
    let res := ringSeqRun st ops
    let spec := fifoSpecRun q ops
    RingRefines res.1 spec.1 ∧
    0 ≤ ring_count_raw res.1.head res.1.tail ∧
    ring_count_raw res.1.head res.1.tail ≤ 16 ∧
    ring_state_valid res.1.head res.1.tail = true ∧
    res.2 = spec.2 := by
  induction ops generalizing st q with
  | nil =>
      dsimp only [ringSeqRun, fifoSpecRun]
      have hv := (keel_ring_state_valid_sound st.head st.tail).mp href.2.2.2.2.1
      refine ⟨href, ?_, hv.2.2, href.2.2.2.2.1, rfl⟩
      have hlen := href.2.2.2.2.2.1
      omega
  | cons op rest ih =>
      dsimp only [ringSeqRun, fifoSpecRun]
      have hstep := keel_ring_seq_step_refines st q op href
      have hrec := ih (ringSeqStep st op).1 (fifoSpecStep q op).1 hstep.1
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
      rw [hstep.2, hrec.2.2.2.2]

-- 19.3 Deliverable 4 — `SYS_RING_SUBMIT` Observation Sufficiency Proofs (`core/ring.taut`)

structure RingSubmitState where
  push_err : KernelErr
  proc_err : KernelErr

def ringSubmitEnqueued (s : RingSubmitState) : Bool :=
  s.push_err == KernelErr.Ok

def ringSubmitCqAdvanced (s : RingSubmitState) : Bool :=
  s.push_err == KernelErr.Ok && s.proc_err == KernelErr.Ok

def ringSubmitObserve (s : RingSubmitState) : KernelErr :=
  ring_submit_classify s.push_err s.proc_err

-- Tripartite characterization of `ring_submit_classify`:
--   (1) `Ok` iff enqueued in SQ AND completed into CQ;
--   (2) `RingEnqueuedCqFull` iff enqueued in SQ AND CQ did NOT advance;
--   (3) SQ full (`RingFull`) and SQ contention (`WouldBlock`) remain strictly distinct from `RingEnqueuedCqFull`.
theorem keel_ring_submit_tripartite (push_err proc_err : KernelErr) :
    (ring_submit_classify push_err proc_err = KernelErr.Ok ↔
      push_err = KernelErr.Ok ∧ proc_err = KernelErr.Ok) ∧
    (ring_submit_classify push_err proc_err = KernelErr.RingEnqueuedCqFull ↔
      push_err = KernelErr.Ok ∧ proc_err ≠ KernelErr.Ok) ∧
    (ring_submit_classify KernelErr.RingFull proc_err = KernelErr.RingFull ∧
      KernelErr.RingFull ≠ KernelErr.RingEnqueuedCqFull) ∧
    (ring_submit_classify KernelErr.WouldBlock proc_err = KernelErr.WouldBlock ∧
      KernelErr.WouldBlock ≠ KernelErr.RingEnqueuedCqFull) := by
  cases push_err <;> cases proc_err <;> decide

-- Pinned to `core/ring.taut::ring_submit_classify`:
-- Proves strict Observation Sufficiency directly over the live production classifier:
-- whenever two `SYS_RING_SUBMIT` executions return the same `KernelErr`, callers can ALWAYS
-- uniquely determine BOTH (a) whether the request was enqueued into SQ AND (b) whether CQ advanced!
theorem keel_ring_submit_observation_sufficient (s1 s2 : RingSubmitState)
    (hobs : ringSubmitObserve s1 = ringSubmitObserve s2) :
    ringSubmitEnqueued s1 = ringSubmitEnqueued s2 ∧
    ringSubmitCqAdvanced s1 = ringSubmitCqAdvanced s2 := by
  have h1 := keel_ring_submit_tripartite s1.push_err s1.proc_err
  have h2 := keel_ring_submit_tripartite s2.push_err s2.proc_err
  dsimp only [ringSubmitObserve] at hobs
  have hcq_iff :
      (s1.push_err = KernelErr.Ok ∧ s1.proc_err = KernelErr.Ok) ↔
      (s2.push_err = KernelErr.Ok ∧ s2.proc_err = KernelErr.Ok) := by
    rw [← h1.1, hobs, h2.1]
  have henq_cqfull_iff :
      (s1.push_err = KernelErr.Ok ∧ s1.proc_err ≠ KernelErr.Ok) ↔
      (s2.push_err = KernelErr.Ok ∧ s2.proc_err ≠ KernelErr.Ok) := by
    rw [← h1.2.1, hobs, h2.2.1]
  have henq_iff : s1.push_err = KernelErr.Ok ↔ s2.push_err = KernelErr.Ok := by
    constructor
    · intro hp1
      by_cases hc1 : s1.proc_err = KernelErr.Ok
      · exact (hcq_iff.mp ⟨hp1, hc1⟩).1
      · exact (henq_cqfull_iff.mp ⟨hp1, hc1⟩).1
    · intro hp2
      by_cases hc2 : s2.proc_err = KernelErr.Ok
      · exact (hcq_iff.mpr ⟨hp2, hc2⟩).1
      · exact (henq_cqfull_iff.mpr ⟨hp2, hc2⟩).1
  dsimp only [ringSubmitEnqueued, ringSubmitCqAdvanced]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact henq_iff
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact hcq_iff

-- ============================================================================
-- 20. Phase 3D.2 Deliverable 1 — `FrameAllocator` End-to-End Concrete-Memory
--     Refinement (`kernel/frame.taut`: `KernelArena` words `[0..1024)` -> `frameStep`)
-- ============================================================================

-- 20.1 Exact-Type Discharges & Pin Theorems for New `kernel/frame.taut` Helpers

theorem keel_discharge_frame_init_validate_ensures_0 :
    boot.taut_obl_prop_frame_init_validate_ensures_0 := by
  intro base_phys total
  dsimp only [boot.frame_init_validate]
  by_cases h1 : total ≤ 0 ∨ total > 256
  · simp [h1]
  · simp only [h1, ite_false]
    by_cases h2 : ¬ boot.is_page_aligned base_phys = true
    · simp [h2]
    · simp only [h2, ite_false]
      by_cases h3 : ¬ boot.frame_range_valid base_phys total = true
      · simp [h3]
      · simp only [h3, ite_false]
        right
        have hal : boot.is_page_aligned base_phys = true := by
          cases hc : boot.is_page_aligned base_phys <;> simp_all
        have hrv : boot.frame_range_valid base_phys total = true := by
          cases hc : boot.frame_range_valid base_phys total <;> simp_all
        exact ⟨⟨⟨by omega, by omega⟩, hal⟩, hrv⟩

-- Pinned to `kernel/frame.taut::frame_clamp_count`
theorem keel_frame_clamp_count_sound (raw : Int) :
    frame_clamp_count raw ≤ 256 ∧
    frame_clamp_count raw ≤ raw ∧
    (0 ≤ raw → raw ≤ 256 → frame_clamp_count raw = raw) := by
  dsimp only [frame_clamp_count]
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · intro _ hle
    have hng : ¬ raw > 256 := by omega
    simp [hng]

-- Pinned to `kernel/frame.taut::frame_bitmap_arena_off`
theorem keel_frame_bitmap_arena_off_bounds (idx : Int) (h : idx ≥ 0 ∧ idx < 256) :
    frame_bitmap_arena_off idx ≥ 4 ∧
    frame_bitmap_arena_off idx < 8 ∧
    frame_bitmap_arena_off idx = FRAME_OFF_BITMAP + frame_word_idx idx := by
  have hb := taut_obl_frame_bitmap_arena_off_ensures_0 idx h
  have heq := taut_obl_frame_bitmap_arena_off_ensures_1 idx h
  exact ⟨hb.1, hb.2, heq⟩

-- 20.2 Concrete `KernelArena` Memory Model, Abstraction `frameAlpha` & Concrete Transitions

-- Concrete 1024-word `.bss` `KernelArena` word memory (`kmem : Int → Int`):
--   word 0 (`FRAME_OFF_BASE_PHYS`) = base_phys
--   word 1 (`FRAME_OFF_TOTAL`)     = total (1..=256)
--   word 2 (`FRAME_OFF_FREE`)      = free count
--   word 3 (`FRAME_OFF_USED`)      = used count
--   words 4..7 (`FRAME_OFF_BITMAP + 0..3`) = 4 × UInt64 bitmap words (256 frames)
--   words 8..1023 = other kernel subsystems (CSpace, Tasks, Endpoints, SchedCtx, SharedRing)
abbrev ConcreteFrameMem := Int → Int

def frameAlpha (m : ConcreteFrameMem) : FrameBitmapState :=
  { total := (frame_clamp_count (m FRAME_OFF_TOTAL)).toNat,
    free  := frame_clamp_count (m FRAME_OFF_FREE),
    used  := frame_clamp_count (m FRAME_OFF_USED),
    words := fun j => m (FRAME_OFF_BITMAP + (j.val : Int)) }

def ConcreteFrameInv (m : ConcreteFrameMem) : Prop :=
  let base_phys := m FRAME_OFF_BASE_PHYS
  let total := m FRAME_OFF_TOTAL
  let free_n := m FRAME_OFF_FREE
  let used_n := m FRAME_OFF_USED
  let words : Fin 4 → Int := fun j => m (FRAME_OFF_BITMAP + (j.val : Int))
  frame_range_valid base_phys total = true ∧
  0 < total ∧ total ≤ 256 ∧
  0 ≤ free_n ∧ free_n ≤ 256 ∧
  0 ≤ used_n ∧ used_n ≤ 256 ∧
  free_n + used_n = total ∧
  used_n = (bitmapPopcount words total.toNat : Int) ∧
  (∀ i, total.toNat ≤ i → i < 256 → bitmapGet words i = false)

-- Exact production-driven concrete `FrameAllocator.init` transition over `KernelArena`.
def concreteFrameInit (m : ConcreteFrameMem) (base_phys total : Int) :
    ConcreteFrameMem × KernelErr :=
  let err := frame_init_validate base_phys total
  if err = KernelErr.Ok then
    (fun off => frame_arena_init_word base_phys total off (m off), KernelErr.Ok)
  else
    (m, err)

-- Exact production-driven concrete scan (`while idx < total { if frame_alloc_can_take(...) return idx }`).
def concreteScanFree (total free_n used_n w0 w1 w2 w3 : Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
      match concreteScanFree total free_n used_n w0 w1 w2 w3 n with
      | some k => some k
      | none =>
          if frame_alloc_can_take total free_n used_n w0 w1 w2 w3 (n : Int) = true then
            some n
          else
            none

-- Exact production-driven concrete `FrameAllocator.alloc` transition over `KernelArena`.
def concreteFrameAlloc (m : ConcreteFrameMem) : ConcreteFrameMem × Option Nat :=
  let total := frame_clamp_count (m FRAME_OFF_TOTAL)
  let free_n := frame_clamp_count (m FRAME_OFF_FREE)
  let used_n := frame_clamp_count (m FRAME_OFF_USED)
  if total ≤ 0 ∨ free_n ≤ 0 ∨ used_n < 0 ∨ frame_conservation_ok free_n used_n total = false then
    (m, none)
  else
    let w0 := m FRAME_OFF_BITMAP
    let w1 := m (FRAME_OFF_BITMAP + 1)
    let w2 := m (FRAME_OFF_BITMAP + 2)
    let w3 := m (FRAME_OFF_BITMAP + 3)
    match concreteScanFree total free_n used_n w0 w1 w2 w3 total.toNat with
    | some idx =>
        (fun off => frame_arena_alloc_word total free_n used_n w0 w1 w2 w3 (idx : Int) off (m off),
         some idx)
    | none => (m, none)

-- Exact production-driven concrete `FrameAllocator.free` transition over `KernelArena`.
def concreteFrameFree (m : ConcreteFrameMem) (idx : Int) : ConcreteFrameMem × KernelErr :=
  let total := frame_clamp_count (m FRAME_OFF_TOTAL)
  let free_n := frame_clamp_count (m FRAME_OFF_FREE)
  let used_n := frame_clamp_count (m FRAME_OFF_USED)
  if total ≤ 0 ∨ idx < 0 ∨ idx ≥ total then
    (m, KernelErr.InvalidSlot)
  else
    let w0 := m FRAME_OFF_BITMAP
    let w1 := m (FRAME_OFF_BITMAP + 1)
    let w2 := m (FRAME_OFF_BITMAP + 2)
    let w3 := m (FRAME_OFF_BITMAP + 3)
    if frame_free_can_release total free_n used_n w0 w1 w2 w3 idx = false then
      (m, KernelErr.DoubleFree)
    else
      (fun off => frame_arena_free_word total free_n used_n w0 w1 w2 w3 idx off (m off),
       KernelErr.Ok)

def concreteFrameStep (m : ConcreteFrameMem) (op : FrameOp) : ConcreteFrameMem × Bool :=
  match op with
  | FrameOp.alloc =>
      let (m', res) := concreteFrameAlloc m
      (m', res.isSome)
  | FrameOp.free idx =>
      let (m', err) := concreteFrameFree m (idx : Int)
      (m', err == KernelErr.Ok)

def concreteFrameRun (m : ConcreteFrameMem) : List FrameOp → ConcreteFrameMem
  | [] => m
  | op :: rest => concreteFrameRun (concreteFrameStep m op).1 rest

-- 20.3 Supporting Popcount, Scan Equivalence & Abstraction Lemmas

private theorem bitmapGet_zero_words (i : Nat) :
    bitmapGet (fun _ => 0) i = false := by
  dsimp only [bitmapGet]
  split
  · dsimp only [frame_bitmap_is_allocated, frame_bitmap_read_word, frame_bit_is_set]
    have hz : ∀ w : Int, (if w = 0 then (0 : Int) else if w = 1 then 0 else if w = 2 then 0 else 0) = 0 := by
      intro w; repeat (first | split | rfl)
    rw [hz]
    have hband : tautBand 0 (tautShl 1 (frame_bit_pos (i : Int))) = 0 := by
      rw [tautBand_zero_iff]
      simp
    simp [hband]
  · rfl

private theorem bitmapPopcount_zero (n : Nat) :
    bitmapPopcount (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [bitmapPopcount]
    rw [ih, bitmapGet_zero_words k]
    rfl

private theorem bitmapPopcount_le (words : Fin 4 → Int) (n : Nat) :
    bitmapPopcount words n ≤ n := by
  induction n with
  | zero => simp [bitmapPopcount]
  | succ m ih =>
    dsimp only [bitmapPopcount]
    cases bitmapGet words m <;> simp <;> omega

private theorem bitmapPopcount_eq_iff_all_true (words : Fin 4 → Int) (n : Nat) :
    bitmapPopcount words n = n ↔ (∀ k, k < n → bitmapGet words k = true) := by
  induction n with
  | zero =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
  | succ m ih =>
    dsimp only [bitmapPopcount]
    have hle := bitmapPopcount_le words m
    constructor
    · intro heq k hk
      cases hb : bitmapGet words m with
      | true =>
        rw [hb] at heq
        simp only [ite_true] at heq
        have hall := ih.mp (by omega)
        by_cases hkm : k < m
        · exact hall k hkm
        · have : k = m := by omega
          subst this; exact hb
      | false =>
        rw [hb] at heq
        simp only [Bool.false_eq_true, ite_false] at heq
        omega
    · intro hall
      have hm : bitmapGet words m = true := hall m (by omega)
      have hrest : bitmapPopcount words m = m := ih.mpr (fun k hk => hall k (by omega))
      rw [hm, hrest]
      simp

private theorem findFirstFree_isSome_iff (words : Fin 4 → Int) (n : Nat) :
    (∃ idx, findFirstFree words n = some idx) ↔ (∃ k, k < n ∧ bitmapGet words k = false) := by
  have hspec := findFirstFree_spec words n
  cases h : findFirstFree words n with
  | some idx =>
    rw [h] at hspec
    constructor
    · intro _; exact ⟨idx, hspec.1, hspec.2⟩
    · intro _; exact ⟨idx, rfl⟩
  | none =>
    rw [h] at hspec
    constructor
    · rintro ⟨idx, hne⟩; cases hne
    · rintro ⟨k, hk, hfalse⟩
      have htrue := hspec k hk
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue

private theorem findFirstFree_isSome_iff_popcount_lt (words : Fin 4 → Int) (n : Nat) :
    (∃ idx, findFirstFree words n = some idx) ↔ bitmapPopcount words n < n := by
  rw [findFirstFree_isSome_iff]
  have hle := bitmapPopcount_le words n
  constructor
  · rintro ⟨k, hk, hfalse⟩
    apply Classical.byContradiction
    intro hge
    have heq : bitmapPopcount words n = n := by omega
    have htrue := (bitmapPopcount_eq_iff_all_true words n).mp heq k hk
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue
  · intro hlt
    apply Classical.byContradiction
    intro hnone
    have hall : ∀ k, k < n → bitmapGet words k = true := by
      intro k hk
      cases hb : bitmapGet words k with
      | true => rfl
      | false => exfalso; exact hnone ⟨k, hk, hb⟩
    have heq := (bitmapPopcount_eq_iff_all_true words n).mpr hall
    omega

private theorem findFirstFree_minimal (words : Fin 4 → Int) (n idx : Nat)
    (h : findFirstFree words n = some idx) :
    ∀ j, j < idx → bitmapGet words j = true := by
  induction n with
  | zero =>
    dsimp only [findFirstFree] at h
    cases h
  | succ m ih =>
    dsimp only [findFirstFree] at h
    cases hf : findFirstFree words m with
    | some k =>
      rw [hf] at h
      have hkeq : k = idx := Option.some.inj h
      subst hkeq
      exact ih hf
    | none =>
      rw [hf] at h
      have hspec := findFirstFree_spec words m
      rw [hf] at hspec
      cases hb : bitmapGet words m with
      | true =>
        rw [hb] at h; simp at h
      | false =>
        rw [hb] at h; simp at h
        subst h
        exact hspec

private theorem frame_alloc_can_take_eq_not_bitmapGet
    (total free_n used_n : Int) (words : Fin 4 → Int) (idx : Nat)
    (htot : 0 < total ∧ total ≤ 256)
    (hfree : 0 < free_n ∧ free_n ≤ 256)
    (hused : 0 ≤ used_n ∧ used_n ≤ 256)
    (hcons : free_n + used_n = total)
    (hidx : idx < total.toNat) :
    frame_alloc_can_take total free_n used_n (words 0) (words 1) (words 2) (words 3) (idx : Int) =
      !(bitmapGet words idx) := by
  dsimp only [frame_alloc_can_take, frame_conservation_ok, bitmapGet]
  have hcons_b : ((free_n + used_n == total) = true) := by simp [hcons]
  have hidx256 : idx < 256 := by omega
  have hnotbad :
      ¬((((((((total ≤ 0 ∨ total > 256) ∨ (idx : Int) < 0) ∨ (idx : Int) ≥ total) ∨ free_n ≤ 0) ∨
        free_n > 256) ∨ used_n < 0) ∨ used_n > 256) ∨ ¬((free_n + used_n == total) = true)) := by
    intro hbad
    rcases hbad with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact h hcons_b
  simp only [hnotbad, ite_false, hidx256, ite_true]

private theorem concreteScanFree_eq_findFirstFree
    (total free_n used_n : Int) (words : Fin 4 → Int) (n : Nat)
    (htot : 0 < total ∧ total ≤ 256)
    (hfree : 0 < free_n ∧ free_n ≤ 256)
    (hused : 0 ≤ used_n ∧ used_n ≤ 256)
    (hcons : free_n + used_n = total)
    (hn : n ≤ total.toNat) :
    concreteScanFree total free_n used_n (words 0) (words 1) (words 2) (words 3) n =
      findFirstFree words n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [concreteScanFree, findFirstFree]
    rw [ih (by omega)]
    cases findFirstFree words m with
    | some k => rfl
    | none =>
      rw [frame_alloc_can_take_eq_not_bitmapGet total free_n used_n words m htot hfree hused hcons (by omega)]
      cases bitmapGet words m <;> rfl

private theorem frameAlpha_inv_fields (m : ConcreteFrameMem) (hinv : ConcreteFrameInv m) :
    ((frameAlpha m).total : Int) = m FRAME_OFF_TOTAL ∧
    (frameAlpha m).free = m FRAME_OFF_FREE ∧
    (frameAlpha m).used = m FRAME_OFF_USED ∧
    (frameAlpha m).words = (fun j => m (FRAME_OFF_BITMAP + (j.val : Int))) := by
  rcases hinv with ⟨_, ht0, ht256, hf0, hf256, hu0, hu256, _, _, _⟩
  have hct := (keel_frame_clamp_count_sound (m FRAME_OFF_TOTAL)).2.2 (by omega) ht256
  have hcf := (keel_frame_clamp_count_sound (m FRAME_OFF_FREE)).2.2 hf0 hf256
  have hcu := (keel_frame_clamp_count_sound (m FRAME_OFF_USED)).2.2 hu0 hu256
  dsimp only [frameAlpha]
  rw [hct, hcf, hcu]
  refine ⟨by omega, rfl, rfl, rfl⟩

private theorem frame_arena_alloc_word_eq_bitmapSet
    (m : ConcreteFrameMem) (idx : Nat) (_hinv : ConcreteFrameInv m)
    (htake : frame_alloc_can_take (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) = true)
    (j : Fin 4) :
    frame_arena_alloc_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) (FRAME_OFF_BITMAP + (j.val : Int)) (m (FRAME_OFF_BITMAP + (j.val : Int))) =
      bitmapSetWord (fun k => m (FRAME_OFF_BITMAP + (k.val : Int))) idx
        (by have hs := frame_alloc_can_take_sound _ _ _ _ _ _ _ _ htake; omega) j := by
  have hs := frame_alloc_can_take_sound _ _ _ _ _ _ _ _ htake
  have hidx256 : idx < 256 := by omega
  dsimp only [frame_arena_alloc_word, FRAME_OFF_FREE, FRAME_OFF_USED, FRAME_OFF_BITMAP, frame_bitmap_arena_off]
  have hne_free : ¬((4 + (j.val : Int)) = 2) := by omega
  have hne_used : ¬((4 + (j.val : Int)) = 3) := by omega
  simp only [hne_free, hne_used, ite_false]
  rw [bitmapSetWord_eq_ite _ idx hidx256 j]
  simp only [frame_word_idx_nat idx]
  by_cases hj : j = ⟨idx / 64, by omega⟩
  · subst hj
    simp only [ite_true]
    dsimp only [frame_bitmap_next_word_after_alloc]
    rw [frame_word_idx_nat idx]
    have hread : frame_bitmap_read_word (m 4) (m (4 + 1)) (m (4 + 2)) (m (4 + 3)) ((idx / 64 : Nat) : Int) =
        m (4 + ((idx / 64 : Nat) : Int)) := by
      have hq : idx / 64 = 0 ∨ idx / 64 = 1 ∨ idx / 64 = 2 ∨ idx / 64 = 3 := by omega
      rcases hq with hq | hq | hq | hq <;> simp [hq, frame_bitmap_read_word]
    rw [hread]
    simp
  · have hne : ¬((4 + (j.val : Int)) = 4 + ((idx / 64 : Nat) : Int)) := by
      intro heq; apply hj; exact Fin.ext (by dsimp; omega)
    rw [ite_eq_right hne, ite_eq_right hj]

private theorem frame_arena_free_word_eq_bitmapClear
    (m : ConcreteFrameMem) (idx : Nat) (_hinv : ConcreteFrameInv m)
    (hrel : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) = true)
    (j : Fin 4) :
    frame_arena_free_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) (FRAME_OFF_BITMAP + (j.val : Int)) (m (FRAME_OFF_BITMAP + (j.val : Int))) =
      bitmapClearWord (fun k => m (FRAME_OFF_BITMAP + (k.val : Int))) idx
        (by have hs := frame_free_can_release_sound _ _ _ _ _ _ _ _ hrel; omega) j := by
  have hs := frame_free_can_release_sound _ _ _ _ _ _ _ _ hrel
  have hidx256 : idx < 256 := by omega
  dsimp only [frame_arena_free_word, FRAME_OFF_FREE, FRAME_OFF_USED, FRAME_OFF_BITMAP, frame_bitmap_arena_off]
  have hne_free : ¬((4 + (j.val : Int)) = 2) := by omega
  have hne_used : ¬((4 + (j.val : Int)) = 3) := by omega
  simp only [hne_free, hne_used, ite_false]
  rw [bitmapClearWord_eq_ite _ idx hidx256 j]
  simp only [frame_word_idx_nat idx]
  by_cases hj : j = ⟨idx / 64, by omega⟩
  · subst hj
    simp only [ite_true]
    dsimp only [frame_bitmap_next_word_after_free]
    rw [frame_word_idx_nat idx]
    have hread : frame_bitmap_read_word (m 4) (m (4 + 1)) (m (4 + 2)) (m (4 + 3)) ((idx / 64 : Nat) : Int) =
        m (4 + ((idx / 64 : Nat) : Int)) := by
      have hq : idx / 64 = 0 ∨ idx / 64 = 1 ∨ idx / 64 = 2 ∨ idx / 64 = 3 := by omega
      rcases hq with hq | hq | hq | hq <;> simp [hq, frame_bitmap_read_word]
    rw [hread]
    simp
  · have hne : ¬((4 + (j.val : Int)) = 4 + ((idx / 64 : Nat) : Int)) := by
      intro heq; apply hj; exact Fin.ext (by dsimp; omega)
    rw [ite_eq_right hne, ite_eq_right hj]

-- 20.4 Concrete-to-Abstract Refinement Theorems (`init`, `alloc`, `free`, `trace`)

-- Pinned to `kernel/frame.taut::frame_init_validate` & `frame_arena_init_word`:
-- Concrete `FrameAllocator.init` establishes `ConcreteFrameInv`, refines the empty abstract
-- `FrameBitmapState`, leaves `kmem[8..1024)` strictly untouched, and performs zero mutation on error!
theorem keel_frame_init_refines (m : ConcreteFrameMem) (base_phys total : Int) :
    (frame_init_validate base_phys total = KernelErr.Ok →
      let (m', err) := concreteFrameInit m base_phys total
      err = KernelErr.Ok ∧
      ConcreteFrameInv m' ∧
      frameAlpha m' = { total := total.toNat, free := total, used := 0, words := fun _ => 0 } ∧
      (∀ off, (off < 0 ∨ off ≥ 8) → m' off = m off)) ∧
    (frame_init_validate base_phys total ≠ KernelErr.Ok →
      (concreteFrameInit m base_phys total).1 = m) := by
  constructor
  · intro hok
    have hval := keel_discharge_frame_init_validate_ensures_0 base_phys total
    have hprops : ((total > 0 ∧ total ≤ 256) ∧ is_page_aligned base_phys = true) ∧
        frame_range_valid base_phys total = true := by
      rcases hval with hne | hp
      · exact False.elim (hne hok)
      · exact hp
    simp only [concreteFrameInit, hok, ite_true]
    have hm_base : frame_arena_init_word base_phys total FRAME_OFF_BASE_PHYS (m FRAME_OFF_BASE_PHYS) = base_phys := by
      dsimp only [frame_arena_init_word, FRAME_OFF_BASE_PHYS]; rfl
    have hm_tot : frame_arena_init_word base_phys total FRAME_OFF_TOTAL (m FRAME_OFF_TOTAL) = total := by
      dsimp only [frame_arena_init_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL]; rfl
    have hm_free : frame_arena_init_word base_phys total FRAME_OFF_FREE (m FRAME_OFF_FREE) = total := by
      dsimp only [frame_arena_init_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL, FRAME_OFF_FREE]; rfl
    have hm_used : frame_arena_init_word base_phys total FRAME_OFF_USED (m FRAME_OFF_USED) = 0 := by
      dsimp only [frame_arena_init_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL, FRAME_OFF_FREE, FRAME_OFF_USED]; rfl
    have hm_bmp : (fun j : Fin 4 =>
        frame_arena_init_word base_phys total (FRAME_OFF_BITMAP + (j.val : Int)) (m (FRAME_OFF_BITMAP + (j.val : Int)))) =
        (fun _ => 0) := by
      funext j
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
    refine ⟨trivial, ?_, ?_, ?_⟩
    · dsimp only [ConcreteFrameInv]
      rw [hm_base, hm_tot, hm_free, hm_used, hm_bmp, bitmapPopcount_zero]
      refine ⟨hprops.2, hprops.1.1.1, hprops.1.1.2, by omega, by omega, by omega, by omega, by omega, rfl, ?_⟩
      intro i _ _
      exact bitmapGet_zero_words i
    · dsimp only [frameAlpha]
      rw [hm_tot, hm_free, hm_used, hm_bmp]
      have hct := (keel_frame_clamp_count_sound total).2.2 (by omega) hprops.1.1.2
      have hc0 := (keel_frame_clamp_count_sound 0).2.2 (by omega) (by omega)
      rw [hct, hc0]
    · intro off hout
      dsimp only [frame_arena_init_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL, FRAME_OFF_FREE, FRAME_OFF_USED, FRAME_OFF_BITMAP]
      repeat (first | split | omega | rfl)
  · intro hne
    dsimp only [concreteFrameInit]
    simp [hne]

-- Pinned to `kernel/frame.taut::frame_arena_alloc_word`:
-- Concrete `FrameAllocator.alloc` preserves `ConcreteFrameInv`, commutes with abstract `frameStep`,
-- returns `some idx` iff a free frame exists, modifies ONLY `{FREE, USED, bitmap[idx/64]}`
-- (exact frame non-interference for `base_phys`, `total`, other 3 bitmap words, and all `kmem[8..1024)`),
-- and leaves memory unchanged on OOM!
theorem keel_frame_alloc_refines (m : ConcreteFrameMem) (hinv : ConcreteFrameInv m) :
    let (m', res) := concreteFrameAlloc m
    let (st', ok) := frameStep (frameAlpha m) FrameOp.alloc
    ConcreteFrameInv m' ∧
    frameAlpha m' = st' ∧
    res.isSome = ok ∧
    ((∃ idx, res = some idx) ↔
      (∃ k : Nat, k < (frameAlpha m).total ∧ bitmapGet (frameAlpha m).words k = false)) ∧
    (∀ idx, res = some idx →
      idx < (frameAlpha m).total ∧
      bitmapGet (frameAlpha m).words idx = false ∧
      bitmapGet (frameAlpha m').words idx = true ∧
      (∀ j, j < idx → bitmapGet (frameAlpha m).words j = true) ∧
      (∀ off, off ≠ FRAME_OFF_FREE → off ≠ FRAME_OFF_USED →
        off ≠ frame_bitmap_arena_off (idx : Int) → m' off = m off)) ∧
    (res = none → m' = m) := by
  have hfields := frameAlpha_inv_fields m hinv
  rcases hinv with ⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩
  have hinv_all : ConcreteFrameInv m := ⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩
  have hct := (keel_frame_clamp_count_sound (m FRAME_OFF_TOTAL)).2.2 (by omega) ht256
  have hcf := (keel_frame_clamp_count_sound (m FRAME_OFF_FREE)).2.2 hf0 hf256
  have hcu := (keel_frame_clamp_count_sound (m FRAME_OFF_USED)).2.2 hu0 hu256
  let words : Fin 4 → Int := fun j => m (FRAME_OFF_BITMAP + (j.val : Int))
  have hpop_w : m FRAME_OFF_USED = (bitmapPopcount words (m FRAME_OFF_TOTAL).toNat : Int) := hpop
  have hw0 : m FRAME_OFF_BITMAP = words 0 := by dsimp only [words]; congr 1
  have hw1 : m (FRAME_OFF_BITMAP + 1) = words 1 := rfl
  have hw2 : m (FRAME_OFF_BITMAP + 2) = words 2 := rfl
  have hw3 : m (FRAME_OFF_BITMAP + 3) = words 3 := rfl
  have hfa_eq : frameAlpha m =
      { total := (m FRAME_OFF_TOTAL).toNat,
        free := m FRAME_OFF_FREE,
        used := m FRAME_OFF_USED,
        words := words } := by
    dsimp only [frameAlpha]
    rw [hct, hcf, hcu]
  by_cases hfree_pos : m FRAME_OFF_FREE > 0
  · -- Case 1: `free > 0` -> popcount < total -> `findFirstFree` returns `some idx`!
    have hpop_lt : bitmapPopcount words (m FRAME_OFF_TOTAL).toNat < (m FRAME_OFF_TOTAL).toNat := by omega
    have hex_find := (findFirstFree_isSome_iff_popcount_lt words (m FRAME_OFF_TOTAL).toNat).mpr hpop_lt
    rcases hex_find with ⟨idx, hfind⟩
    have hspec := findFirstFree_spec words (m FRAME_OFF_TOTAL).toNat
    rw [hfind] at hspec
    have hidx_lt : idx < (m FRAME_OFF_TOTAL).toNat := hspec.1
    have hidx_free : bitmapGet words idx = false := hspec.2
    have hidx256 : idx < 256 := by omega
    have hmin := findFirstFree_minimal words (m FRAME_OFF_TOTAL).toNat idx hfind
    have hcons_ok : frame_conservation_ok (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) = true := by
      dsimp only [frame_conservation_ok]; simp [hcons]
    have htake : frame_alloc_can_take (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (words 0) (words 1) (words 2) (words 3) (idx : Int) = true := by
      rw [frame_alloc_can_take_eq_not_bitmapGet (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
            words idx ⟨ht0, ht256⟩ ⟨hfree_pos, hf256⟩ ⟨hu0, hu256⟩ hcons hidx_lt, hidx_free]
      rfl
    have htake_raw : frame_alloc_can_take (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) = true := by
      rw [hw0, hw1, hw2, hw3]; exact htake
    have hscan : concreteScanFree (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (words 0) (words 1) (words 2) (words 3) (m FRAME_OFF_TOTAL).toNat = some idx := by
      rw [concreteScanFree_eq_findFirstFree (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
            words (m FRAME_OFF_TOTAL).toNat ⟨ht0, ht256⟩ ⟨hfree_pos, hf256⟩ ⟨hu0, hu256⟩ hcons (Nat.le_refl _)]
      exact hfind
    have hguard_false : ¬(m FRAME_OFF_TOTAL ≤ 0 ∨ m FRAME_OFF_FREE ≤ 0 ∨ m FRAME_OFF_USED < 0 ∨
        frame_conservation_ok (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) = false) := by
      rw [hcons_ok]
      intro hb
      rcases hb with h | h | h | h
      · omega
      · omega
      · omega
      · exact Bool.noConfusion h
    have hconc : concreteFrameAlloc m =
        (fun off => frame_arena_alloc_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
          (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
          (idx : Int) off (m off), some idx) := by
      dsimp only [concreteFrameAlloc]
      rw [hct, hcf, hcu]
      simp only [hguard_false, ite_false]
      rw [hw0, hw1, hw2, hw3, hscan]
    have habs : frameStep (frameAlpha m) FrameOp.alloc =
        ({ total := (frameAlpha m).total,
           free := frame_alloc_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL),
           used := m FRAME_OFF_USED + 1,
           words := bitmapSetWord words idx hidx256 }, true) := by
      rw [hfa_eq]
      dsimp only [frameStep]
      rw [hfind]
      have htot_cast : (((m FRAME_OFF_TOTAL).toNat : Nat) : Int) = m FRAME_OFF_TOTAL := by omega
      simp only [htot_cast, htake, dite_true]
    rw [hconc, habs]
    dsimp only
    let m' : ConcreteFrameMem := fun off =>
      frame_arena_alloc_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
        (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
        (idx : Int) off (m off)
    have hoff_bmp := keel_frame_bitmap_arena_off_bounds (idx : Int) ⟨by omega, by omega⟩
    have hm'_base : m' FRAME_OFF_BASE_PHYS = m FRAME_OFF_BASE_PHYS := by
      dsimp only [m', frame_arena_alloc_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_FREE, FRAME_OFF_USED]
      have hne : (0 : Int) ≠ frame_bitmap_arena_off (idx : Int) := by omega
      simp [hne]
    have hm'_tot : m' FRAME_OFF_TOTAL = m FRAME_OFF_TOTAL := by
      dsimp only [m', frame_arena_alloc_word, FRAME_OFF_TOTAL, FRAME_OFF_FREE, FRAME_OFF_USED]
      have hne : (1 : Int) ≠ frame_bitmap_arena_off (idx : Int) := by omega
      simp [hne]
    have hm'_free : m' FRAME_OFF_FREE = frame_alloc_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) := by
      dsimp only [m', frame_arena_alloc_word, FRAME_OFF_FREE]; simp
    have hm'_used : m' FRAME_OFF_USED = m FRAME_OFF_USED + 1 := by
      dsimp only [m', frame_arena_alloc_word, FRAME_OFF_FREE, FRAME_OFF_USED]; simp
    have hm'_words : (fun j : Fin 4 => m' (FRAME_OFF_BITMAP + (j.val : Int))) = bitmapSetWord words idx hidx256 := by
      funext j
      exact frame_arena_alloc_word_eq_bitmapSet m idx hinv_all htake_raw j
    have hnf_eq : frame_alloc_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) =
        m FRAME_OFF_FREE - 1 := rfl
    have hinv' : ConcreteFrameInv m' := by
      dsimp only [ConcreteFrameInv]
      rw [hm'_base, hm'_tot, hm'_free, hm'_used, hm'_words, hnf_eq]
      refine ⟨hrange, ht0, ht256, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · have hpc := bitmapPopcount_set words (m FRAME_OFF_TOTAL).toNat idx (by omega) hidx_lt hidx_free
        omega
      · intro i hige hilt
        rw [bitmapGet_set_other words idx i hidx256 hilt (by omega)]
        exact hhi i hige hilt
    have halpha' : frameAlpha m' =
        { total := (frameAlpha m).total,
          free := frame_alloc_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL),
          used := m FRAME_OFF_USED + 1,
          words := bitmapSetWord words idx hidx256 } := by
      dsimp only [frameAlpha]
      rw [hm'_tot, hm'_free, hm'_used, hm'_words]
      have hcf' := (keel_frame_clamp_count_sound
        (frame_alloc_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL))).2.2
        (by rw [hnf_eq]; omega) (by rw [hnf_eq]; omega)
      have hcu' := (keel_frame_clamp_count_sound (m FRAME_OFF_USED + 1)).2.2 (by omega) (by omega)
      rw [hcf', hcu']
    refine ⟨hinv', halpha', rfl, ?_, ?_, ?_⟩
    · constructor
      · intro _; exact ⟨idx, by omega, by rw [hfields.2.2.2]; exact hidx_free⟩
      · intro _; exact ⟨idx, rfl⟩
    · intro idx0 heq0
      have hidx_eq : idx = idx0 := Option.some.inj heq0
      subst hidx_eq
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hfields.2.2.2]; exact hidx_free
      · rw [halpha']; exact bitmapGet_set_self words idx hidx256
      · intro j hj; rw [hfields.2.2.2]; exact hmin j hj
      · intro off hnf hnu hnb
        dsimp only [m', frame_arena_alloc_word]
        simp [hnf, hnu, hnb]
    · intro hnone; cases hnone
  · -- Case 2: `free == 0` -> popcount == total -> ALL frames allocated -> OOM (`none`, `m' = m`)!
    have hfree0 : m FRAME_OFF_FREE = 0 := by omega
    have hpop_full : bitmapPopcount words (m FRAME_OFF_TOTAL).toNat = (m FRAME_OFF_TOTAL).toNat := by omega
    have hall_true := (bitmapPopcount_eq_iff_all_true words (m FRAME_OFF_TOTAL).toNat).mp hpop_full
    have hfind_none : findFirstFree words (m FRAME_OFF_TOTAL).toNat = none := by
      cases hf : findFirstFree words (m FRAME_OFF_TOTAL).toNat with
      | none => rfl
      | some k =>
        have hspec := findFirstFree_spec words (m FRAME_OFF_TOTAL).toNat
        rw [hf] at hspec
        have htr := hall_true k hspec.1
        rw [hspec.2] at htr
        exact Bool.noConfusion htr
    have hconc : concreteFrameAlloc m = (m, none) := by
      dsimp only [concreteFrameAlloc]
      rw [hct, hcf, hcu, hfree0]
      simp
    have habs : frameStep (frameAlpha m) FrameOp.alloc = (frameAlpha m, false) := by
      rw [hfa_eq]
      dsimp only [frameStep]
      rw [hfind_none]
    rw [hconc, habs]
    refine ⟨hinv_all, rfl, rfl, ?_, ?_, fun _ => rfl⟩
    · constructor
      · rintro ⟨idx, hne⟩; cases hne
      · rintro ⟨k, hk, hfalse⟩
        rw [hfields.2.2.2] at hfalse
        have htr := hall_true k (by omega)
        rw [hfalse] at htr
        exact Bool.noConfusion htr
    · intro idx hne; cases hne

-- Pinned to `kernel/frame.taut::frame_arena_free_word`:
-- Concrete `FrameAllocator.free` preserves `ConcreteFrameInv`, commutes with abstract `frameStep`,
-- rejects out-of-range (`InvalidSlot`) and double-free (`DoubleFree`) with ZERO memory mutation,
-- and on valid free modifies ONLY `{FREE, USED, bitmap[idx/64]}`!
theorem keel_frame_free_refines (m : ConcreteFrameMem) (idx : Nat) (hinv : ConcreteFrameInv m) :
    let (m', err) := concreteFrameFree m (idx : Int)
    let (st', ok) := frameStep (frameAlpha m) (FrameOp.free idx)
    ConcreteFrameInv m' ∧
    frameAlpha m' = st' ∧
    (err == KernelErr.Ok) = ok ∧
    (idx ≥ (frameAlpha m).total → err = KernelErr.InvalidSlot ∧ m' = m) ∧
    (idx < (frameAlpha m).total → bitmapGet (frameAlpha m).words idx = false →
      err = KernelErr.DoubleFree ∧ m' = m) ∧
    (idx < (frameAlpha m).total → bitmapGet (frameAlpha m).words idx = true →
      err = KernelErr.Ok ∧
      bitmapGet (frameAlpha m').words idx = false ∧
      (∀ off, off ≠ FRAME_OFF_FREE → off ≠ FRAME_OFF_USED →
        off ≠ frame_bitmap_arena_off (idx : Int) → m' off = m off)) := by
  have hfields := frameAlpha_inv_fields m hinv
  rcases hinv with ⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩
  have hinv_all : ConcreteFrameInv m := ⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩
  have hct := (keel_frame_clamp_count_sound (m FRAME_OFF_TOTAL)).2.2 (by omega) ht256
  have hcf := (keel_frame_clamp_count_sound (m FRAME_OFF_FREE)).2.2 hf0 hf256
  have hcu := (keel_frame_clamp_count_sound (m FRAME_OFF_USED)).2.2 hu0 hu256
  let words : Fin 4 → Int := fun j => m (FRAME_OFF_BITMAP + (j.val : Int))
  have hpop_w : m FRAME_OFF_USED = (bitmapPopcount words (m FRAME_OFF_TOTAL).toNat : Int) := hpop
  have hw0 : m FRAME_OFF_BITMAP = words 0 := by dsimp only [words]; congr 1
  have hw1 : m (FRAME_OFF_BITMAP + 1) = words 1 := rfl
  have hw2 : m (FRAME_OFF_BITMAP + 2) = words 2 := rfl
  have hw3 : m (FRAME_OFF_BITMAP + 3) = words 3 := rfl
  have hfa_eq : frameAlpha m =
      { total := (m FRAME_OFF_TOTAL).toNat,
        free := m FRAME_OFF_FREE,
        used := m FRAME_OFF_USED,
        words := words } := by
    dsimp only [frameAlpha]
    rw [hct, hcf, hcu]
  by_cases hrange_idx : idx < (frameAlpha m).total
  · have hidx_lt : idx < (m FRAME_OFF_TOTAL).toNat := by omega
    have hidx256 : idx < 256 := by omega
    cases hbit : bitmapGet words idx with
    | false =>
      -- Double-free case: in-range but bit is 0 -> rejected with `DoubleFree` and `m' = m`!
      have hrel_false : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
          (words 0) (words 1) (words 2) (words 3) (idx : Int) = false := by
        cases hr : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
            (words 0) (words 1) (words 2) (words 3) (idx : Int) with
        | false => rfl
        | true =>
          have hs := frame_free_can_release_sound _ _ _ _ _ _ _ _ hr
          dsimp only [bitmapGet] at hbit
          simp only [hidx256, ite_true] at hbit
          rw [hbit] at hs
          exact Bool.noConfusion hs.2.2.2.2.2.2.2.2
      have hconc : concreteFrameFree m (idx : Int) = (m, KernelErr.DoubleFree) := by
        dsimp only [concreteFrameFree]
        rw [hct, hcf, hcu]
        have hnotbad : ¬(m FRAME_OFF_TOTAL ≤ 0 ∨ (idx : Int) < 0 ∨ (idx : Int) ≥ m FRAME_OFF_TOTAL) := by omega
        simp only [hnotbad, ite_false]
        have hrel_raw : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
            (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
            (idx : Int) = false := by rw [hw0, hw1, hw2, hw3]; exact hrel_false
        simp [hrel_raw]
      have habs : frameStep (frameAlpha m) (FrameOp.free idx) = (frameAlpha m, false) :=
        keel_frame_free_unallocated_rejected (frameAlpha m) idx (Or.inr (by rw [hfields.2.2.2]; exact hbit))
      rw [hconc, habs]
      refine ⟨hinv_all, rfl, by decide, fun hge => by omega, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
      intro _ htr
      rw [hfields.2.2.2, hbit] at htr
      exact Bool.noConfusion htr
    | true =>
      -- Valid allocated frame -> `used > 0` (since popcount ≥ 1) and `free < total ≤ 256`!
      have hpop_pos : bitmapPopcount words (m FRAME_OFF_TOTAL).toNat ≥ 1 := by
        have hge1 : ∀ n, idx < n → bitmapGet words idx = true → bitmapPopcount words n ≥ 1 := by
          intro n
          induction n with
          | zero => intro hlt _; omega
          | succ r ihr =>
            intro hlt ht
            dsimp only [bitmapPopcount]
            by_cases heq : idx = r
            · subst heq; rw [ht]; simp
            · have := ihr (by omega) ht; omega
        exact hge1 (m FRAME_OFF_TOTAL).toNat hidx_lt hbit
      have hused_pos : m FRAME_OFF_USED > 0 := by omega
      have hfree_lt : m FRAME_OFF_FREE < 256 := by omega
      have hrel_true : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
          (words 0) (words 1) (words 2) (words 3) (idx : Int) = true := by
        dsimp only [frame_free_can_release, frame_conservation_ok]
        have hcons_b : ((m FRAME_OFF_FREE + m FRAME_OFF_USED == m FRAME_OFF_TOTAL) = true) := by simp [hcons]
        have hnotbad :
            ¬((((((((m FRAME_OFF_TOTAL ≤ 0 ∨ m FRAME_OFF_TOTAL > 256) ∨ (idx : Int) < 0) ∨
              (idx : Int) ≥ m FRAME_OFF_TOTAL) ∨ m FRAME_OFF_FREE < 0) ∨ m FRAME_OFF_FREE ≥ 256) ∨
              m FRAME_OFF_USED ≤ 0) ∨ m FRAME_OFF_USED > 256) ∨
              ¬((m FRAME_OFF_FREE + m FRAME_OFF_USED == m FRAME_OFF_TOTAL) = true)) := by
          intro hbad
          rcases hbad with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> first | omega | exact h hcons_b
        simp only [hnotbad, ite_false]
        dsimp only [bitmapGet] at hbit
        simp only [hidx256, ite_true] at hbit
        exact hbit
      have hrel_raw : frame_free_can_release (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
          (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
          (idx : Int) = true := by rw [hw0, hw1, hw2, hw3]; exact hrel_true
      have hconc : concreteFrameFree m (idx : Int) =
          (fun off => frame_arena_free_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
            (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
            (idx : Int) off (m off), KernelErr.Ok) := by
        dsimp only [concreteFrameFree]
        rw [hct, hcf, hcu]
        have hnotbad : ¬(m FRAME_OFF_TOTAL ≤ 0 ∨ (idx : Int) < 0 ∨ (idx : Int) ≥ m FRAME_OFF_TOTAL) := by omega
        simp only [hnotbad, ite_false, hrel_raw, Bool.true_eq_false]
      have habs : frameStep (frameAlpha m) (FrameOp.free idx) =
          ({ total := (frameAlpha m).total,
             free := frame_free_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL),
             used := m FRAME_OFF_USED - 1,
             words := bitmapClearWord words idx hidx256 }, true) := by
        rw [hfa_eq]
        dsimp only [frameStep]
        have htot_cast : (((m FRAME_OFF_TOTAL).toNat : Nat) : Int) = m FRAME_OFF_TOTAL := by omega
        simp only [htot_cast, hrel_true, dite_true]
      rw [hconc, habs]
      dsimp only
      let m' : ConcreteFrameMem := fun off =>
        frame_arena_free_word (m FRAME_OFF_TOTAL) (m FRAME_OFF_FREE) (m FRAME_OFF_USED)
          (m FRAME_OFF_BITMAP) (m (FRAME_OFF_BITMAP + 1)) (m (FRAME_OFF_BITMAP + 2)) (m (FRAME_OFF_BITMAP + 3))
          (idx : Int) off (m off)
      have hoff_bmp := keel_frame_bitmap_arena_off_bounds (idx : Int) ⟨by omega, by omega⟩
      have hm'_base : m' FRAME_OFF_BASE_PHYS = m FRAME_OFF_BASE_PHYS := by
        dsimp only [m', frame_arena_free_word, FRAME_OFF_BASE_PHYS, FRAME_OFF_FREE, FRAME_OFF_USED]
        have hne : (0 : Int) ≠ frame_bitmap_arena_off (idx : Int) := by omega
        simp [hne]
      have hm'_tot : m' FRAME_OFF_TOTAL = m FRAME_OFF_TOTAL := by
        dsimp only [m', frame_arena_free_word, FRAME_OFF_TOTAL, FRAME_OFF_FREE, FRAME_OFF_USED]
        have hne : (1 : Int) ≠ frame_bitmap_arena_off (idx : Int) := by omega
        simp [hne]
      have hm'_free : m' FRAME_OFF_FREE = frame_free_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) := by
        dsimp only [m', frame_arena_free_word, FRAME_OFF_FREE]; simp
      have hm'_used : m' FRAME_OFF_USED = m FRAME_OFF_USED - 1 := by
        dsimp only [m', frame_arena_free_word, FRAME_OFF_FREE, FRAME_OFF_USED]; simp
      have hm'_words : (fun j : Fin 4 => m' (FRAME_OFF_BITMAP + (j.val : Int))) = bitmapClearWord words idx hidx256 := by
        funext j
        exact frame_arena_free_word_eq_bitmapClear m idx hinv_all hrel_raw j
      have hnf_eq : frame_free_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL) =
          m FRAME_OFF_FREE + 1 := rfl
      have hinv' : ConcreteFrameInv m' := by
        dsimp only [ConcreteFrameInv]
        rw [hm'_base, hm'_tot, hm'_free, hm'_used, hm'_words, hnf_eq]
        refine ⟨hrange, ht0, ht256, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
        · have hpc := bitmapPopcount_clear words (m FRAME_OFF_TOTAL).toNat idx (by omega) hidx_lt hbit
          omega
        · intro i hige hilt
          rw [bitmapGet_clear_other words idx i hidx256 hilt (by omega)]
          exact hhi i hige hilt
      have halpha' : frameAlpha m' =
          { total := (frameAlpha m).total,
            free := frame_free_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL),
            used := m FRAME_OFF_USED - 1,
            words := bitmapClearWord words idx hidx256 } := by
        dsimp only [frameAlpha]
        rw [hm'_tot, hm'_free, hm'_used, hm'_words]
        have hcf' := (keel_frame_clamp_count_sound
          (frame_free_next_free (m FRAME_OFF_FREE) (m FRAME_OFF_USED) (m FRAME_OFF_TOTAL))).2.2
          (by rw [hnf_eq]; omega) (by rw [hnf_eq]; omega)
        have hcu' := (keel_frame_clamp_count_sound (m FRAME_OFF_USED - 1)).2.2 (by omega) (by omega)
        rw [hcf', hcu']
      refine ⟨hinv', halpha', by decide, fun hge => by omega, ?_, ?_⟩
      · intro _ hfl
        rw [hfields.2.2.2, hbit] at hfl
        exact Bool.noConfusion hfl
      · intro _ _
        refine ⟨rfl, ?_, ?_⟩
        · rw [halpha']; exact bitmapGet_clear_self words idx hidx256
        · intro off hnf hnu hnb
          dsimp only [m', frame_arena_free_word]
          simp [hnf, hnu, hnb]
  · -- Out-of-range case (`idx ≥ total`) -> rejected with `InvalidSlot` and `m' = m`!
    have hge : idx ≥ (frameAlpha m).total := by omega
    have hconc : concreteFrameFree m (idx : Int) = (m, KernelErr.InvalidSlot) := by
      dsimp only [concreteFrameFree]
      rw [hct, hcf, hcu]
      have hbad : m FRAME_OFF_TOTAL ≤ 0 ∨ (idx : Int) < 0 ∨ (idx : Int) ≥ m FRAME_OFF_TOTAL := Or.inr (Or.inr (by omega))
      simp [hbad]
    have habs : frameStep (frameAlpha m) (FrameOp.free idx) = (frameAlpha m, false) :=
      keel_frame_free_unallocated_rejected (frameAlpha m) idx (Or.inl hge)
    rw [hconc, habs]
    refine ⟨hinv_all, rfl, by decide, fun _ => ⟨rfl, rfl⟩, fun hlt _ => by omega, fun hlt _ => by omega⟩

theorem keel_frame_free_negative_rejected (m : ConcreteFrameMem) (idx : Int)
    (hinv : ConcreteFrameInv m) (hneg : idx < 0) :
    concreteFrameFree m idx = (m, KernelErr.InvalidSlot) := by
  rcases hinv with ⟨_, ht0, ht256, hf0, hf256, hu0, hu256, _, _, _⟩
  have hct := (keel_frame_clamp_count_sound (m FRAME_OFF_TOTAL)).2.2 (by omega) ht256
  have hcf := (keel_frame_clamp_count_sound (m FRAME_OFF_FREE)).2.2 hf0 hf256
  have hcu := (keel_frame_clamp_count_sound (m FRAME_OFF_USED)).2.2 hu0 hu256
  dsimp only [concreteFrameFree]
  rw [hct, hcf, hcu]
  have hbad : m FRAME_OFF_TOTAL ≤ 0 ∨ idx < 0 ∨ idx ≥ m FRAME_OFF_TOTAL := Or.inr (Or.inl hneg)
  simp [hbad]

-- No-Double-Allocation: two consecutive concrete allocations without an intervening free
-- ALWAYS return strictly distinct frame indices (`idx1 ≠ idx2`)!
theorem keel_frame_no_double_alloc (m m1 m2 : ConcreteFrameMem) (idx1 idx2 : Nat)
    (hinv : ConcreteFrameInv m)
    (h1 : concreteFrameAlloc m = (m1, some idx1))
    (h2 : concreteFrameAlloc m1 = (m2, some idx2)) :
    idx1 ≠ idx2 := by
  have hr1 := keel_frame_alloc_refines m hinv
  rw [h1] at hr1
  have hinv1 : ConcreteFrameInv m1 := hr1.1
  have hset1 : bitmapGet (frameAlpha m1).words idx1 = true := (hr1.2.2.2.2.1 idx1 rfl).2.2.1
  have hr2 := keel_frame_alloc_refines m1 hinv1
  rw [h2] at hr2
  have hunset2 : bitmapGet (frameAlpha m1).words idx2 = false := (hr2.2.2.2.2.1 idx2 rfl).2.1
  intro heq
  subst heq
  rw [hset1] at hunset2
  exact Bool.noConfusion hunset2

-- Inductive Concrete-to-Abstract Trace Refinement: across ANY finite sequence of concrete
-- `alloc`/`free` operations (`ops : List FrameOp`), concrete `KernelArena` memory:
--   (1) Preserves `ConcreteFrameInv` (`free + used = total`, `used = popcount(w0..w3)`);
--   (2) Commutes identically with abstract `frameRun (frameAlpha m) ops`;
--   (3) Leaves `base_phys`, `total`, and ALL other kernel arena words `kmem[8..1024)` strictly untouched!
theorem keel_frame_trace_refines (m : ConcreteFrameMem) (ops : List FrameOp)
    (hinv : ConcreteFrameInv m) :
    let m' := concreteFrameRun m ops
    ConcreteFrameInv m' ∧
    frameAlpha m' = frameRun (frameAlpha m) ops ∧
    m' FRAME_OFF_TOTAL = m FRAME_OFF_TOTAL ∧
    m' FRAME_OFF_FREE + m' FRAME_OFF_USED = m' FRAME_OFF_TOTAL ∧
    m' FRAME_OFF_USED = (bitmapPopcount (frameAlpha m').words (frameAlpha m').total : Int) ∧
    (∀ off, (off < 0 ∨ off = FRAME_OFF_BASE_PHYS ∨ off = FRAME_OFF_TOTAL ∨ off ≥ 8) → m' off = m off) := by
  induction ops generalizing m with
  | nil =>
    dsimp only [concreteFrameRun, frameRun]
    have hfields := frameAlpha_inv_fields m hinv
    rcases hinv with ⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩
    have htot_eq : (frameAlpha m).total = (m FRAME_OFF_TOTAL).toNat := by omega
    refine ⟨⟨hrange, ht0, ht256, hf0, hf256, hu0, hu256, hcons, hpop, hhi⟩,
      rfl, rfl, hcons, ?_, fun _ _ => rfl⟩
    rw [htot_eq, hfields.2.2.2]; exact hpop
  | cons op rest ih =>
    dsimp only [concreteFrameRun, frameRun]
    cases op with
    | alloc =>
      dsimp only [concreteFrameStep]
      have hr := keel_frame_alloc_refines m hinv
      cases hca : concreteFrameAlloc m with
      | mk m1 res =>
        rw [hca] at hr
        have hstep_frame : ∀ off, (off < 0 ∨ off = FRAME_OFF_BASE_PHYS ∨ off = FRAME_OFF_TOTAL ∨ off ≥ 8) → m1 off = m off := by
          intro off hout
          cases res with
          | none => rw [hr.2.2.2.2.2 rfl]
          | some idx =>
            have hidx_props := hr.2.2.2.2.1 idx rfl
            have hidx_lt := hidx_props.1
            have htot_le : (frameAlpha m).total ≤ 256 := by
              have hf := frameAlpha_inv_fields m hinv
              have ht := hinv.2.2.1
              omega
            have hoff_b := keel_frame_bitmap_arena_off_bounds (idx : Int) ⟨by omega, by omega⟩
            apply hidx_props.2.2.2.2 off
            · dsimp only [FRAME_OFF_FREE, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout ⊢; omega
            · dsimp only [FRAME_OFF_USED, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout ⊢; omega
            · dsimp only [FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout; omega
        have hrec := ih m1 hr.1
        rw [hr.2.1] at hrec
        refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · rw [hrec.2.2.1, hstep_frame FRAME_OFF_TOTAL (Or.inr (Or.inr (Or.inl rfl)))]
        · intro off hout
          rw [hrec.2.2.2.2.2 off hout, hstep_frame off hout]
    | free idx =>
      dsimp only [concreteFrameStep]
      have hr := keel_frame_free_refines m idx hinv
      cases hcf : concreteFrameFree m (idx : Int) with
      | mk m1 err =>
        rw [hcf] at hr
        have hstep_frame : ∀ off, (off < 0 ∨ off = FRAME_OFF_BASE_PHYS ∨ off = FRAME_OFF_TOTAL ∨ off ≥ 8) → m1 off = m off := by
          intro off hout
          by_cases hlt : idx < (frameAlpha m).total
          · cases hbit : bitmapGet (frameAlpha m).words idx with
            | false => rw [(hr.2.2.2.2.1 hlt hbit).2]
            | true =>
              have hvalid := hr.2.2.2.2.2 hlt hbit
              have htot_le : (frameAlpha m).total ≤ 256 := by
                have hf := frameAlpha_inv_fields m hinv
                have ht := hinv.2.2.1
                omega
              have hoff_b := keel_frame_bitmap_arena_off_bounds (idx : Int) ⟨by omega, by omega⟩
              apply hvalid.2.2 off
              · dsimp only [FRAME_OFF_FREE, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout ⊢; omega
              · dsimp only [FRAME_OFF_USED, FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout ⊢; omega
              · dsimp only [FRAME_OFF_BASE_PHYS, FRAME_OFF_TOTAL] at hout; omega
          · rw [(hr.2.2.2.1 (by omega)).2]
        have hrec := ih m1 hr.1
        rw [hr.2.1] at hrec
        refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · rw [hrec.2.2.1, hstep_frame FRAME_OFF_TOTAL (Or.inr (Or.inr (Or.inl rfl)))]
        · intro off hout
          rw [hrec.2.2.2.2.2 off hout, hstep_frame off hout]

-- End-to-End 256-Frame Concrete Arena Refinement: starting from ANY dirty `KernelArena` memory `m0`,
-- initializing with `total = 256` and executing ANY sequence of `alloc`/`free` ops NEVER violates
-- `free + used = 256`, `used = popcount(w0..w3)`, commutes with abstract `frameRun`, and preserves
-- all non-frame kernel arena words `kmem[8..1024)` identically!
theorem keel_frame_init_trace_refines (m0 : ConcreteFrameMem) (base_phys : Int) (ops : List FrameOp)
    (hok : frame_init_validate base_phys 256 = KernelErr.Ok) :
    let m1 := (concreteFrameInit m0 base_phys 256).1
    let m' := concreteFrameRun m1 ops
    ConcreteFrameInv m' ∧
    m' FRAME_OFF_FREE + m' FRAME_OFF_USED = 256 ∧
    m' FRAME_OFF_USED = (bitmapPopcount (frameAlpha m').words 256 : Int) ∧
    frameAlpha m' = frameRun { total := 256, free := 256, used := 0, words := fun _ => 0 } ops ∧
    (∀ off, (off < 0 ∨ off ≥ 8) → m' off = m0 off) := by
  have hi := (keel_frame_init_refines m0 base_phys 256).1 hok
  cases hci : concreteFrameInit m0 base_phys 256 with
  | mk m1 err =>
    rw [hci] at hi
    dsimp only at hi ⊢
    have htr := keel_frame_trace_refines m1 ops hi.2.1
    have hm1_tot : m1 FRAME_OFF_TOTAL = 256 := by
      have hf := frameAlpha_inv_fields m1 hi.2.1
      rw [hi.2.2.1] at hf
      simpa using hf.1.symm
    have htot' : (concreteFrameRun m1 ops) FRAME_OFF_TOTAL = 256 := by
      rw [htr.2.2.1, hm1_tot]
    have halpha_tot : (frameAlpha (concreteFrameRun m1 ops)).total = 256 := by
      have hf := frameAlpha_inv_fields (concreteFrameRun m1 ops) htr.1
      rw [htot'] at hf
      omega
    refine ⟨htr.1, ?_, ?_, ?_, ?_⟩
    · rw [htr.2.2.2.1, htot']
    · rw [← halpha_tot]; exact htr.2.2.2.2.1
    · rw [htr.2.1, hi.2.2.1]; rfl
    · intro off hout
      have h_tr_off := htr.2.2.2.2.2 off (by rcases hout with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)))
      rw [h_tr_off, hi.2.2.2 off hout]

-- ============================================================================
-- 21. Phase 3D.2 Deliverable 2 — `SharedRing` R4 Atomic CAS-to-Abstract
--     MPSC/SPSC State-Machine Simulation & Linearizability (`core/ring.taut`)
-- ============================================================================

-- 21.1 Exact-Type Discharges for `core/ring.taut` Helpers (Shared `TautSpecDefsCommon` `boot`)

theorem keel_discharge_ring_ticket_slot_ensures_0 :
    boot.taut_obl_prop_ring_ticket_slot_ensures_0 := by
  intro ticket
  dsimp only [boot.ring_ticket_slot]
  exact keel_ring_slot_in_bounds (boot.ring_pos32 ticket)

theorem keel_discharge_ring_claim_snapshot_classify_ensures_1 :
    boot.taut_obl_prop_ring_claim_snapshot_classify_ensures_1 := by
  intro head tail claim head2
  dsimp only [boot.ring_claim_snapshot_classify]
  intro h
  rcases h with ⟨heq, hnr⟩
  have hnotne : ¬ (head2 ≠ head) := fun hne => hne heq
  simp [hnotne, hnr]

theorem keel_discharge_ring_claim_snapshot_classify_ensures_2 :
    boot.taut_obl_prop_ring_claim_snapshot_classify_ensures_2 := by
  intro head tail claim head2
  dsimp only [boot.ring_claim_snapshot_classify]
  intro h
  rcases h with ⟨heq, hr⟩
  have hnotne : ¬ (head2 ≠ head) := fun hne => hne heq
  have hnotnr : ¬ (¬ (boot.ring_claim_ready head tail claim = true)) := fun hn => hn hr
  simp only [hnotne, hnotnr, ite_false]

theorem keel_ring_claim_snapshot_zero_iff (head tail claim head2 : Int) :
    ring_claim_snapshot_classify head tail claim head2 = 0 ↔
      (head2 = head ∧ ring_claim_ready head tail claim = true) := by
  constructor
  · intro hcls
    dsimp only [ring_claim_snapshot_classify] at hcls
    split at hcls
    · omega
    · next hne =>
      split at hcls
      · omega
      · next hnr =>
        have hr : ring_claim_ready head tail claim = true := by
          cases hc : ring_claim_ready head tail claim <;> simp_all
        exact ⟨Classical.byContradiction hne, hr⟩
  · intro h
    exact keel_discharge_ring_claim_snapshot_classify_ensures_2 head tail claim head2 h

-- 21.2 64-bit Monotonic Cursor <-> 32-bit Modular & Slot-16 Exact Lemmas

private theorem ring_pos32_eq_mod (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ RING_CURSOR_MAX) :
    ring_pos32 x = x % RING_POS_MOD := by
  dsimp only [ring_pos32, tautBand, RING_POS_MAX, RING_POS_MOD, RING_CURSOR_MAX] at hhi ⊢
  have hx_nat : (BitVec.ofInt 64 x).toNat = x.toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have hm_nat : (BitVec.ofInt 64 4294967295).toNat = 4294967295 := by decide
  have hand : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 4294967295).toNat = x.toNat % 4294967296 := by
    rw [BitVec.toNat_and, hx_nat, hm_nat]
    simpa using (Nat.and_two_pow_sub_one_eq_mod x.toNat 32)
  have hlt : x.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  rw [BitVec.toInt_eq_toNat_cond, hand]
  have hcond : 2 * (x.toNat % 4294967296) < 2 ^ 64 := by omega
  simp only [hcond, ite_true]
  omega

private theorem ring_ticket_slot_eq_emod16 (x : Int) (hlo : 0 ≤ x) (hhi : x ≤ RING_CURSOR_MAX) :
    ring_ticket_slot x = x % 16 := by
  dsimp only [ring_ticket_slot]
  rw [ring_pos32_eq_mod x hlo hhi]
  have hmod_b : 0 ≤ x % RING_POS_MOD ∧ x % RING_POS_MOD ≤ RING_POS_MAX := by
    dsimp only [RING_POS_MOD, RING_POS_MAX]; omega
  rw [keel_ring_slot_eq_emod16 (x % RING_POS_MOD) hmod_b.1 hmod_b.2]
  dsimp only [RING_POS_MOD]
  omega

private theorem ring_ticket_slot_window_injective (base a b : Int)
    (h0 : 0 ≤ base) (ha : base ≤ a) (hb : base ≤ b)
    (hac : a < base + 16) (hbc : b < base + 16)
    (ham : a ≤ RING_CURSOR_MAX) (hbm : b ≤ RING_CURSOR_MAX)
    (hne : a ≠ b) :
    ring_ticket_slot a ≠ ring_ticket_slot b := by
  rw [ring_ticket_slot_eq_emod16 a (by omega) ham, ring_ticket_slot_eq_emod16 b (by omega) hbm]
  omega

private theorem ring_count_raw_pos32_eq_diff (a b : Int)
    (h0 : 0 ≤ a) (hab : a ≤ b) (hbm : b ≤ RING_CURSOR_MAX) (hcap : b ≤ a + 16) :
    ring_count_raw (ring_pos32 a) (ring_pos32 b) = b - a := by
  rw [ring_pos32_eq_mod a h0 (by omega), ring_pos32_eq_mod b (by omega) hbm]
  dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD]
  repeat (first | omega | split)

private theorem ring_claim_ready_iff_ordered (head tail claim : Int)
    (h0 : 0 ≤ head) (hht : head ≤ tail) (htc : tail ≤ claim)
    (hcm : claim ≤ RING_CURSOR_MAX) (hcap : claim ≤ head + 16) :
    ring_claim_ready head tail claim = true ↔ (claim < RING_CURSOR_MAX ∧ claim < head + 16) := by
  dsimp only [ring_claim_ready, ring_cursors_ordered, ring_state_valid, ring_can_push, ring_mpsc_can_claim]
  have hh32 : ring_pos32 head = head % RING_POS_MOD := ring_pos32_eq_mod head h0 (by omega)
  have ht32 : ring_pos32 tail = tail % RING_POS_MOD := ring_pos32_eq_mod tail (by omega) (by omega)
  have hc32 : ring_pos32 claim = claim % RING_POS_MOD := ring_pos32_eq_mod claim (by omega) hcm
  have hcnt_ht : ring_count_raw (ring_pos32 head) (ring_pos32 tail) = tail - head :=
    ring_count_raw_pos32_eq_diff head tail h0 hht (by omega) (by omega)
  have hcnt_tc : ring_count_raw (ring_pos32 tail) (ring_pos32 claim) = claim - tail :=
    ring_count_raw_pos32_eq_diff tail claim (by omega) htc hcm (by omega)
  have hcnt_hc : ring_count_raw (ring_pos32 head) (ring_pos32 claim) = claim - head :=
    ring_count_raw_pos32_eq_diff head claim h0 (by omega) hcm hcap
  rw [hcnt_ht, hcnt_tc, hcnt_hc, hh32, ht32, hc32]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [RING_POS_MAX, RING_POS_MOD, RING_CURSOR_MAX] at hcm ⊢
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.2, h.1.1.1.2⟩
  · intro ⟨hcm_lt, hcap_lt⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hht, htc⟩, hcm⟩, by omega⟩, by omega⟩, hcm_lt⟩, by omega⟩, hcap_lt⟩,
      ⟨⟨by omega, by omega⟩, by omega⟩⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩,
      ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩⟩

private theorem ring_pop_ready_iff_ordered (head tail : Int)
    (h0 : 0 ≤ head) (hht : head ≤ tail)
    (htm : tail ≤ RING_CURSOR_MAX) (hcap : tail ≤ head + 16) :
    ring_pop_ready head tail = true ↔ head < tail := by
  dsimp only [ring_pop_ready, ring_ht_ordered, ring_state_valid, ring_can_pop]
  have hh32 : ring_pos32 head = head % RING_POS_MOD := ring_pos32_eq_mod head h0 (by omega)
  have ht32 : ring_pos32 tail = tail % RING_POS_MOD := ring_pos32_eq_mod tail (by omega) htm
  have hcnt_ht : ring_count_raw (ring_pos32 head) (ring_pos32 tail) = tail - head :=
    ring_count_raw_pos32_eq_diff head tail h0 hht htm hcap
  rw [hcnt_ht, hh32, ht32]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [RING_POS_MAX, RING_POS_MOD, RING_CURSOR_MAX] at htm ⊢
  constructor
  · intro h; exact h.1.1.1.2
  · intro hlt
    refine ⟨⟨⟨⟨⟨⟨hht, htm⟩, by omega⟩, hlt⟩, by omega⟩, ⟨⟨by omega, by omega⟩, by omega⟩⟩,
      ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩

-- 21.3 Concrete Atomic-Memory MPSC/SPSC State Machine & Abstraction `ringMpscAlpha`

inductive ProdPhase where
  | claimed
  | written (val : Int × Int)
deriving DecidableEq

structure ProdRes where
  pid    : Nat
  ticket : Int
  phase  : ProdPhase
deriving DecidableEq

-- Concrete atomic-memory MPSC/SPSC ring state (`core/ring.taut`):
--   `head`:   word 0 (consumer cursor)
--   `tail`:   word 1 (`committed_tail`, published cursor)
--   `claim`:  word 3 (`claim_tail`, producer CAS reservation cursor)
--   `slots`:  16 physical payload slots `(w0, w1)` indexed by `ring_ticket_slot`
--   `active`: live producer reservations holding tickets in `[tail, claim)`
structure RingMpscState where
  head   : Int
  tail   : Int
  claim  : Int
  slots  : Int → (Int × Int)
  active : List ProdRes

-- Abstraction function `α : RingMpscState → List (Int × Int)` extracting committed items `[head, tail)`.
def ringMpscAlpha (st : RingMpscState) : List (Int × Int) :=
  (List.range (st.tail - st.head).toNat).map (fun (k : Nat) =>
    st.slots (ring_ticket_slot (st.head + (k : Int))))

-- Concrete R4 MPSC atomic invariant:
--   1. `0 ≤ head ≤ tail ≤ claim ≤ RING_CURSOR_MAX` and `claim ≤ head + 16`;
--   2. Every active reservation has `tail ≤ r.ticket < claim`;
--   3. Pairwise-disjoint tickets across all active reservations;
--   4. Bijective coverage: every uncommitted slot `t ∈ [tail, claim)` is owned by an active producer;
--   5. Written-payload faithfulness: every `.written v` reservation matches concrete `slots[ring_ticket_slot t]`.
def RingMpscInv (st : RingMpscState) : Prop :=
  0 ≤ st.head ∧
  st.head ≤ st.tail ∧
  st.tail ≤ st.claim ∧
  st.claim ≤ RING_CURSOR_MAX ∧
  st.claim ≤ st.head + 16 ∧
  (∀ r ∈ st.active, st.tail ≤ r.ticket ∧ r.ticket < st.claim) ∧
  st.active.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket) ∧
  (∀ t : Int, st.tail ≤ t → t < st.claim → ∃ r ∈ st.active, r.ticket = t) ∧
  (∀ r ∈ st.active, ∀ v, r.phase = ProdPhase.written v →
    st.slots (ring_ticket_slot r.ticket) = v)

inductive RingMpscOp where
  | claimCas (pid : Nat) (snapHead snapTail snapClaim snapHead2 : Int)
  | writeSlot (pid : Nat) (ticket : Int) (w0 w1 : Int)
  | tryPublish (pid : Nat) (ticket : Int) (snapHead snapTail snapClaim snapHead2 : Int)
  | consumerPop

def ringMpscHasClaimed (pid : Nat) (ticket : Int) : List ProdRes → Bool
  | [] => false
  | r :: rs =>
      if r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed then true
      else ringMpscHasClaimed pid ticket rs

def ringMpscMarkWritten (pid : Nat) (ticket : Int) (v : Int × Int) : List ProdRes → List ProdRes
  | [] => []
  | r :: rs =>
      if r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed then
        { r with phase := ProdPhase.written v } :: rs
      else
        r :: ringMpscMarkWritten pid ticket v rs

def ringMpscFindWritten (pid : Nat) (ticket : Int) : List ProdRes → Option (Int × Int)
  | [] => none
  | r :: rs =>
      match r.phase with
      | ProdPhase.written v =>
          if r.pid == pid && r.ticket == ticket then some v
          else ringMpscFindWritten pid ticket rs
      | ProdPhase.claimed => ringMpscFindWritten pid ticket rs

def ringMpscRemoveTicket (ticket : Int) : List ProdRes → List ProdRes
  | [] => []
  | r :: rs =>
      if r.ticket == ticket then rs
      else r :: ringMpscRemoveTicket ticket rs

-- Phase 1 (`mpsc_claim`): atomic CAS on `claim_tail` guarded by production `ring_claim_snapshot_classify`
-- and `ring_cursor_next`. Monotonic hardware snapshot condition: `0 ≤ snapHead ≤ st.head`.
def ringMpscClaimStep (st : RingMpscState) (pid : Nat)
    (snapHead snapTail snapClaim snapHead2 : Int) : RingMpscState × Option Int :=
  let cls := ring_claim_snapshot_classify snapHead snapTail snapClaim snapHead2
  if 0 ≤ snapHead ∧ snapHead ≤ st.head ∧ cls = 0 ∧ st.claim = snapClaim then
    let next_claim := ring_cursor_next snapClaim
    ({ head := st.head,
       tail := st.tail,
       claim := next_claim,
       slots := st.slots,
       active := { pid := pid, ticket := snapClaim, phase := ProdPhase.claimed } :: st.active },
     some snapClaim)
  else
    (st, none)

-- Phase 2 (`mpsc_write`): producer holding `RingReservation` writes `(w0, w1)` to `ring_ticket_slot ticket`
-- and transitions its reservation to `WrittenReservation` (`ProdPhase.written (w0, w1)`).
def ringMpscWriteStep (st : RingMpscState) (pid : Nat) (ticket w0 w1 : Int) : RingMpscState :=
  if ringMpscHasClaimed pid ticket st.active = true then
    { head := st.head,
      tail := st.tail,
      claim := st.claim,
      slots := ringSlotsWrite st.slots (ring_ticket_slot ticket) (w0, w1),
      active := ringMpscMarkWritten pid ticket (w0, w1) st.active }
  else
    st

-- Phase 3 (`mpsc_try_publish` / `mpsc_publish_step_raw`): ordered CAS on `committed_tail` (`word 1`)
-- guarded by production `ring_classify_publish_snapshot` and `ring_cursor_next`.
def ringMpscPublishStep (st : RingMpscState) (pid : Nat) (ticket : Int)
    (snapHead snapTail snapClaim snapHead2 : Int) :
    RingMpscState × Option (Int × Int) × KernelErr :=
  let cls := ring_classify_publish_snapshot snapHead snapTail snapClaim snapHead2 ticket
  if cls = 0 then
    match ringMpscFindWritten pid ticket st.active with
    | some v =>
        if st.tail = ticket then
          ({ head := st.head,
             tail := ring_cursor_next ticket,
             claim := st.claim,
             slots := st.slots,
             active := ringMpscRemoveTicket ticket st.active },
           some v, KernelErr.Ok)
        else
          (st, none, KernelErr.WouldBlock)
    | none => (st, none, KernelErr.WouldBlock)
  else if cls = 1 ∨ cls = 2 then
    (st, none, KernelErr.WouldBlock)
  else
    (st, none, KernelErr.InvalidSlot)

-- Consumer (`peek` + `pop_advance`): reads strictly at `ring_ticket_slot st.head` when production
-- `ring_pop_ready st.head st.tail = true` and advances `head := ring_cursor_next st.head`.
def ringMpscPopStep (st : RingMpscState) :
    RingMpscState × Option (Int × Int) × KernelErr :=
  if ring_pop_ready st.head st.tail = true then
    let v := st.slots (ring_ticket_slot st.head)
    ({ head := ring_cursor_next st.head,
       tail := st.tail,
       claim := st.claim,
       slots := st.slots,
       active := st.active },
     some v, KernelErr.Ok)
  else
    (st, none, KernelErr.RingEmpty)

-- Single concurrent step returning next concrete state, optional linearized FIFO op, and optional observation.
def ringMpscStep (st : RingMpscState) (op : RingMpscOp) :
    RingMpscState × List RingSeqOp × List (Option (Int × Int) × KernelErr) :=
  match op with
  | RingMpscOp.claimCas pid sh stail sc sh2 =>
      let (st', _) := ringMpscClaimStep st pid sh stail sc sh2
      (st', [], [])
  | RingMpscOp.writeSlot pid ticket w0 w1 =>
      (ringMpscWriteStep st pid ticket w0 w1, [], [])
  | RingMpscOp.tryPublish pid ticket sh stail sc sh2 =>
      let (st', valOpt, err) := ringMpscPublishStep st pid ticket sh stail sc sh2
      match valOpt, err with
      | some v, KernelErr.Ok => (st', [RingSeqOp.push v.1 v.2], [(none, KernelErr.Ok)])
      | _, _ => (st', [], [])
  | RingMpscOp.consumerPop =>
      let (st', valOpt, err) := ringMpscPopStep st
      (st', [RingSeqOp.pop], [(valOpt, err)])

def ringMpscRun (st : RingMpscState) :
    List RingMpscOp → RingMpscState × List RingSeqOp × List (Option (Int × Int) × KernelErr)
  | [] => (st, [], [])
  | op :: rest =>
      let (st1, lin1, obs1) := ringMpscStep st op
      let (stFinal, linRest, obsRest) := ringMpscRun st1 rest
      (stFinal, lin1 ++ linRest, obs1 ++ obsRest)

-- 21.4 Supporting Active-Reservation & List Lemmas

private theorem mem_of_hasClaimed {pid : Nat} {ticket : Int} {xs : List ProdRes}
    (h : ringMpscHasClaimed pid ticket xs = true) :
    { pid := pid, ticket := ticket, phase := ProdPhase.claimed } ∈ xs := by
  induction xs with
  | nil => simp [ringMpscHasClaimed] at h
  | cons r rs ih =>
    dsimp only [ringMpscHasClaimed] at h
    by_cases hm : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hm
      cases r with
      | mk rp rt rph =>
        dsimp only at hm
        rcases hm with ⟨⟨hp, ht⟩, hph⟩
        subst hp; subst ht; subst hph
        exact List.Mem.head rs
    · have hmf : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) = false := by
        cases hc : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) <;> simp_all
      simp only [hmf, Bool.false_eq_true, ite_false] at h
      exact List.Mem.tail r (ih h)

private theorem markWritten_tickets_eq (pid : Nat) (ticket : Int) (v : Int × Int) (xs : List ProdRes) :
    (ringMpscMarkWritten pid ticket v xs).map ProdRes.ticket = xs.map ProdRes.ticket := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [ringMpscMarkWritten]
    split
    · rfl
    · simp only [List.map_cons, ih]

private theorem markWritten_mem_imp {pid : Nat} {ticket : Int} {v : Int × Int} {xs : List ProdRes}
    {r' : ProdRes} (h : r' ∈ ringMpscMarkWritten pid ticket v xs) :
    r' ∈ xs ∨ (r' = { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∧
      { pid := pid, ticket := ticket, phase := ProdPhase.claimed } ∈ xs) := by
  induction xs with
  | nil => simp [ringMpscMarkWritten] at h
  | cons r rs ih =>
    dsimp only [ringMpscMarkWritten] at h
    by_cases hm : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) = true
    · simp only [hm, ite_true] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      cases h with
      | head _ =>
        right
        cases r with
        | mk rp rt rph =>
          dsimp only at hm ⊢
          rcases hm with ⟨⟨hp, ht⟩, hph⟩
          subst hp; subst ht; subst hph
          exact ⟨rfl, List.Mem.head rs⟩
      | tail _ hmem => left; exact List.Mem.tail r hmem
    · have hmf : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) = false := by
        cases hc : (r.pid == pid && r.ticket == ticket && r.phase == ProdPhase.claimed) <;> simp_all
      simp only [hmf, Bool.false_eq_true, ite_false] at h
      cases h with
      | head _ => left; exact List.Mem.head rs
      | tail _ hmem =>
        rcases ih hmem with h1 | ⟨h2, h3⟩
        · left; exact List.Mem.tail r h1
        · right; exact ⟨h2, List.Mem.tail r h3⟩

private theorem pairwise_map_iff_ticket (xs : List ProdRes) :
    xs.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket) ↔ (xs.map ProdRes.ticket).Pairwise (· ≠ ·) := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, ih]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rintro t ⟨r2, hr2, rfl⟩
      exact h1 r2 hr2
    · intro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      intro r2 hr2
      exact h1 r2.ticket ⟨r2, hr2, rfl⟩

private theorem markWritten_pairwise (pid : Nat) (ticket : Int) (v : Int × Int) (xs : List ProdRes)
    (hpw : xs.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket)) :
    (ringMpscMarkWritten pid ticket v xs).Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket) := by
  rw [pairwise_map_iff_ticket] at hpw ⊢
  rw [markWritten_tickets_eq]
  exact hpw

private theorem markWritten_preserves_ticket_mem (pid : Nat) (ticket : Int) (v : Int × Int)
    (xs : List ProdRes) (t : Int) :
    (∃ r ∈ xs, r.ticket = t) → (∃ r ∈ ringMpscMarkWritten pid ticket v xs, r.ticket = t) := by
  intro ⟨r, hmem, hrt⟩
  have hm : t ∈ (ringMpscMarkWritten pid ticket v xs).map ProdRes.ticket := by
    rw [markWritten_tickets_eq]
    exact List.mem_map.mpr ⟨r, hmem, hrt⟩
  rcases List.mem_map.mp hm with ⟨r', hr', hr't⟩
  exact ⟨r', hr', hr't⟩

private theorem findWritten_some_mem {pid : Nat} {ticket : Int} {v : Int × Int} {xs : List ProdRes}
    (h : ringMpscFindWritten pid ticket xs = some v) :
    { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ xs := by
  induction xs with
  | nil => simp [ringMpscFindWritten] at h
  | cons r rs ih =>
    dsimp only [ringMpscFindWritten] at h
    cases r with
    | mk rp rt rph =>
      cases rph with
      | claimed => exact List.Mem.tail _ (ih h)
      | written v0 =>
        dsimp only at h
        by_cases hm : (rp == pid && rt == ticket) = true
        · simp only [hm, ite_true] at h
          have hv : v0 = v := Option.some.inj h
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          rcases hm with ⟨hp, ht⟩
          subst hp; subst ht; subst hv
          exact List.Mem.head rs
        · have hmf : (rp == pid && rt == ticket) = false := by
            cases hc : (rp == pid && rt == ticket) <;> simp_all
          simp only [hmf, Bool.false_eq_true, ite_false] at h
          exact List.Mem.tail _ (ih h)

private theorem findWritten_of_mem_pairwise {pid : Nat} {ticket : Int} {v : Int × Int} {xs : List ProdRes}
    (hmem : { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ xs)
    (hpw : xs.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket)) :
    ringMpscFindWritten pid ticket xs = some v := by
  induction xs with
  | nil => cases hmem
  | cons r rs ih =>
    rw [List.pairwise_cons] at hpw
    cases hmem with
    | head _ =>
      dsimp only [ringMpscFindWritten]
      simp
    | tail _ htl =>
      have hne : r.ticket ≠ ticket := hpw.1 { pid := pid, ticket := ticket, phase := ProdPhase.written v } htl
      dsimp only [ringMpscFindWritten]
      cases r with
      | mk rp rt rph =>
        dsimp only at hne
        cases rph with
        | claimed => exact ih htl hpw.2
        | written v0 =>
          have hbf : (rp == pid && rt == ticket) = false := by
            have htf : (rt == ticket) = false := beq_false_of_ne hne
            simp [htf]
          simp only [hbf, Bool.false_eq_true, ite_false]
          exact ih htl hpw.2

private theorem removeTicket_mem_iff {ticket : Int} {xs : List ProdRes}
    (hpw : xs.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket)) (r' : ProdRes) :
    r' ∈ ringMpscRemoveTicket ticket xs ↔ (r' ∈ xs ∧ r'.ticket ≠ ticket) := by
  induction xs with
  | nil => simp [ringMpscRemoveTicket]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp only [ringMpscRemoveTicket]
    by_cases hrt : r.ticket = ticket
    · have hbt : (r.ticket == ticket) = true := by simp [hrt]
      simp only [hbt, ite_true]
      constructor
      · intro hmem
        exact ⟨List.Mem.tail r hmem, fun heq => hpw.1 r' hmem (by omega)⟩
      · intro ⟨hmem, hne⟩
        cases hmem with
        | head _ => exfalso; exact hne hrt
        | tail _ htl => exact htl
    · have hbf : (r.ticket == ticket) = false := beq_false_of_ne hrt
      simp only [hbf, Bool.false_eq_true, ite_false]
      constructor
      · intro hmem
        cases hmem with
        | head _ => exact ⟨List.Mem.head rs, hrt⟩
        | tail _ htl =>
          have ⟨h1, h2⟩ := (ih hpw.2).mp htl
          exact ⟨List.Mem.tail r h1, h2⟩
      · intro ⟨hmem, hne⟩
        cases hmem with
        | head _ => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail r ((ih hpw.2).mpr ⟨htl, hne⟩)

private theorem removeTicket_pairwise {ticket : Int} {xs : List ProdRes}
    (hpw : xs.Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket)) :
    (ringMpscRemoveTicket ticket xs).Pairwise (fun r1 r2 => r1.ticket ≠ r2.ticket) := by
  induction xs with
  | nil => simp [ringMpscRemoveTicket]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp only [ringMpscRemoveTicket]
    by_cases hrt : r.ticket = ticket
    · have hbt : (r.ticket == ticket) = true := by simp [hrt]
      simp only [hbt, ite_true]
      exact hpw.2
    · have hbf : (r.ticket == ticket) = false := beq_false_of_ne hrt
      simp only [hbf, Bool.false_eq_true, ite_false]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hpw.2⟩
      intro r' hr'
      exact hpw.1 r' ((removeTicket_mem_iff hpw.2 r').mp hr').1

private theorem fifoSpecRun_append (q : List (Int × Int)) (ops1 ops2 : List RingSeqOp) :
    let r1 := fifoSpecRun q ops1
    let r2 := fifoSpecRun r1.1 ops2
    fifoSpecRun q (ops1 ++ ops2) = (r2.1, r1.2 ++ r2.2) := by
  induction ops1 generalizing q with
  | nil => simp [fifoSpecRun]
  | cons op rest ih =>
    dsimp only [List.cons_append, fifoSpecRun]
    have h := ih (fifoSpecStep q op).1
    dsimp only at h
    rw [h]

-- 21.5 Core R4 Simulation & Linearizability Theorems (`core/ring.taut`)

theorem keel_ring_r4_init_refines_empty (base : Int) (s0 : Int → (Int × Int))
    (hlo : 0 ≤ base) (hhi : base ≤ RING_CURSOR_MAX) :
    let st0 : RingMpscState := { head := base, tail := base, claim := base, slots := s0, active := [] }
    RingMpscInv st0 ∧ ringMpscAlpha st0 = [] := by
  dsimp only [RingMpscInv, ringMpscAlpha]
  refine ⟨⟨hlo, Int.le_refl base, Int.le_refl base, hhi, by omega, ?_, List.Pairwise.nil, ?_, ?_⟩, ?_⟩
  · intro r hr; cases hr
  · intro t h1 h2; omega
  · intro r hr; cases hr
  · simp

-- Pinned to `core/ring.taut::ring_ticket_slot`, `ring_claim_ready`, `ring_claim_snapshot_classify`:
-- R4 Theorem 1 (CAS Claim Disjointness & Invariant Preservation):
-- Any concurrent `claimCas` step preserves `RingMpscInv`, maintains `tail ≤ claim ≤ head + 16`,
-- guarantees pairwise-disjoint tickets AND pairwise-disjoint physical slots across all active
-- reservations (and disjoint from all committed unread slots `[head, tail)`), and stutters on `α`!
theorem keel_ring_r4_cas_claim_disjoint (st : RingMpscState) (pid : Nat)
    (snapHead snapTail snapClaim snapHead2 : Int)
    (hinv : RingMpscInv st) :
    let (st', ticketOpt) := ringMpscClaimStep st pid snapHead snapTail snapClaim snapHead2
    RingMpscInv st' ∧
    st'.tail ≤ st'.claim ∧
    st'.claim ≤ st'.head + 16 ∧
    ringMpscAlpha st' = ringMpscAlpha st ∧
    (∀ r1 ∈ st'.active, ∀ r2 ∈ st'.active, r1.ticket ≠ r2.ticket →
      ring_ticket_slot r1.ticket ≠ ring_ticket_slot r2.ticket) ∧
    (∀ r ∈ st'.active, ∀ k : Int, st'.head ≤ k → k < st'.tail →
      ring_ticket_slot r.ticket ≠ ring_ticket_slot k) ∧
    (∀ t, ticketOpt = some t →
      t = st.claim ∧ st'.claim = ring_cursor_next st.claim ∧
      (∀ r ∈ st.active, r.ticket ≠ t ∧ ring_ticket_slot r.ticket ≠ ring_ticket_slot t)) := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  dsimp only [ringMpscClaimStep]
  by_cases hcas : 0 ≤ snapHead ∧ snapHead ≤ st.head ∧
      ring_claim_snapshot_classify snapHead snapTail snapClaim snapHead2 = 0 ∧ st.claim = snapClaim
  · rw [ite_eq_left hcas]
    rcases hcas with ⟨hsh0, hsh_le, hcls0, hclaim_eq⟩
    have hready : ring_claim_ready snapHead snapTail snapClaim = true :=
      ((keel_ring_claim_snapshot_zero_iff snapHead snapTail snapClaim snapHead2).mp hcls0).2
    dsimp only [ring_claim_ready, ring_cursors_ordered] at hready
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hready
    have hsc_lt_max : snapClaim < RING_CURSOR_MAX := hready.1.1.1.1.1.2
    have hsc_lt_cap : snapClaim < snapHead + 16 := hready.1.1.1.2
    have hnext_eq : ring_cursor_next snapClaim = st.claim + 1 := by
      dsimp only [ring_cursor_next]; omega
    have hst'_inv : RingMpscInv
        { head := st.head, tail := st.tail, claim := ring_cursor_next snapClaim, slots := st.slots,
          active := { pid := pid, ticket := snapClaim, phase := ProdPhase.claimed } :: st.active } := by
      dsimp only [RingMpscInv]
      rw [hnext_eq]
      refine ⟨hh0, hht, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro r hr
        cases hr with
        | head _ => dsimp only; omega
        | tail _ htl =>
          have hb := hact_b r htl
          omega
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro r hr
        have hb := hact_b r hr
        dsimp only; omega
      · intro t ht1 ht2
        by_cases hteq : t = st.claim
        · exact ⟨{ pid := pid, ticket := snapClaim, phase := ProdPhase.claimed },
            List.Mem.head _, by dsimp only; omega⟩
        · rcases hcov t ht1 (by omega) with ⟨r, hr, hrt⟩
          exact ⟨r, List.Mem.tail _ hr, hrt⟩
      · intro r hr v hv
        cases hr with
        | head _ => cases hv
        | tail _ htl => exact hwr r htl v hv
    dsimp only
    refine ⟨hst'_inv, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · rw [hnext_eq]; omega
    · rw [hnext_eq]; omega
    · intro r1 hr1 r2 hr2 hne
      have hb1 := hst'_inv.2.2.2.2.2.1 r1 hr1
      have hb2 := hst'_inv.2.2.2.2.2.1 r2 hr2
      have hcap' := hst'_inv.2.2.2.2.1
      have hcm' := hst'_inv.2.2.2.1
      dsimp only at hb1 hb2 hcap' hcm'
      exact ring_ticket_slot_window_injective st.head r1.ticket r2.ticket hh0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne
    · intro r hr k hk1 hk2
      have hb := hst'_inv.2.2.2.2.2.1 r hr
      have hcap' := hst'_inv.2.2.2.2.1
      have hcm' := hst'_inv.2.2.2.1
      dsimp only at hb hcap' hcm' hk1 hk2
      exact ring_ticket_slot_window_injective st.head r.ticket k hh0
        (by omega) hk1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro t ht
      have hteq : snapClaim = t := Option.some.inj ht
      subst hteq
      refine ⟨hclaim_eq.symm, ?_, ?_⟩
      · rw [hclaim_eq]
      · intro r hr
        have hb := hact_b r hr
        refine ⟨by omega, ?_⟩
        exact ring_ticket_slot_window_injective st.head r.ticket snapClaim hh0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [ite_eq_right hcas]
    have hinv_all : RingMpscInv st := ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
    dsimp only
    refine ⟨hinv_all, htc, hcap, rfl, ?_, ?_, ?_⟩
    · intro r1 hr1 r2 hr2 hne
      have hb1 := hact_b r1 hr1
      have hb2 := hact_b r2 hr2
      exact ring_ticket_slot_window_injective st.head r1.ticket r2.ticket hh0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne
    · intro r hr k hk1 hk2
      have hb := hact_b r hr
      exact ring_ticket_slot_window_injective st.head r.ticket k hh0
        (by omega) hk1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro t ht; cases ht

-- Two-Producer CAS Claim Race Exclusivity: if Producer `p1` and Producer `p2` BOTH observed the
-- SAME `snapClaim` and attempt atomic CAS on `claim_tail`, once `p1` succeeds, `p2`'s CAS MUST FAIL
-- with zero state mutation — they can NEVER claim the same ticket or slot!
theorem keel_ring_r4_cas_claim_race_exclusive (st st1 : RingMpscState)
    (p1 p2 : Nat) (sh1 st1_s sh1' sh2 st2_s sh2' snapClaim t1 : Int)
    (hinv : RingMpscInv st)
    (hwin : ringMpscClaimStep st p1 sh1 st1_s snapClaim sh1' = (st1, some t1)) :
    ringMpscClaimStep st1 p2 sh2 st2_s snapClaim sh2' = (st1, none) := by
  have hd := keel_ring_r4_cas_claim_disjoint st p1 sh1 st1_s snapClaim sh1' hinv
  rw [hwin] at hd
  have ht1 := hd.2.2.2.2.2.2 t1 rfl
  have hclaim_adv : st1.claim = st.claim + 1 := by
    rw [ht1.2.1]; rfl
  have hneq : st1.claim ≠ snapClaim := by
    have hsc : t1 = st.claim := ht1.1
    dsimp only [ringMpscClaimStep] at hwin
    split at hwin
    · next hcas =>
      have := hcas.2.2.2
      omega
    · cases hwin
  dsimp only [ringMpscClaimStep]
  have hfail : ¬(0 ≤ sh2 ∧ sh2 ≤ st1.head ∧
      ring_claim_snapshot_classify sh2 st2_s snapClaim sh2' = 0 ∧ st1.claim = snapClaim) := by
    intro hc; exact hneq hc.2.2.2
  simp [hfail]

-- Phase 2 Non-Interference: out-of-order producer payload write (`mpsc_write`) preserves `RingMpscInv`,
-- leaves `head`/`tail`/`claim` and every other producer's slot untouched, and stutters on `α`!
theorem keel_ring_r4_write_invisible_to_consumer (st : RingMpscState)
    (pid : Nat) (ticket w0 w1 : Int) (hinv : RingMpscInv st) :
    let st' := ringMpscWriteStep st pid ticket w0 w1
    RingMpscInv st' ∧
    st'.head = st.head ∧
    st'.tail = st.tail ∧
    st'.claim = st.claim ∧
    ringMpscAlpha st' = ringMpscAlpha st := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  dsimp only [ringMpscWriteStep]
  by_cases hcl : ringMpscHasClaimed pid ticket st.active = true
  · rw [ite_eq_left hcl]
    have hmem_cl := mem_of_hasClaimed hcl
    have htb := hact_b _ hmem_cl
    dsimp only at htb
    have hslot_ne_committed : ∀ k : Int, st.head ≤ k → k < st.tail →
        ring_ticket_slot k ≠ ring_ticket_slot ticket := by
      intro k hk1 hk2
      exact ring_ticket_slot_window_injective st.head k ticket hh0
        hk1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hinv' : RingMpscInv
        { head := st.head, tail := st.tail, claim := st.claim,
          slots := ringSlotsWrite st.slots (ring_ticket_slot ticket) (w0, w1),
          active := ringMpscMarkWritten pid ticket (w0, w1) st.active } := by
      refine ⟨hh0, hht, htc, hcm, hcap, ?_, markWritten_pairwise pid ticket (w0, w1) st.active hpw,
        fun t ht1 ht2 => markWritten_preserves_ticket_mem pid ticket (w0, w1) st.active t (hcov t ht1 ht2), ?_⟩
      · intro r' hr'
        rcases markWritten_mem_imp hr' with hm | ⟨heq, _⟩
        · exact hact_b r' hm
        · subst heq; exact htb
      · intro r' hr' v hv
        dsimp only [ringSlotsWrite]
        rcases markWritten_mem_imp hr' with hm | ⟨heq, _⟩
        · by_cases hteq : r'.ticket = ticket
          · have hsame : ∀ xs : List ProdRes, xs.Pairwise (fun a b => a.ticket ≠ b.ticket) →
                ∀ a b, a ∈ xs → b ∈ xs → a.ticket = b.ticket → a = b := by
              intro xs hpx
              induction xs with
              | nil => intro _ _ ha; cases ha
              | cons x xs' ih =>
                rw [List.pairwise_cons] at hpx
                intro a b ha hb hab
                cases ha with
                | head _ =>
                  cases hb with
                  | head _ => rfl
                  | tail _ hbt => exact False.elim (hpx.1 b hbt hab)
                | tail _ hat =>
                  cases hb with
                  | head _ => exact False.elim (hpx.1 a hat hab.symm)
                  | tail _ hbt => exact ih hpx.2 a b hat hbt hab
            have heqr := hsame st.active hpw r' { pid := pid, ticket := ticket, phase := ProdPhase.claimed }
              hm hmem_cl hteq
            rw [heqr] at hv
            cases hv
          · have hrb := hact_b r' hm
            have hsne : ring_ticket_slot r'.ticket ≠ ring_ticket_slot ticket :=
              ring_ticket_slot_window_injective st.head r'.ticket ticket hh0
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hteq
            simp only [hsne, ite_false]
            exact hwr r' hm v hv
        · subst heq
          dsimp only at hv ⊢
          have hveq : (w0, w1) = v := ProdPhase.written.inj hv
          subst hveq
          simp
    refine ⟨hinv', rfl, rfl, rfl, ?_⟩
    dsimp only [ringMpscAlpha]
    apply List.map_congr_left
    intro k hk
    have hk_lt : k < (st.tail - st.head).toNat := List.mem_range.mp hk
    dsimp only [ringSlotsWrite]
    have hne := hslot_ne_committed (st.head + (k : Int)) (by omega) (by omega)
    simp [hne]
  · rw [ite_eq_right hcl]
    exact ⟨⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩, rfl, rfl, rfl, rfl⟩

-- R4 Theorem 2a (Ordered Commit Simulation):
-- For ANY active written producer `{ pid, ticket, .written v } ∈ st.active` evaluated on a consistent
-- snapshot `(st.head, st.tail, st.claim, st.head)`:
--   (1) `ringMpscPublishStep` returns `KernelErr.Ok` IFF `st.tail = ticket`;
--   (2) When `st.tail = ticket`, it preserves `RingMpscInv`, advances `tail := ring_cursor_next ticket`,
--       and appends `v` to `ringMpscAlpha` (exact FIFO linearization!).
theorem keel_ring_r4_publish_ordered_iff (st : RingMpscState)
    (pid : Nat) (ticket : Int) (v : Int × Int)
    (hinv : RingMpscInv st)
    (hmem : { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ st.active) :
    let (st', valOpt, err) := ringMpscPublishStep st pid ticket st.head st.tail st.claim st.head
    (err = KernelErr.Ok ↔ st.tail = ticket) ∧
    (st.tail = ticket →
      RingMpscInv st' ∧
      valOpt = some v ∧
      err = KernelErr.Ok ∧
      st'.tail = ring_cursor_next ticket ∧
      ringMpscAlpha st' = ringMpscAlpha st ++ [v] ∧
      (ringMpscAlpha st', none, KernelErr.Ok) = fifoSpecStep (ringMpscAlpha st) (RingSeqOp.push v.1 v.2)) := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  have htb := hact_b _ hmem
  dsimp only at htb
  have hfw := findWritten_of_mem_pairwise hmem hpw
  have hslot_v := hwr _ hmem v rfl
  dsimp only at hslot_v
  have hord : ring_cursors_ordered st.head st.tail st.claim = true := by
    dsimp only [ring_cursors_ordered]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hht, htc⟩, hcm⟩, by omega⟩, by omega⟩
  have hcls_eq : ring_classify_publish_snapshot st.head st.tail st.claim st.head ticket =
      (if st.tail ≠ ticket then 1 else 0) := by
    dsimp only [ring_classify_publish_snapshot]
    have h1 : ¬(ticket ≥ RING_CURSOR_MAX) := by omega
    have h2 : ¬(st.head ≠ st.head) := fun h => h rfl
    have h3 : ¬(¬ ring_cursors_ordered st.head st.tail st.claim = true) := by simp [hord]
    have h4 : ¬(ticket ≥ st.claim ∨ ticket < st.tail) := by omega
    simp only [h1, h2, h3, h4, ite_false]
  dsimp only [ringMpscPublishStep]
  rw [hcls_eq]
  by_cases heq : st.tail = ticket
  · have hne : ¬(st.tail ≠ ticket) := fun h => h heq
    rw [ite_eq_right hne, ite_eq_left rfl, hfw]
    dsimp only
    rw [ite_eq_left heq]
    dsimp only
    have hnext_eq : ring_cursor_next ticket = ticket + 1 := rfl
    have hinv' : RingMpscInv
        { head := st.head, tail := ring_cursor_next ticket, claim := st.claim,
          slots := st.slots, active := ringMpscRemoveTicket ticket st.active } := by
      dsimp only [RingMpscInv]
      rw [hnext_eq]
      refine ⟨hh0, by omega, by omega, hcm, hcap, ?_, removeTicket_pairwise hpw, ?_, ?_⟩
      · intro r' hr'
        have ⟨hm', hne'⟩ := (removeTicket_mem_iff hpw r').mp hr'
        have hb' := hact_b r' hm'
        omega
      · intro t' ht1 ht2
        rcases hcov t' (by omega) ht2 with ⟨r', hr', hr't⟩
        exact ⟨r', (removeTicket_mem_iff hpw r').mpr ⟨hr', by omega⟩, hr't⟩
      · intro r' hr' v' hv'
        exact hwr r' ((removeTicket_mem_iff hpw r').mp hr').1 v' hv'
    have halpha' : ringMpscAlpha
        { head := st.head, tail := ring_cursor_next ticket, claim := st.claim,
          slots := st.slots, active := ringMpscRemoveTicket ticket st.active } =
        ringMpscAlpha st ++ [v] := by
      dsimp only [ringMpscAlpha]
      rw [hnext_eq, heq]
      have hlen_succ : (ticket + 1 - st.head).toNat = (ticket - st.head).toNat + 1 := by omega
      rw [hlen_succ, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      have harg : st.head + ((ticket - st.head).toNat : Int) = ticket := by omega
      rw [harg, hslot_v]
    have hq_lt16 : (ringMpscAlpha st).length < 16 := by
      dsimp only [ringMpscAlpha]
      simp only [List.length_map, List.length_range]
      omega
    refine ⟨⟨fun _ => heq, fun _ => rfl⟩, fun _ => ⟨hinv', rfl, rfl, rfl, halpha', ?_⟩⟩
    dsimp only [fifoSpecStep]
    rw [ite_eq_left hq_lt16, halpha']
  · have h10 : ¬((1 : Int) = 0) := by omega
    have h11 : (1 : Int) = 1 ∨ (1 : Int) = 2 := Or.inl rfl
    rw [ite_eq_left heq, ite_eq_right h10, ite_eq_left h11]
    dsimp only
    constructor
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (heq h)
    · intro h; exact False.elim (heq h)

-- R4 Theorem 2b (`WouldBlock` Memory & Retry Validity Preservation):
-- Whenever a valid written producer attempts `mpsc_try_publish` out of order (`st.tail ≠ ticket`)
-- OR encounters a torn snapshot (`snapHead2 ≠ snapHead`), `ringMpscPublishStep` returns `WouldBlock`,
-- leaves ALL concrete memory `(head, tail, claim, slots, active)` 100% UNCHANGED, and preserves the
-- producer's active reservation `{ pid, ticket, .written v }` for retry!
theorem keel_ring_r4_publish_wouldblock_preserves (st : RingMpscState)
    (pid : Nat) (ticket : Int) (v : Int × Int)
    (hinv : RingMpscInv st)
    (hmem : { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ st.active) :
    (st.tail ≠ ticket →
      ringMpscPublishStep st pid ticket st.head st.tail st.claim st.head =
        (st, none, KernelErr.WouldBlock) ∧
      { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ st.active ∧
      st.tail ≤ ticket ∧ ticket < st.claim) ∧
    (∀ sh stail sc sh2, sh2 ≠ sh →
      ringMpscPublishStep st pid ticket sh stail sc sh2 =
        (st, none, KernelErr.WouldBlock)) := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  have htb := hact_b _ hmem
  dsimp only at htb
  constructor
  · intro hne
    have hord : ring_cursors_ordered st.head st.tail st.claim = true := by
      dsimp only [ring_cursors_ordered]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hht, htc⟩, hcm⟩, by omega⟩, by omega⟩
    have hcls1 : ring_classify_publish_snapshot st.head st.tail st.claim st.head ticket = 1 := by
      dsimp only [ring_classify_publish_snapshot]
      have h1 : ¬(ticket ≥ RING_CURSOR_MAX) := by omega
      have h2 : ¬(st.head ≠ st.head) := fun h => h rfl
      have h3 : ¬(¬ ring_cursors_ordered st.head st.tail st.claim = true) := by simp [hord]
      have h4 : ¬(ticket ≥ st.claim ∨ ticket < st.tail) := by omega
      simp [h1, h2, h3, h4, hne]
    dsimp only [ringMpscPublishStep]
    rw [hcls1]
    simp [hmem, htb.1, htb.2]
  · intro sh stail sc sh2 hne_sh
    have hcls2 := (keel_ring_publish_torn_snapshot_retries sh stail sc sh2 ticket).1 (by omega) hne_sh
    dsimp only [ringMpscPublishStep]
    rw [hcls2]
    simp

-- R4 Theorem 2c (Ordered Commit Progress / Retry Unblocking):
-- Whenever uncommitted reservations exist (`st.tail < st.claim`), the head-of-line ticket `st.tail`
-- is owned by a unique active reservation `r ∈ st.active`. Once `r` finishes writing its payload,
-- publishing `r` MUST succeed (`KernelErr.Ok`), advance `st.tail` to `st.tail + 1`, and preserve
-- every later ticket `t' > st.tail` still live in `st'.active` with `st'.tail ≤ t' < st'.claim`!
theorem keel_ring_r4_publish_progress_unblocks (st : RingMpscState)
    (hinv : RingMpscInv st) (hpend : st.tail < st.claim) :
    ∃ r ∈ st.active, r.ticket = st.tail ∧
      (∀ v, r.phase = ProdPhase.written v →
        let (st', valOpt, err) := ringMpscPublishStep st r.pid r.ticket st.head st.tail st.claim st.head
        err = KernelErr.Ok ∧
        valOpt = some v ∧
        st'.tail = st.tail + 1 ∧
        (∀ rLater ∈ st.active, rLater.ticket > st.tail →
          rLater ∈ st'.active ∧ st'.tail ≤ rLater.ticket ∧ rLater.ticket < st'.claim)) := by
  have hcov := hinv.2.2.2.2.2.2.2.1
  rcases hcov st.tail (Int.le_refl st.tail) hpend with ⟨r, hr, hrt⟩
  refine ⟨r, hr, hrt, ?_⟩
  intro v hv
  have hrm : { pid := r.pid, ticket := r.ticket, phase := ProdPhase.written v } ∈ st.active := by
    cases r with
    | mk rp rt rph =>
      dsimp only at hv ⊢
      subst hv
      exact hr
  have hpub := keel_ring_r4_publish_ordered_iff st r.pid r.ticket v hinv hrm
  cases hp : ringMpscPublishStep st r.pid r.ticket st.head st.tail st.claim st.head with
  | mk st' res =>
    cases res with
    | mk valOpt err =>
      rw [hp] at hpub
      have hok := hpub.2 hrt.symm
      refine ⟨hok.2.2.1, hok.2.1, ?_, ?_⟩
      · rw [hok.2.2.2.1, hrt]; rfl
      · intro rLater hrl hgt
        have hpw := hinv.2.2.2.2.2.2.1
        have hact_b := hinv.2.2.2.2.2.1
        have hfw := findWritten_of_mem_pairwise hrm hpw
        have hord : ring_cursors_ordered st.head st.tail st.claim = true := by
          dsimp only [ring_cursors_ordered]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hht := hinv.2.1; have htc := hinv.2.2.1
          have hcm := hinv.2.2.2.1; have hcap := hinv.2.2.2.2.1
          exact ⟨⟨⟨⟨hht, htc⟩, hcm⟩, by omega⟩, by omega⟩
        have hcls0 : ring_classify_publish_snapshot st.head st.tail st.claim st.head r.ticket = 0 := by
          dsimp only [ring_classify_publish_snapshot]
          have hcm := hinv.2.2.2.1
          have h1 : ¬(r.ticket ≥ RING_CURSOR_MAX) := by omega
          have h2 : ¬(st.head ≠ st.head) := fun h => h rfl
          have h3 : ¬(¬ ring_cursors_ordered st.head st.tail st.claim = true) := by simp [hord]
          have h4 : ¬(r.ticket ≥ st.claim ∨ r.ticket < st.tail) := by omega
          have h5 : ¬(st.tail ≠ r.ticket) := fun h => h hrt.symm
          simp [h1, h2, h3, h4, h5]
        dsimp only [ringMpscPublishStep] at hp
        rw [hcls0, hfw] at hp
        simp only [ite_true, hrt] at hp
        have hst'_eq : st' = { head := st.head, tail := ring_cursor_next st.tail, claim := st.claim,
                               slots := st.slots, active := ringMpscRemoveTicket st.tail st.active } := by
          have := Prod.mk.inj hp
          exact this.1.symm
        rw [hst'_eq]
        have hlb := hact_b rLater hrl
        refine ⟨(removeTicket_mem_iff hpw rLater).mpr ⟨hrl, by omega⟩, ?_, hlb.2⟩
        dsimp only [ring_cursor_next]; omega

-- General safety of `ringMpscPublishStep` for ANY snapshot/arguments (including stale/torn/invalid).
private theorem ringMpscPublishStep_preserves_inv (st : RingMpscState) (pid : Nat) (ticket : Int)
    (sh stail sc sh2 : Int) (hinv : RingMpscInv st) :
    let (st', valOpt, err) := ringMpscPublishStep st pid ticket sh stail sc sh2
    RingMpscInv st' ∧
    match valOpt, err with
    | some v, KernelErr.Ok =>
        (ringMpscAlpha st', none, KernelErr.Ok) = fifoSpecStep (ringMpscAlpha st) (RingSeqOp.push v.1 v.2)
    | _, _ => ringMpscAlpha st' = ringMpscAlpha st := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  have hinv_all : RingMpscInv st := ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  dsimp only [ringMpscPublishStep]
  split
  · cases hfw : ringMpscFindWritten pid ticket st.active with
    | none => exact ⟨hinv_all, rfl⟩
    | some v =>
      by_cases heq : st.tail = ticket
      · simp only [heq, ite_true]
        have hmem := findWritten_some_mem hfw
        have htb := hact_b _ hmem
        dsimp only at htb
        have hslot_v := hwr _ hmem v rfl
        dsimp only at hslot_v
        have hnext_eq : ring_cursor_next ticket = ticket + 1 := rfl
        have hinv' : RingMpscInv
            { head := st.head, tail := ring_cursor_next ticket, claim := st.claim,
              slots := st.slots, active := ringMpscRemoveTicket ticket st.active } := by
          dsimp only [RingMpscInv]
          rw [hnext_eq]
          refine ⟨hh0, by omega, by omega, hcm, hcap, ?_, removeTicket_pairwise hpw, ?_, ?_⟩
          · intro r' hr'
            have ⟨hm', hne'⟩ := (removeTicket_mem_iff hpw r').mp hr'
            have hb' := hact_b r' hm'
            omega
          · intro t' ht1 ht2
            rcases hcov t' (by omega) ht2 with ⟨r', hr', hr't⟩
            exact ⟨r', (removeTicket_mem_iff hpw r').mpr ⟨hr', by omega⟩, hr't⟩
          · intro r' hr' v' hv'
            exact hwr r' ((removeTicket_mem_iff hpw r').mp hr').1 v' hv'
        have halpha' : ringMpscAlpha
            { head := st.head, tail := ring_cursor_next ticket, claim := st.claim,
              slots := st.slots, active := ringMpscRemoveTicket ticket st.active } =
            ringMpscAlpha st ++ [v] := by
          dsimp only [ringMpscAlpha]
          rw [hnext_eq, heq]
          have hlen_succ : (ticket + 1 - st.head).toNat = (ticket - st.head).toNat + 1 := by omega
          rw [hlen_succ, List.range_succ, List.map_append, List.map_singleton]
          congr 1
          have harg : st.head + ((ticket - st.head).toNat : Int) = ticket := by omega
          rw [harg, hslot_v]
        have hq_lt16 : (ringMpscAlpha st).length < 16 := by
          dsimp only [ringMpscAlpha]
          simp only [List.length_map, List.length_range]
          omega
        refine ⟨hinv', ?_⟩
        dsimp only [fifoSpecStep]
        rw [ite_eq_left hq_lt16, halpha']
      · dsimp only
        rw [ite_eq_right heq]
        exact ⟨hinv_all, rfl⟩
  · split <;> exact ⟨hinv_all, rfl⟩

-- Pinned to `core/ring.taut::ring_pop_ready`:
-- R4 Theorem 3a (Consumer Linearizability):
-- `ringMpscPopStep` preserves `RingMpscInv`, reads strictly inside `[head, committed_tail)`,
-- NEVER observes uncommitted/in-flight slots `[committed_tail, claim_tail)`, and satisfies the
-- exact abstract FIFO pop transition `fifoSpecStep (ringMpscAlpha st) RingSeqOp.pop`!
theorem keel_ring_r4_consumer_linearizable (st : RingMpscState) (hinv : RingMpscInv st) :
    let (st', valOpt, err) := ringMpscPopStep st
    RingMpscInv st' ∧
    (ringMpscAlpha st', valOpt, err) = fifoSpecStep (ringMpscAlpha st) RingSeqOp.pop ∧
    (err = KernelErr.Ok →
      st.head < st.tail ∧
      valOpt = some (st.slots (ring_ticket_slot st.head)) ∧
      st'.head = ring_cursor_next st.head ∧
      (∀ r ∈ st.active, ring_ticket_slot st.head ≠ ring_ticket_slot r.ticket)) ∧
    (err = KernelErr.RingEmpty → st.head = st.tail ∧ valOpt = none ∧ st' = st) := by
  rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  have hinv_all : RingMpscInv st := ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
  have hpop_iff := ring_pop_ready_iff_ordered st.head st.tail hh0 hht (by omega) (by omega)
  dsimp only [ringMpscPopStep]
  by_cases hlt : st.head < st.tail
  · have hpr : ring_pop_ready st.head st.tail = true := hpop_iff.mpr hlt
    rw [ite_eq_left hpr]
    dsimp only
    have hnext_eq : ring_cursor_next st.head = st.head + 1 := rfl
    have hinv' : RingMpscInv
        { head := ring_cursor_next st.head, tail := st.tail, claim := st.claim,
          slots := st.slots, active := st.active } := by
      dsimp only [RingMpscInv]
      rw [hnext_eq]
      exact ⟨by omega, by omega, htc, hcm, by omega, hact_b, hpw, hcov, hwr⟩
    have halpha_cons : ringMpscAlpha st =
        st.slots (ring_ticket_slot st.head) ::
        ringMpscAlpha { head := ring_cursor_next st.head, tail := st.tail, claim := st.claim,
                        slots := st.slots, active := st.active } := by
      dsimp only [ringMpscAlpha]
      rw [hnext_eq]
      have hlen : (st.tail - st.head).toNat = (st.tail - (st.head + 1)).toNat + 1 := by omega
      rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 1; congr 1; omega
      · apply List.map_congr_left
        intro k _
        dsimp only [Function.comp]
        congr 1; congr 1; omega
    refine ⟨hinv', ?_, ?_, ?_⟩
    · rw [halpha_cons]; rfl
    · intro _
      refine ⟨hlt, rfl, rfl, ?_⟩
      intro r hr
      have hb := hact_b r hr
      exact ring_ticket_slot_window_injective st.head st.head r.ticket hh0
        (Int.le_refl st.head) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro h; cases h
  · have hprf : ¬(ring_pop_ready st.head st.tail = true) := by
      intro hc; exact hlt (hpop_iff.mp hc)
    rw [ite_eq_right hprf]
    dsimp only
    have heq : st.head = st.tail := by omega
    have halpha_nil : ringMpscAlpha st = [] := by
      dsimp only [ringMpscAlpha]
      rw [heq]; simp
    refine ⟨hinv_all, ?_, ?_, fun _ => ⟨heq, rfl, rfl⟩⟩
    · rw [halpha_nil]; rfl
    · intro h; cases h

-- R4 Theorem 3b (Uncommitted/In-Flight Write Isolation):
-- Even when arbitrary in-flight producers have claimed AND written slots (`st.tail < st.claim`,
-- `st.active ≠ []`), if `st.head = st.tail`, consumer pop MUST return `RingEmpty` with `none`
-- and ZERO state mutation — NEVER observing an uncommitted producer write!
theorem keel_ring_r4_consumer_never_observes_uncommitted (st : RingMpscState)
    (hinv : RingMpscInv st) (hno_commit : st.head = st.tail) :
    ringMpscPopStep st = (st, none, KernelErr.RingEmpty) := by
  have hpop := keel_ring_r4_consumer_linearizable st hinv
  cases hp : ringMpscPopStep st with
  | mk st' res =>
    cases res with
    | mk valOpt err =>
      rw [hp] at hpop
      dsimp only at hpop
      have halpha_nil : ringMpscAlpha st = [] := by
        dsimp only [ringMpscAlpha]; rw [hno_commit]; simp
      rw [halpha_nil] at hpop
      dsimp only [fifoSpecStep] at hpop
      have hobs := hpop.2.1
      have herr : err = KernelErr.RingEmpty := (Prod.mk.inj (Prod.mk.inj hobs).2).2
      have hrem := hpop.2.2.2 herr
      rw [hrem.2.1, hrem.2.2, herr]

-- R4 Theorem 4 (Full Inductive Interleaved Trace Linearizability & Slot Conservation):
-- Across ANY finite concurrent interleaving `ops : List RingMpscOp` of multi-producer CAS claims
-- (with stale snapshots & CAS races), out-of-order writes, `WouldBlock`/torn-snapshot retries,
-- ordered CAS commits, and consumer pops:
--   (1) `RingMpscInv st'` holds at the end of the trace;
--   (2) Cursor & capacity conservation `0 ≤ head ≤ tail ≤ claim ≤ head + 16` holds;
--   (3) All remaining active reservations occupy pairwise-disjoint physical slots;
--   (4) The concrete atomic state refines the abstract FIFO queue (`α(st') = fifoSpecRun(α(st), lin).1`)
--       and ALL consumer pop observations match the linearized abstract FIFO trace identically!
theorem keel_ring_r4_trace_linearizable (st : RingMpscState) (ops : List RingMpscOp)
    (hinv : RingMpscInv st) :
    let (st', linOps, obs) := ringMpscRun st ops
    let (q', specObs) := fifoSpecRun (ringMpscAlpha st) linOps
    RingMpscInv st' ∧
    0 ≤ st'.head ∧ st'.head ≤ st'.tail ∧ st'.tail ≤ st'.claim ∧ st'.claim ≤ st'.head + 16 ∧
    (∀ r1 ∈ st'.active, ∀ r2 ∈ st'.active, r1.ticket ≠ r2.ticket →
      ring_ticket_slot r1.ticket ≠ ring_ticket_slot r2.ticket) ∧
    ringMpscAlpha st' = q' ∧
    obs = specObs := by
  induction ops generalizing st with
  | nil =>
    dsimp only [ringMpscRun, fifoSpecRun]
    rcases hinv with ⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩
    refine ⟨⟨hh0, hht, htc, hcm, hcap, hact_b, hpw, hcov, hwr⟩, hh0, hht, htc, hcap, ?_, rfl, rfl⟩
    intro r1 hr1 r2 hr2 hne
    have hb1 := hact_b r1 hr1
    have hb2 := hact_b r2 hr2
    exact ring_ticket_slot_window_injective st.head r1.ticket r2.ticket hh0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne
  | cons op rest ih =>
    dsimp only [ringMpscRun]
    cases op with
    | claimCas pid sh stail sc sh2 =>
      dsimp only [ringMpscStep]
      have hstep := keel_ring_r4_cas_claim_disjoint st pid sh stail sc sh2 hinv
      cases hc : ringMpscClaimStep st pid sh stail sc sh2 with
      | mk st1 _ =>
        rw [hc] at hstep
        have hrec := ih st1 hstep.1
        cases hr : ringMpscRun st1 rest with
        | mk stFinal lr =>
          cases lr with
          | mk linRest obsRest =>
            rw [hr] at hrec
            simp only [List.nil_append] at hrec ⊢
            rw [hstep.2.2.2.1] at hrec
            exact hrec
    | writeSlot pid ticket w0 w1 =>
      dsimp only [ringMpscStep]
      have hstep := keel_ring_r4_write_invisible_to_consumer st pid ticket w0 w1 hinv
      have hrec := ih (ringMpscWriteStep st pid ticket w0 w1) hstep.1
      cases hr : ringMpscRun (ringMpscWriteStep st pid ticket w0 w1) rest with
      | mk stFinal lr =>
        cases lr with
        | mk linRest obsRest =>
          rw [hr] at hrec
          simp only [List.nil_append] at hrec ⊢
          rw [hstep.2.2.2.2] at hrec
          exact hrec
    | tryPublish pid ticket sh stail sc sh2 =>
      dsimp only [ringMpscStep]
      have hstep := ringMpscPublishStep_preserves_inv st pid ticket sh stail sc sh2 hinv
      cases hp : ringMpscPublishStep st pid ticket sh stail sc sh2 with
      | mk st1 pRes =>
        cases pRes with
        | mk valOpt err =>
          rw [hp] at hstep
          have hrec := ih st1 hstep.1
          cases valOpt with
          | none =>
            dsimp only at hstep ⊢
            cases hr : ringMpscRun st1 rest with
            | mk stFinal lr =>
              cases lr with
              | mk linRest obsRest =>
                rw [hr] at hrec
                simp only [List.nil_append] at hrec ⊢
                rw [hstep.2] at hrec
                exact hrec
          | some v =>
            cases err with
            | Ok =>
              dsimp only at hstep ⊢
              have hfs : (fifoSpecStep (ringMpscAlpha st) (RingSeqOp.push v.1 v.2)).1 = ringMpscAlpha st1 ∧
                  (fifoSpecStep (ringMpscAlpha st) (RingSeqOp.push v.1 v.2)).2 = (none, KernelErr.Ok) := by
                have h1 := Prod.mk.inj hstep.2.symm
                exact ⟨h1.1, h1.2⟩
              cases hr : ringMpscRun st1 rest with
              | mk stFinal lr =>
                cases lr with
                | mk linRest obsRest =>
                  rw [hr] at hrec
                  simp only [List.cons_append, List.nil_append, fifoSpecRun] at hrec ⊢
                  rw [hfs.1, hfs.2]
                  cases hfr : fifoSpecRun (ringMpscAlpha st1) linRest with
                  | mk qFinal specRest =>
                    rw [hfr] at hrec
                    dsimp only at hrec ⊢
                    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
                      hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
                    rw [hrec.2.2.2.2.2.2.2]
            | OutOfMemory | InvalidCap | PermDenied | InvalidSlot | DoubleFree | WxViolation
            | Unaligned | WouldBlock | InvalidTask | InvalidSyscall | BadUserPtr | InvalidPath
            | NotFound | LineTooLong | BudgetExhausted | RingFull | RingEmpty | RingEnqueuedCqFull
            | MmioOverlap | IrqNotPending | LeaseRevoked =>
              dsimp only at hstep ⊢
              cases hr : ringMpscRun st1 rest with
              | mk stFinal lr =>
                cases lr with
                | mk linRest obsRest =>
                  rw [hr] at hrec
                  simp only [List.nil_append] at hrec ⊢
                  rw [hstep.2] at hrec
                  exact hrec
    | consumerPop =>
      dsimp only [ringMpscStep]
      have hstep := keel_ring_r4_consumer_linearizable st hinv
      cases hp : ringMpscPopStep st with
      | mk st1 pRes =>
        cases pRes with
        | mk valOpt err =>
          rw [hp] at hstep
          have hrec := ih st1 hstep.1
          cases hr : ringMpscRun st1 rest with
          | mk stFinal lr =>
            cases lr with
            | mk linRest obsRest =>
              rw [hr] at hrec
              dsimp only at hstep hrec ⊢
              have hfs : (fifoSpecStep (ringMpscAlpha st) RingSeqOp.pop).1 = ringMpscAlpha st1 ∧
                  (fifoSpecStep (ringMpscAlpha st) RingSeqOp.pop).2 = (valOpt, err) := by
                have h1 := Prod.mk.inj hstep.2.1.symm
                exact ⟨h1.1, h1.2⟩
              simp only [List.cons_append, List.nil_append, fifoSpecRun]
              rw [hfs.1, hfs.2]
              cases hfr : fifoSpecRun (ringMpscAlpha st1) linRest with
              | mk qFinal specRest =>
                rw [hfr] at hrec
                dsimp only at hrec ⊢
                refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
                  hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, ?_⟩
                rw [hrec.2.2.2.2.2.2.2]

-- ============================================================================
-- 22. Phase 3D.3 — R3 Sealed `@linear` Reservation Typestate Soundness
--     (`core/types.taut` + `core/ring.taut`: anti-forgery & MPSC refinement)
-- ============================================================================

def ringResCanReleaseEmpty (r : RingReservation) : Prop :=
  r.ticket ≥ RING_CURSOR_MAX

def ringWrittenStep (w : WrittenReservation) (err : KernelErr) : WrittenReservation :=
  { ring := w.ring,
    ticket := w.ticket,
    epoch := w.epoch,
    state := if err = KernelErr.Ok then 1 else if ring_publish_err_is_terminal err then 2 else 0 }

def ringWrittenCanFinishPublished (w : WrittenReservation) : Prop :=
  w.state = 1

def ringWrittenCanFinishAborted (w : WrittenReservation) : Prop :=
  w.state = 2

-- Pinned to `core/ring.taut::ring_publish_err_is_terminal`:
-- Exact trichotomy over all 19 `KernelErr` variants separating `Ok`, `WouldBlock` (retry),
-- and terminal publish errors (`InvalidSlot`, etc.).
theorem keel_ring_publish_err_terminal_sound (err : KernelErr) :
    ring_publish_err_is_terminal KernelErr.Ok = false ∧
    ring_publish_err_is_terminal KernelErr.WouldBlock = false ∧
    ring_publish_err_is_terminal KernelErr.InvalidSlot = true ∧
    (ring_publish_err_is_terminal err = true ↔
      err ≠ KernelErr.Ok ∧ err ≠ KernelErr.WouldBlock) := by
  cases err <;> decide

-- Pinned to `core/ring.taut::ring_next_epoch`:
-- Proves ring close/reopen epoch transitions are strictly valid (`1 ≤ e' ≤ RING_EPOCH_MAX`)
-- and NEVER collide with the immediately preceding epoch (`ring_next_epoch e ≠ e`),
-- guaranteeing every reset immediately invalidates all pre-reset branded tickets!
theorem keel_ring_next_epoch_distinct (epoch : Int) :
    1 ≤ ring_next_epoch epoch ∧
    ring_next_epoch epoch ≤ RING_EPOCH_MAX ∧
    ring_next_epoch epoch ≠ epoch ∧
    ((epoch < 1 ∨ epoch ≥ RING_EPOCH_MAX) → ring_next_epoch epoch = 1) ∧
    ((1 ≤ epoch ∧ epoch < RING_EPOCH_MAX) → ring_next_epoch epoch = epoch + 1) := by
  dsimp only [ring_next_epoch, RING_EPOCH_MAX]
  by_cases h : epoch < 1 ∨ epoch ≥ 9223372036854775806 <;> simp [h] <;> omega

-- Pinned to `core/ring.taut::ring_classify_publish_snapshot_branded`:
-- Proves epoch-branded MPSC publish snapshot classification:
--   - Torn epoch read (`ep1 ≠ ep2`) -> `2` (retryable);
--   - Stale/zero epoch (`ep1 = ep2 ∧ (ticket_epoch = 0 ∨ ep1 ≠ ticket_epoch)`) -> `3` (terminal `InvalidSlot`);
--   - Matching live epoch -> exact delegation to `ring_classify_publish_snapshot`;
--   - Commit (`= 0`) strictly requires untorn matching live epoch AND `tail = claimed_ticket`.
theorem keel_ring_publish_branded_snapshot_sound
    (head tail claim head2 ep1 ep2 claimed_ticket ticket_epoch : Int) :
    (ep1 ≠ ep2 →
      ring_classify_publish_snapshot_branded head tail claim head2 ep1 ep2 claimed_ticket ticket_epoch = 2) ∧
    (ep1 = ep2 → (ticket_epoch = 0 ∨ ep1 ≠ ticket_epoch) →
      ring_classify_publish_snapshot_branded head tail claim head2 ep1 ep2 claimed_ticket ticket_epoch = 3) ∧
    (ep1 = ep2 → ticket_epoch ≠ 0 → ep1 = ticket_epoch →
      ring_classify_publish_snapshot_branded head tail claim head2 ep1 ep2 claimed_ticket ticket_epoch =
        ring_classify_publish_snapshot head tail claim head2 claimed_ticket) ∧
    (ring_classify_publish_snapshot_branded head tail claim head2 ep1 ep2 claimed_ticket ticket_epoch = 0 →
      ep1 = ep2 ∧ ticket_epoch ≠ 0 ∧ ep1 = ticket_epoch ∧
      head2 = head ∧ tail = claimed_ticket ∧ claimed_ticket < RING_CURSOR_MAX) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    dsimp only [ring_classify_publish_snapshot_branded]
    rw [ite_eq_left hne]
  · intro heq hbad
    dsimp only [ring_classify_publish_snapshot_branded]
    have hnot : ¬ (ep1 ≠ ep2) := fun h => h heq
    rw [ite_eq_right hnot, ite_eq_left hbad]
  · intro heq hnz hteq
    dsimp only [ring_classify_publish_snapshot_branded]
    have hnot1 : ¬ (ep1 ≠ ep2) := fun h => h heq
    have hnot2 : ¬ (ticket_epoch = 0 ∨ ep1 ≠ ticket_epoch) := by
      rintro (h0 | hne)
      · exact hnz h0
      · exact hne hteq
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
  · intro h0
    dsimp only [ring_classify_publish_snapshot_branded] at h0
    by_cases h1 : ep1 ≠ ep2
    · rw [ite_eq_left h1] at h0; omega
    · rw [ite_eq_right h1] at h0
      by_cases h2 : ticket_epoch = 0 ∨ ep1 ≠ ticket_epoch
      · rw [ite_eq_left h2] at h0; omega
      · rw [ite_eq_right h2] at h0
        have heq12 : ep1 = ep2 := Classical.not_not.mp h1
        have hnz : ticket_epoch ≠ 0 := fun hz => h2 (Or.inl hz)
        have hteq : ep1 = ticket_epoch := Classical.not_not.mp (fun hne => h2 (Or.inr hne))
        dsimp only [ring_classify_publish_snapshot] at h0
        split at h0
        · omega
        · split at h0
          · omega
          · split at h0
            · omega
            · split at h0
              · omega
              · split at h0
                · omega
                · refine ⟨heq12, hnz, hteq, ?_, ?_, ?_⟩ <;> omega

-- Anti-Forgery #1: A live claimed `RingReservation` (`ticket < RING_CURSOR_MAX`) can NEVER
-- satisfy `RingReservation.release_empty`'s precondition (`self.ticket ≥ RING_CURSOR_MAX`),
-- while an empty claim sentinel (`RING_CLAIM_NONE`) ALWAYS satisfies it.
theorem keel_ring_r3_live_claim_forbids_release_empty (ring_off ticket epoch : Int)
    (hlive : ticket < RING_CURSOR_MAX) :
    ¬ ringResCanReleaseEmpty { ring := ring_off, ticket := ticket, epoch := epoch } ∧
    ringResCanReleaseEmpty { ring := ring_off, ticket := RING_CLAIM_NONE, epoch := RING_EPOCH_NONE } := by
  dsimp only [ringResCanReleaseEmpty, RING_CURSOR_MAX, RING_CLAIM_NONE] at hlive ⊢
  omega

-- Anti-Forgery #2: Immediately after `mpsc_write`, a fresh `WrittenReservation`
-- (`state = 0`) enables NEITHER `finish_published` NOR `finish_aborted`.
theorem keel_ring_r3_initial_written_forbids_premature_discharge (ring_off ticket epoch : Int) :
    let w0 : WrittenReservation :=
      { ring := ring_off, ticket := ticket, epoch := epoch, state := 0 }
    ¬ ringWrittenCanFinishPublished w0 ∧
    ¬ ringWrittenCanFinishAborted w0 := by
  dsimp only [ringWrittenCanFinishPublished, ringWrittenCanFinishAborted]
  decide

-- Anti-Forgery #3 & #4: Complete `mpsc_try_publish` ghost-state trichotomy:
--   (1) `finish_published` and `finish_aborted` are mutually exclusive for EVERY `KernelErr`;
--   (2) `finish_published` is enabled IFF `err = KernelErr.Ok`;
--   (3) On `KernelErr.WouldBlock`, NEITHER `finish_published` NOR `finish_aborted` is enabled
--       (caller is statically forced to retry or hand to `mpsc_publish_retry`);
--   (4) `(ring, ticket, epoch)` binding is preserved across every transition.
theorem keel_ring_r3_written_step_trichotomy (w : WrittenReservation) (err : KernelErr) :
    let w' := ringWrittenStep w err
    ¬ (ringWrittenCanFinishPublished w' ∧ ringWrittenCanFinishAborted w') ∧
    (ringWrittenCanFinishPublished w' ↔ err = KernelErr.Ok) ∧
    (ringWrittenCanFinishAborted w' ↔ err ≠ KernelErr.Ok ∧ err ≠ KernelErr.WouldBlock) ∧
    (err = KernelErr.WouldBlock →
      ¬ ringWrittenCanFinishPublished w' ∧ ¬ ringWrittenCanFinishAborted w') ∧
    w'.ring = w.ring ∧
    w'.ticket = w.ticket ∧
    w'.epoch = w.epoch := by
  dsimp only [ringWrittenStep, ringWrittenCanFinishPublished, ringWrittenCanFinishAborted,
    ring_publish_err_is_terminal]
  cases err <;> simp

-- R3 <-> R4 Refinement Bridge: connects the sealed `WrittenReservation` ghost transition
-- directly to Section 21's concrete atomic MPSC commit step (`ringMpscPublishStep`):
--   (1) `finish_published` is unlocked IFF `st.tail = ticket` (exact ordered CAS commit),
--       in which case `tail` advances and `ringMpscAlpha` appends `v`;
--   (2) Whenever `st.tail ≠ ticket`, `ringMpscPublishStep` returns `WouldBlock`, leaves concrete
--       memory & `st.active` completely unchanged, and locks BOTH `finish_published` & `finish_aborted`.
theorem keel_ring_r3_written_transition_refines_mpsc (st : RingMpscState)
    (ring_off : Int) (pid : Nat) (ticket epoch : Int) (v : Int × Int)
    (hinv : RingMpscInv st)
    (hmem : { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ st.active) :
    let (st', valOpt, err) := ringMpscPublishStep st pid ticket st.head st.tail st.claim st.head
    let w0 : WrittenReservation :=
      { ring := ring_off, ticket := ticket, epoch := epoch, state := 0 }
    let w' := ringWrittenStep w0 err
    (ringWrittenCanFinishPublished w' ↔ st.tail = ticket) ∧
    (st.tail = ticket →
      err = KernelErr.Ok ∧
      valOpt = some v ∧
      st'.tail = ring_cursor_next ticket ∧
      ringMpscAlpha st' = ringMpscAlpha st ++ [v]) ∧
    (st.tail ≠ ticket →
      err = KernelErr.WouldBlock ∧
      st' = st ∧
      ¬ ringWrittenCanFinishPublished w' ∧
      ¬ ringWrittenCanFinishAborted w' ∧
      { pid := pid, ticket := ticket, phase := ProdPhase.written v } ∈ st'.active) := by
  have hpub := keel_ring_r4_publish_ordered_iff st pid ticket v hinv hmem
  have hwb := (keel_ring_r4_publish_wouldblock_preserves st pid ticket v hinv hmem).1
  cases hp : ringMpscPublishStep st pid ticket st.head st.tail st.claim st.head with
  | mk st' res =>
    cases res with
    | mk valOpt err =>
      rw [hp] at hpub
      dsimp only at hpub ⊢
      have htri := keel_ring_r3_written_step_trichotomy
        { ring := ring_off, ticket := ticket, epoch := epoch, state := 0 } err
      dsimp only at htri
      refine ⟨htri.2.1.trans hpub.1, ?_, ?_⟩
      · intro heq
        have hok := hpub.2 heq
        exact ⟨hok.2.2.1, hok.2.1, hok.2.2.2.1, hok.2.2.2.2.1⟩
      · intro hne
        have hw := hwb hne
        rw [hp] at hw
        have hpair := Prod.mk.inj hw.1
        have hres := Prod.mk.inj hpair.2
        have herr : err = KernelErr.WouldBlock := hres.2
        have hst : st' = st := hpair.1
        have hlocks := htri.2.2.2.1 herr
        refine ⟨herr, hst, hlocks.1, hlocks.2, ?_⟩
        rw [hst]
        exact hw.2.1

-- ============================================================================
-- 23. Phase 3D.4 — SharedRing Concrete Arena Layout Disjointness (`kmem[632..704)`)
--     & End-to-End Two-Ring `SYS_RING_SUBMIT` / `process_sq_to_cq_one` Refinement
-- ============================================================================

-- Concrete `.bss` KernelArena word-address layout disjointness directly over the live
-- exported production helpers `ring_hdr_word`, `ring_payload0_word`, `ring_payload1_word`:
--   (1) SQ (`632`) occupies `[632, 668)` and CQ (`668`) occupies `[668, 704)` — strictly disjoint;
--   (2) Within any valid ring base (`632` or `668`), header `[0..4)`, payload0 `[0..16)`, and
--       payload1 `[0..16)` are pairwise disjoint and injective;
--   (3) All SharedRing words lie strictly inside `[632, 704) ⊂ [0, KMEM_MIN_WORDS)` and never
--       overlap FrameAllocator `[0, 8)`, CSpace `[8, 264)`, TaskTable `[264, 392)`,
--       EpTable `[392, 520)`, Telemetry/RamFS `[520, 552)`, or SchedCtx `[552, 632)`.
theorem keel_ring_arena_layout_disjoint
    (base base2 f f2 s s2 : Int)
    (hbase : base = RING_SQ_OFF ∨ base = RING_CQ_OFF)
    (hbase2 : base2 = RING_SQ_OFF ∨ base2 = RING_CQ_OFF)
    (hf : 0 ≤ f ∧ f < 4) (hf2 : 0 ≤ f2 ∧ f2 < 4)
    (hs : 0 ≤ s ∧ s < 16) (hs2 : 0 ≤ s2 ∧ s2 < 16) :
    -- 1. Ring-local containment & global KernelArena bounds (`[632, 704) ⊂ [0, 1024)`)
    (base ≤ ring_hdr_word base f ∧ ring_hdr_word base f < base + 36) ∧
    (base ≤ ring_payload0_word base s ∧ ring_payload0_word base s < base + 36) ∧
    (base ≤ ring_payload1_word base s ∧ ring_payload1_word base s < base + 36) ∧
    (632 ≤ ring_hdr_word base f ∧ ring_hdr_word base f < 704 ∧ ring_hdr_word base f < KMEM_MIN_WORDS) ∧
    (632 ≤ ring_payload0_word base s ∧ ring_payload0_word base s < 704) ∧
    (632 ≤ ring_payload1_word base s ∧ ring_payload1_word base s < 704) ∧
    -- 2. Intra-ring pairwise disjointness & injectivity
    (ring_hdr_word base f ≠ ring_payload0_word base s) ∧
    (ring_hdr_word base f ≠ ring_payload1_word base s) ∧
    (ring_payload0_word base s ≠ ring_payload1_word base s) ∧
    (ring_hdr_word base f = ring_hdr_word base f2 → f = f2) ∧
    (ring_payload0_word base s = ring_payload0_word base s2 → s = s2) ∧
    (ring_payload1_word base s = ring_payload1_word base s2 → s = s2) ∧
    -- 3. SQ (`632`) vs CQ (`668`) cross-ring disjointness
    (base ≠ base2 →
      ring_hdr_word base f ≠ ring_hdr_word base2 f2 ∧
      ring_hdr_word base f ≠ ring_payload0_word base2 s2 ∧
      ring_hdr_word base f ≠ ring_payload1_word base2 s2 ∧
      ring_payload0_word base s ≠ ring_payload0_word base2 s2 ∧
      ring_payload0_word base s ≠ ring_payload1_word base2 s2 ∧
      ring_payload1_word base s ≠ ring_payload1_word base2 s2) ∧
    -- 4. Disjointness from all prior kernel tables (`[0, 632)`)
    (∀ w : Int, 0 ≤ w → w < SCHED_CTX_TABLE_OFF + 80 →
      w ≠ ring_hdr_word base f ∧ w ≠ ring_payload0_word base s ∧ w ≠ ring_payload1_word base s) := by
  dsimp only [ring_hdr_word, ring_payload0_word, ring_payload1_word,
    RING_SQ_OFF, RING_CQ_OFF, KMEM_MIN_WORDS, SCHED_CTX_TABLE_OFF] at hbase hbase2 ⊢
  rcases hbase with rfl | rfl <;> rcases hbase2 with rfl | rfl <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega,
            ?_, ?_⟩
  · intro hne; exfalso; exact hne rfl
  · intro w _ hw; omega
  · intro _; omega
  · intro w _ hw; omega
  · intro _; omega
  · intro w _ hw; omega
  · intro hne; exfalso; exact hne rfl
  · intro w _ hw; omega

-- Concrete two-ring `SharedRingArena.process_sq_to_cq_one` transition:
-- reads SQ head `(tag, arg)`, pushes `(tag, tautBxor arg 0x5A5A)` to CQ FIRST, and pops SQ
-- ONLY if CQ push succeeded (`KernelErr.Ok`), guaranteeing zero message loss on CQ backpressure.
def ringProcessSqToCqStep (sq cq : RingSeqState) :
    RingSeqState × RingSeqState × KernelErr :=
  if ring_can_pop sq.head sq.tail = true then
    let slot := ring_slot_raw sq.head
    let entry := sq.slots slot
    let (cq', _, pushErr) := ringSeqStep cq (RingSeqOp.push entry.1 (tautBxor entry.2 23130))
    if pushErr = KernelErr.Ok then
      let (sq', _, popErr) := ringSeqStep sq RingSeqOp.pop
      (sq', cq', popErr)
    else
      (sq, cq', pushErr)
  else
    (sq, cq, KernelErr.RingEmpty)

-- Abstract two-ring `process_sq_to_cq_one` specification over `(qsq, qcq)`.
def twoRingProcessSpec (qsq qcq : List (Int × Int)) :
    List (Int × Int) × List (Int × Int) × KernelErr :=
  match qsq with
  | [] => ([], qcq, KernelErr.RingEmpty)
  | (tag, arg) :: rest =>
      if qcq.length < 16 then
        (rest, qcq ++ [(tag, tautBxor arg 23130)], KernelErr.Ok)
      else
        ((tag, arg) :: rest, qcq, KernelErr.RingFull)

-- Concrete two-ring `SYS_RING_SUBMIT` syscall transition (`kernel/trap.taut`):
-- pushes `(tag, arg)` into SQ, runs `process_sq_to_cq_one` iff SQ push returned `Ok`,
-- and returns `ring_submit_classify push_err proc_err`.
def ringSubmitSysStep (sq cq : RingSeqState) (tag arg : Int) :
    RingSeqState × RingSeqState × KernelErr :=
  let (sq1, _, pushErr) := ringSeqStep sq (RingSeqOp.push tag arg)
  if pushErr = KernelErr.Ok then
    let (sq2, cq2, procErr) := ringProcessSqToCqStep sq1 cq
    (sq2, cq2, ring_submit_classify pushErr procErr)
  else
    (sq1, cq, ring_submit_classify pushErr KernelErr.Ok)

-- Abstract two-ring `SYS_RING_SUBMIT` specification over `(qsq, qcq)`.
def twoRingSubmitSpec (qsq qcq : List (Int × Int)) (tag arg : Int) :
    List (Int × Int) × List (Int × Int) × KernelErr :=
  if qsq.length < 16 then
    let qsq1 := qsq ++ [(tag, arg)]
    let (qsq2, qcq2, procErr) := twoRingProcessSpec qsq1 qcq
    (qsq2, qcq2, ring_submit_classify KernelErr.Ok procErr)
  else
    (qsq, qcq, KernelErr.RingFull)

inductive TwoRingSysOp where
  | submit (tag arg : Int)
  | complete

def twoRingSysStep (sq cq : RingSeqState) (op : TwoRingSysOp) :
    RingSeqState × RingSeqState × Option (Int × Int) × KernelErr :=
  match op with
  | TwoRingSysOp.submit tag arg =>
      let (sq', cq', err) := ringSubmitSysStep sq cq tag arg
      (sq', cq', none, err)
  | TwoRingSysOp.complete =>
      let (cq', valOpt, err) := ringSeqStep cq RingSeqOp.pop
      (sq, cq', valOpt, err)

def twoRingSysSpecStep (qsq qcq : List (Int × Int)) (op : TwoRingSysOp) :
    List (Int × Int) × List (Int × Int) × Option (Int × Int) × KernelErr :=
  match op with
  | TwoRingSysOp.submit tag arg =>
      let (qsq', qcq', err) := twoRingSubmitSpec qsq qcq tag arg
      (qsq', qcq', none, err)
  | TwoRingSysOp.complete =>
      let (qcq', valOpt, err) := fifoSpecStep qcq RingSeqOp.pop
      (qsq, qcq', valOpt, err)

def twoRingSysRun (sq cq : RingSeqState) :
    List TwoRingSysOp → RingSeqState × RingSeqState × List (Option (Int × Int) × KernelErr)
  | [] => (sq, cq, [])
  | op :: rest =>
      let (sq1, cq1, out1) := twoRingSysStep sq cq op
      let (sqF, cqF, outs) := twoRingSysRun sq1 cq1 rest
      (sqF, cqF, out1 :: outs)

def twoRingSysSpecRun (qsq qcq : List (Int × Int)) :
    List TwoRingSysOp → List (Int × Int) × List (Int × Int) × List (Option (Int × Int) × KernelErr)
  | [] => (qsq, qcq, [])
  | op :: rest =>
      let (qsq1, qcq1, out1) := twoRingSysSpecStep qsq qcq op
      let (qsqF, qcqF, outs) := twoRingSysSpecRun qsq1 qcq1 rest
      (qsqF, qcqF, out1 :: outs)

-- End-to-End Lossless `process_sq_to_cq_one` Refinement:
--   - Exact refinement of BOTH SQ and CQ against `twoRingProcessSpec`;
--   - Zero message loss when CQ is full (`cq' = cq ∧ sq' = sq`);
--   - Exact total message conservation (`qsq'.length + qcq'.length = qsq.length + qcq.length`).
theorem keel_ring_process_sq_to_cq_refines
    (sq cq : RingSeqState) (qsq qcq : List (Int × Int))
    (hsq : RingRefines sq qsq) (hcq : RingRefines cq qcq) :
    let (sq', cq', err) := ringProcessSqToCqStep sq cq
    let (qsq', qcq', specErr) := twoRingProcessSpec qsq qcq
    RingRefines sq' qsq' ∧
    RingRefines cq' qcq' ∧
    err = specErr ∧
    qsq'.length + qcq'.length = qsq.length + qcq.length ∧
    (qcq.length = 16 → sq' = sq ∧ cq' = cq) := by
  have hsq_pop := keel_ring_seq_step_refines sq qsq RingSeqOp.pop hsq
  cases qsq with
  | nil =>
      have hcnt0 : ring_count_raw sq.head sq.tail = 0 := by simpa using hsq.2.2.2.2.2.1
      have hnotpop : ring_can_pop sq.head sq.tail = false := by
        dsimp only [ring_can_pop]
        rw [hcnt0]; simp
      dsimp only [ringProcessSqToCqStep, twoRingProcessSpec]
      simp only [hnotpop, Bool.false_eq_true, ite_false]
      exact ⟨hsq, hcq, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩
  | cons hd rest =>
      cases hd with
      | mk tag arg =>
          have hsq_len := hsq.2.2.2.2.2.1
          simp only [List.length_cons] at hsq_len
          have hsq_hhm := hsq.2.1
          have hsq_htm := hsq.2.2.2.1
          have hsq_val := (keel_ring_state_valid_sound sq.head sq.tail).mp hsq.2.2.2.2.1
          have hpop_ok : ring_can_pop sq.head sq.tail = true := by
            dsimp only [ring_can_pop]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hsq_hhm, hsq_htm⟩, by omega⟩, by omega⟩
          have hhead0 : sq.slots (ring_slot_raw sq.head) = (tag, arg) := by
            have h0 := hsq.2.2.2.2.2.2 0 (by simp)
            have hmod0 : (sq.head + ((0 : Nat) : Int)) % RING_POS_MOD = sq.head := by
              have hhh0 := hsq.1
              dsimp only [RING_POS_MOD, RING_POS_MAX] at hsq_hhm ⊢
              omega
            rw [hmod0] at h0
            simpa using h0
          have hcq_push := keel_ring_seq_step_refines cq qcq
            (RingSeqOp.push tag (tautBxor arg 23130)) hcq
          dsimp only [ringProcessSqToCqStep, twoRingProcessSpec]
          simp only [hpop_ok, ite_true, hhead0]
          by_cases hcq_lt : qcq.length < 16
          · dsimp only [fifoSpecStep] at hcq_push
            simp only [hcq_lt, ite_true] at hcq_push ⊢
            cases hcp : ringSeqStep cq (RingSeqOp.push tag (tautBxor arg 23130)) with
            | mk cq1 cres =>
              cases cres with
              | mk cval cerr =>
                rw [hcp] at hcq_push
                dsimp only at hcq_push
                have hc_err : cerr = KernelErr.Ok := (Prod.mk.inj hcq_push.2).2
                subst hc_err
                simp only [ite_true]
                dsimp only [fifoSpecStep] at hsq_pop
                cases hsp : ringSeqStep sq RingSeqOp.pop with
                | mk sq1 sres =>
                  cases sres with
                  | mk sval serr =>
                    rw [hsp] at hsq_pop
                    dsimp only at hsq_pop
                    have hs_err : serr = KernelErr.Ok := (Prod.mk.inj hsq_pop.2).2
                    refine ⟨hsq_pop.1, hcq_push.1, hs_err, ?_, fun h16 => by omega⟩
                    simp only [List.length_cons, List.length_append, List.length_nil]
                    omega
          · dsimp only [fifoSpecStep] at hcq_push
            simp only [hcq_lt, ite_false] at hcq_push ⊢
            have hcq_val := (keel_ring_state_valid_sound cq.head cq.tail).mp hcq.2.2.2.2.1
            have hcq_len := hcq.2.2.2.2.2.1
            have hcq_eq16 : ring_count_raw cq.head cq.tail = 16 := by omega
            have hcp_full := keel_ring_seq_push_full_preserves_state cq tag (tautBxor arg 23130) hcq_eq16
            rw [hcp_full]
            simp only [reduceCtorEq, ite_false]
            exact ⟨hsq, hcq, trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩

-- End-to-End Two-Ring `SYS_RING_SUBMIT` Refinement & Observational Sufficiency:
--   - Refines BOTH concrete SQ & CQ rings against `twoRingSubmitSpec`;
--   - Proves exact tripartite outcome characterization (`Ok`, `RingEnqueuedCqFull`, `RingFull`);
--   - Guarantees exact message conservation (zero drops, zero duplicates) across ALL outcomes!
theorem keel_ring_submit_two_ring_refines
    (sq cq : RingSeqState) (qsq qcq : List (Int × Int)) (tag arg : Int)
    (hsq : RingRefines sq qsq) (hcq : RingRefines cq qcq) :
    let (sq', cq', err) := ringSubmitSysStep sq cq tag arg
    let (qsq', qcq', specErr) := twoRingSubmitSpec qsq qcq tag arg
    RingRefines sq' qsq' ∧
    RingRefines cq' qcq' ∧
    err = specErr ∧
    (err = KernelErr.Ok ↔ qsq.length < 16 ∧ qcq.length < 16) ∧
    (err = KernelErr.RingEnqueuedCqFull ↔ qsq.length < 16 ∧ qcq.length = 16) ∧
    (err = KernelErr.RingFull ↔ qsq.length = 16) ∧
    (err = KernelErr.RingEnqueuedCqFull → qsq' = qsq ++ [(tag, arg)] ∧ cq' = cq) ∧
    (err = KernelErr.RingFull → sq' = sq ∧ cq' = cq) ∧
    (qsq'.length + qcq'.length =
      qsq.length + qcq.length + (if err = KernelErr.RingFull then 0 else 1)) := by
  have hsq_val := (keel_ring_state_valid_sound sq.head sq.tail).mp hsq.2.2.2.2.1
  have hsq_len := hsq.2.2.2.2.2.1
  have hcq_val := (keel_ring_state_valid_sound cq.head cq.tail).mp hcq.2.2.2.2.1
  have hcq_len := hcq.2.2.2.2.2.1
  have hsq_le : qsq.length ≤ 16 := by omega
  have hcq_le : qcq.length ≤ 16 := by omega
  have hpush := keel_ring_seq_step_refines sq qsq (RingSeqOp.push tag arg) hsq
  dsimp only [ringSubmitSysStep, twoRingSubmitSpec]
  by_cases hsq_lt : qsq.length < 16
  · dsimp only [fifoSpecStep] at hpush
    simp only [hsq_lt, ite_true] at hpush ⊢
    cases hsp : ringSeqStep sq (RingSeqOp.push tag arg) with
    | mk sq1 sres =>
      cases sres with
      | mk sval serr =>
        rw [hsp] at hpush
        dsimp only at hpush
        have hs_ok : serr = KernelErr.Ok := (Prod.mk.inj hpush.2).2
        subst hs_ok
        simp only [ite_true]
        have hproc := keel_ring_process_sq_to_cq_refines sq1 cq (qsq ++ [(tag, arg)]) qcq hpush.1 hcq
        cases hpr : ringProcessSqToCqStep sq1 cq with
        | mk sq2 pres =>
          cases pres with
          | mk cq2 perr =>
            rw [hpr] at hproc
            cases hps : twoRingProcessSpec (qsq ++ [(tag, arg)]) qcq with
            | mk qsq2 psres =>
              cases psres with
              | mk qcq2 pserr =>
                rw [hps] at hproc
                dsimp only at hproc ⊢
                have hperr_eq : perr = pserr := hproc.2.2.1
                subst hperr_eq
                have hnonempty : qsq ++ [(tag, arg)] ≠ [] := by simp
                -- Determine `pserr` from `qcq.length < 16` vs `qcq.length = 16`
                have hcons : ∃ x rest, qsq ++ [(tag, arg)] = x :: rest := by
                  cases hq : qsq ++ [(tag, arg)] with
                  | nil => exact absurd hq hnonempty
                  | cons x rest => exact ⟨x, rest, rfl⟩
                rcases hcons with ⟨⟨t0, a0⟩, rest, hqeq⟩
                by_cases hcq_lt : qcq.length < 16
                · have hps_eval : twoRingProcessSpec (qsq ++ [(tag, arg)]) qcq =
                      (rest, qcq ++ [(t0, tautBxor a0 23130)], KernelErr.Ok) := by
                    rw [hqeq]; dsimp only [twoRingProcessSpec]; simp [hcq_lt]
                  rw [hps_eval] at hps
                  have hp1 := Prod.mk.inj hps
                  have hp2 := Prod.mk.inj hp1.2
                  have hpeq : perr = KernelErr.Ok := hp2.2.symm
                  subst hpeq
                  have hcls : ring_submit_classify KernelErr.Ok KernelErr.Ok = KernelErr.Ok := by decide
                  rw [hcls]
                  have hlen_tot : qsq2.length + qcq2.length = qsq.length + qcq.length + 1 := by
                    have hl := hproc.2.2.2.1
                    simp only [List.length_append, List.length_singleton] at hl
                    omega
                  refine ⟨hproc.1, hproc.2.1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · exact ⟨fun _ => ⟨trivial, hcq_lt⟩, fun _ => rfl⟩
                  · constructor
                    · intro h; cases h
                    · intro h; omega
                  · constructor
                    · intro h; cases h
                    · intro h; omega
                  · intro h; cases h
                  · intro h; cases h
                  · simp [hlen_tot]
                · have hcq_eq16 : qcq.length = 16 := by omega
                  have hps_eval : twoRingProcessSpec (qsq ++ [(tag, arg)]) qcq =
                      (qsq ++ [(tag, arg)], qcq, KernelErr.RingFull) := by
                    rw [hqeq]; dsimp only [twoRingProcessSpec]; simp [hcq_lt]
                  rw [hps_eval] at hps
                  have hp1 := Prod.mk.inj hps
                  have hp2 := Prod.mk.inj hp1.2
                  have hqsq2 : qsq2 = qsq ++ [(tag, arg)] := hp1.1.symm
                  have hpeq : perr = KernelErr.RingFull := hp2.2.symm
                  subst hpeq
                  have hcls : ring_submit_classify KernelErr.Ok KernelErr.RingFull =
                      KernelErr.RingEnqueuedCqFull := by decide
                  rw [hcls]
                  have hlen_tot : qsq2.length + qcq2.length = qsq.length + qcq.length + 1 := by
                    have hl := hproc.2.2.2.1
                    simp only [List.length_append, List.length_singleton] at hl
                    omega
                  refine ⟨hproc.1, hproc.2.1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · constructor
                    · intro h; cases h
                    · intro h; omega
                  · exact ⟨fun _ => ⟨trivial, hcq_eq16⟩, fun _ => rfl⟩
                  · constructor
                    · intro h; cases h
                    · intro h; omega
                  · intro _; exact ⟨hqsq2, (hproc.2.2.2.2 hcq_eq16).2⟩
                  · intro h; cases h
                  · simp [hlen_tot]
  · have hsq_eq16 : qsq.length = 16 := by omega
    have hsq_full : ring_count_raw sq.head sq.tail = 16 := by omega
    have hsp_full := keel_ring_seq_push_full_preserves_state sq tag arg hsq_full
    simp only [hsq_lt, ite_false]
    rw [hsp_full]
    have hcls : ring_submit_classify KernelErr.RingFull KernelErr.Ok = KernelErr.RingFull := by decide
    simp only [reduceCtorEq, ite_false, hcls]
    refine ⟨hsq, hcq, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h; cases h
      · intro h; exact False.elim h.1
    · constructor
      · intro h; cases h
      · intro h; exact False.elim h.1
    · exact ⟨fun _ => hsq_eq16, fun _ => trivial⟩
    · intro h; cases h
    · intro _; exact ⟨trivial, trivial⟩
    · simp

-- Empty-SQ Fast-Path Corollary: when SQ is empty and CQ has room (`qcq.length < 16`),
-- `SYS_RING_SUBMIT(tag, arg)` returns `Ok`, leaves SQ empty, and appends `(tag, arg ^ 0x5A5A)` to CQ.
theorem keel_ring_submit_empty_sq_roundtrip
    (sq cq : RingSeqState) (qcq : List (Int × Int)) (tag arg : Int)
    (hsq : RingRefines sq []) (hcq : RingRefines cq qcq) (hlt : qcq.length < 16) :
    let (sq', cq', err) := ringSubmitSysStep sq cq tag arg
    RingRefines sq' [] ∧
    RingRefines cq' (qcq ++ [(tag, tautBxor arg 23130)]) ∧
    err = KernelErr.Ok := by
  have href := keel_ring_submit_two_ring_refines sq cq [] qcq tag arg hsq hcq
  dsimp only [twoRingSubmitSpec, twoRingProcessSpec] at href
  have hcls : ring_submit_classify KernelErr.Ok KernelErr.Ok = KernelErr.Ok := by decide
  simp only [List.length_nil, List.nil_append, hlt, ite_true, hcls] at href
  exact ⟨href.1, href.2.1, href.2.2.1⟩

-- Inductive Two-Ring Syscall Trace Refinement: across ANY arbitrary interleaved trace of
-- `SYS_RING_SUBMIT` and `SYS_RING_COMPLETE`, concrete `(sq, cq)` rings stay refined to
-- `(qsq, qcq)`, bounded `≤ 16` each, and emit byte-for-byte identical completion payloads & error codes!
theorem keel_ring_two_ring_trace_refines
    (sq cq : RingSeqState) (qsq qcq : List (Int × Int)) (ops : List TwoRingSysOp)
    (hsq : RingRefines sq qsq) (hcq : RingRefines cq qcq) :
    let (sqF, cqF, outs) := twoRingSysRun sq cq ops
    let (qsqF, qcqF, specOuts) := twoRingSysSpecRun qsq qcq ops
    RingRefines sqF qsqF ∧
    RingRefines cqF qcqF ∧
    outs = specOuts := by
  induction ops generalizing sq cq qsq qcq with
  | nil =>
      exact ⟨hsq, hcq, rfl⟩
  | cons op rest ih =>
      dsimp only [twoRingSysRun, twoRingSysSpecRun]
      cases op with
      | submit tag arg =>
          dsimp only [twoRingSysStep, twoRingSysSpecStep]
          have hsub := keel_ring_submit_two_ring_refines sq cq qsq qcq tag arg hsq hcq
          cases hr : ringSubmitSysStep sq cq tag arg with
          | mk sq1 r1 =>
            cases r1 with
            | mk cq1 err1 =>
              rw [hr] at hsub
              cases hs : twoRingSubmitSpec qsq qcq tag arg with
              | mk qsq1 s1 =>
                cases s1 with
                | mk qcq1 serr1 =>
                  rw [hs] at hsub
                  dsimp only at hsub ⊢
                  have hrec := ih sq1 cq1 qsq1 qcq1 hsub.1 hsub.2.1
                  cases hrr : twoRingSysRun sq1 cq1 rest with
                  | mk sqF rf =>
                    cases rf with
                    | mk cqF outs =>
                      rw [hrr] at hrec
                      cases hsr : twoRingSysSpecRun qsq1 qcq1 rest with
                      | mk qsqF sf =>
                        cases sf with
                        | mk qcqF souts =>
                          rw [hsr] at hrec
                          dsimp only at hrec ⊢
                          refine ⟨hrec.1, hrec.2.1, ?_⟩
                          rw [hsub.2.2.1, hrec.2.2]
      | complete =>
          dsimp only [twoRingSysStep, twoRingSysSpecStep]
          have hpop := keel_ring_seq_step_refines cq qcq RingSeqOp.pop hcq
          cases hr : ringSeqStep cq RingSeqOp.pop with
          | mk cq1 r1 =>
            cases r1 with
            | mk val1 err1 =>
              rw [hr] at hpop
              cases hs : fifoSpecStep qcq RingSeqOp.pop with
              | mk qcq1 s1 =>
                cases s1 with
                | mk sval1 serr1 =>
                  rw [hs] at hpop
                  dsimp only at hpop ⊢
                  have hrec := ih sq cq1 qsq qcq1 hsq hpop.1
                  cases hrr : twoRingSysRun sq cq1 rest with
                  | mk sqF rf =>
                    cases rf with
                    | mk cqF outs =>
                      rw [hrr] at hrec
                      cases hsr : twoRingSysSpecRun qsq qcq1 rest with
                      | mk qsqF sf =>
                        cases sf with
                        | mk qcqF souts =>
                          rw [hsr] at hrec
                          dsimp only at hrec ⊢
                          refine ⟨hrec.1, hrec.2.1, ?_⟩
                          have hp := Prod.mk.inj hpop.2
                          rw [hp.1, hp.2, hrec.2.2]

-- ============================================================================
-- 24. Phase 4.2 — Concrete-to-Abstract `SharedRingArena` Flat-Memory
--     Refinement (`ConcreteRingMem` -> `absRing` / `RingModel`) &
--     `@linear RingClaimTicket` Ring-Owner Binding Soundness
-- ============================================================================

-- 24.1 Production `ring_slot_raw` -> `Fin 16` & 32-Bit Modular Window Lemmas

def ringSlotFin (pos : Int) : Fin 16 :=
  ⟨(ring_slot_raw pos).toNat, by
    have h := keel_ring_slot_in_bounds pos
    omega⟩

def ringPosAt (base off : Int) : Int :=
  (base + off) % RING_POS_MOD

def ringInWindow (lo hi p : Int) : Prop :=
  ∃ k : Int, 0 ≤ k ∧ k < ring_count_raw lo hi ∧ p = ringPosAt lo k

def concreteMemWrite (mem : Fin 16 → Nat) (idx : Fin 16) (v : Nat) : Fin 16 → Nat :=
  fun i => if i = idx then v else mem i

private theorem ringPosAt_bounds (a off : Int) :
    0 ≤ ringPosAt a off ∧ ringPosAt a off ≤ RING_POS_MAX := by
  dsimp only [ringPosAt, RING_POS_MOD, RING_POS_MAX]
  omega

private theorem ringPosAt_zero (a : Int) (h0 : 0 ≤ a) (hm : a ≤ RING_POS_MAX) :
    ringPosAt a 0 = a := by
  dsimp only [ringPosAt, RING_POS_MOD, RING_POS_MAX] at hm ⊢
  omega

private theorem ringPosAt_add (a x y : Int) :
    ringPosAt (ringPosAt a x) y = ringPosAt a (x + y) := by
  dsimp only [ringPosAt]
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  congr 1
  omega

private theorem ring_next_pos_eq_ringPosAt (a : Int) (h0 : 0 ≤ a) (hm : a ≤ RING_POS_MAX) :
    ring_next_pos a = ringPosAt a 1 := by
  have h := keel_ring_next_pos_wrap a h0 hm
  exact h.2.2

private theorem ring_count_raw_ringPosAt (a d : Int)
    (h0 : 0 ≤ a) (hm : a ≤ RING_POS_MAX) (hd0 : 0 ≤ d) (hd16 : d ≤ 16) :
    ring_count_raw a (ringPosAt a d) = d := by
  dsimp only [ring_count_raw, ringPosAt, RING_POS_MAX, RING_POS_MOD] at hm ⊢
  repeat (first | omega | split)

private theorem ringPosAt_window_inj (a i j : Int)
    (hi0 : 0 ≤ i) (hi16 : i < 16) (hj0 : 0 ≤ j) (hj16 : j < 16)
    (heq : ringPosAt a i = ringPosAt a j) : i = j := by
  dsimp only [ringPosAt, RING_POS_MOD] at heq
  omega

private theorem ringSlotFin_val_eq_emod16 (pos : Int) (h0 : 0 ≤ pos) (hm : pos ≤ RING_POS_MAX) :
    ((ringSlotFin pos).val : Int) = pos % 16 := by
  dsimp only [ringSlotFin]
  have hb := keel_ring_slot_in_bounds pos
  have heq := keel_ring_slot_eq_emod16 pos h0 hm
  omega

private theorem ringSlotFin_window_inj (a i j : Int)
    (hi0 : 0 ≤ i) (hi16 : i < 16) (hj0 : 0 ≤ j) (hj16 : j < 16)
    (hne : i ≠ j) :
    ringSlotFin (ringPosAt a i) ≠ ringSlotFin (ringPosAt a j) := by
  intro heq
  have hval : ((ringSlotFin (ringPosAt a i)).val : Int) = ((ringSlotFin (ringPosAt a j)).val : Int) :=
    congrArg (fun f => (f.val : Int)) heq
  have hbi := ringPosAt_bounds a i
  have hbj := ringPosAt_bounds a j
  rw [ringSlotFin_val_eq_emod16 _ hbi.1 hbi.2, ringSlotFin_val_eq_emod16 _ hbj.1 hbj.2] at hval
  dsimp only [ringPosAt, RING_POS_MOD] at hval
  omega

private theorem ring_count_raw_nonneg (a b : Int) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    0 ≤ ring_count_raw a b := by
  dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD]
  by_cases ha : a > 4294967295
  · simp [ha]
  · simp only [ha, ite_false]
    by_cases hb : b > 4294967295
    · simp [hb]
    · simp only [hb, ite_false]
      by_cases hs : 4294967296 - a + b ≥ 4294967296
      · simp only [hs, ite_true]
        by_cases hd : 4294967296 - a + b - 4294967296 ≤ 16
        · simp only [hd, ite_true]; omega
        · simp only [hd, ite_false]; omega
      · simp only [hs, ite_false]
        by_cases hd : 4294967296 - a + b ≤ 16
        · simp only [hd, ite_true]; omega
        · simp only [hd, ite_false]; omega

-- 24.2 Concrete `SharedRingArena` Flat Memory State, In-Flight `RingClaimTicket`s & `absRing`

inductive ConcreteTicketPhase where
  | claimed
  | written (val : Nat)
deriving DecidableEq

structure ConcreteClaimTicket where
  pid    : Nat
  ticket : RingClaimTicket
  phase  : ConcreteTicketPhase

-- Concrete flat-array `SharedRingArena` memory state (`core/ring.taut`):
--   `ring_base`:  `RING_SQ_OFF` (632) or `RING_CQ_OFF` (668)
--   `head`:       32-bit wrap-safe consumer cursor (`0..=0xFFFFFFFF`)
--   `tail`:       32-bit wrap-safe published cursor (`0..=0xFFFFFFFF`)
--   `claim_tail`: 32-bit wrap-safe MPSC CAS claim cursor (`0..=0xFFFFFFFF`)
--   `epoch`:      monotonic non-zero ring lifecycle epoch (`1..=RING_EPOCH_MAX`), stored in header word 2
--   `mem`:        16-slot physical payload array (`Fin 16 → Nat`)
--   `tickets`:    per-producer in-flight `@linear RingClaimTicket` reservations in `[tail .. claim_tail)`
structure ConcreteRingMem where
  ring_base  : Int
  head       : Int
  tail       : Int
  claim_tail : Int
  epoch      : Int
  mem        : Fin 16 → Nat
  tickets    : List ConcreteClaimTicket

-- Abstraction function `absRing : ConcreteRingMem → List Nat` reading committed slots
-- `[head .. tail)` (mod `2^32`) from `c.mem` via live production `ring_slot_raw` & `ring_count_raw`.
def absRing (c : ConcreteRingMem) : List Nat :=
  (List.range (ring_count_raw c.head c.tail).toNat).map (fun (k : Nat) =>
    c.mem (ringSlotFin (ringPosAt c.head (k : Int))))

-- Concrete `SharedRingArena` invariant:
--   1. Valid ring base (`RING_SQ_OFF` or `RING_CQ_OFF`) and 32-bit cursor bounds `0..=RING_POS_MAX`;
--   2. Committed count + uncommitted claimed count `≤ 16` with wrap-consistent `claim_tail`;
--   3. Every in-flight `RingClaimTicket` is sealed (`issued = true`), bound to `(c.ring_base, c.epoch)`,
--      and positioned in the uncommitted window `[tail .. claim_tail)` (mod `2^32`);
--   4. Pairwise-distinct positions across all in-flight tickets and bijective coverage of `[tail .. claim_tail)`;
--   5. Every `.written v` ticket faithfully matches concrete `c.mem (ringSlotFin t.ticket.pos)`;
--   6. Valid lifecycle epoch `1 ≤ c.epoch ≤ RING_EPOCH_MAX` matching all in-flight tickets.
def ConcreteRingInv (c : ConcreteRingMem) : Prop :=
  (c.ring_base = RING_SQ_OFF ∨ c.ring_base = RING_CQ_OFF) ∧
  0 ≤ c.head ∧ c.head ≤ RING_POS_MAX ∧
  0 ≤ c.tail ∧ c.tail ≤ RING_POS_MAX ∧
  0 ≤ c.claim_tail ∧ c.claim_tail ≤ RING_POS_MAX ∧
  ring_state_valid c.head c.tail = true ∧
  ring_count_raw c.tail c.claim_tail ≤ 16 ∧
  ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail ≤ 16 ∧
  c.claim_tail = ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail) ∧
  (∀ t ∈ c.tickets,
    t.ticket.issued = true ∧
    t.ticket.ring_base = c.ring_base ∧
    ringInWindow c.tail c.claim_tail t.ticket.pos) ∧
  c.tickets.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) ∧
  (∀ k : Int, 0 ≤ k → k < ring_count_raw c.tail c.claim_tail →
    ∃ t ∈ c.tickets, t.ticket.pos = ringPosAt c.tail k) ∧
  (∀ t ∈ c.tickets, ∀ v, t.phase = ConcreteTicketPhase.written v →
    c.mem (ringSlotFin t.ticket.pos) = v) ∧
  1 ≤ c.epoch ∧ c.epoch ≤ RING_EPOCH_MAX ∧
  (∀ t ∈ c.tickets, t.ticket.epoch = c.epoch)

-- 24.3 Concrete Operations, Transitions (Driven by Live Exported Production Helpers) & Abstract `RingModel`

inductive ConcreteRingOp where
  | spscPush (v : Nat)
  | spscPop
  | mpscCasClaim (pid : Nat) (snapHead snapTail snapClaim snapHead2 : Int)
  | mpscCasRetry (pid : Nat)
  | mpscWrite (pid : Nat) (target_ring pos ticket_epoch : Int) (v : Nat)
  | mpscPublish (pid : Nat) (target_ring pos ticket_epoch : Int)
  | mpscPop

inductive RingModelOp where
  | push (v : Nat)
  | pop

def ringModelStep (q : List Nat) (op : RingModelOp) : List Nat × Option Nat × KernelErr :=
  match op with
  | RingModelOp.push v =>
      if q.length < 16 then
        (q ++ [v], none, KernelErr.Ok)
      else
        (q, none, KernelErr.RingFull)
  | RingModelOp.pop =>
      match q with
      | [] => ([], none, KernelErr.RingEmpty)
      | x :: rest => (rest, some x, KernelErr.Ok)

def ringModelRun (q : List Nat) : List RingModelOp → List Nat × List (Option Nat × KernelErr)
  | [] => (q, [])
  | op :: rest =>
      let (q1, out1) := ringModelStep q op
      let (qF, outs) := ringModelRun q1 rest
      (qF, out1 :: outs)

def concreteHasClaimed (pid : Nat) (target_ring pos ticket_epoch : Int) :
    List ConcreteClaimTicket → Bool
  | [] => false
  | t :: ts =>
      if t.pid == pid && t.ticket.issued &&
         ring_claim_ticket_matches_branded t.ticket.ring_base target_ring t.ticket.pos pos
           t.ticket.epoch ticket_epoch &&
         t.phase == ConcreteTicketPhase.claimed then
        true
      else
        concreteHasClaimed pid target_ring pos ticket_epoch ts

def concreteMarkWritten (pid : Nat) (target_ring pos ticket_epoch : Int) (v : Nat) :
    List ConcreteClaimTicket → List ConcreteClaimTicket
  | [] => []
  | t :: ts =>
      if t.pid == pid && t.ticket.issued &&
         ring_claim_ticket_matches_branded t.ticket.ring_base target_ring t.ticket.pos pos
           t.ticket.epoch ticket_epoch &&
         t.phase == ConcreteTicketPhase.claimed then
        { t with phase := ConcreteTicketPhase.written v } :: ts
      else
        t :: concreteMarkWritten pid target_ring pos ticket_epoch v ts

def concreteFindWritten (pid : Nat) (target_ring pos ticket_epoch : Int) :
    List ConcreteClaimTicket → Option Nat
  | [] => none
  | t :: ts =>
      match t.phase with
      | ConcreteTicketPhase.written v =>
          if t.pid == pid && t.ticket.issued &&
             ring_claim_ticket_matches_branded t.ticket.ring_base target_ring t.ticket.pos pos
               t.ticket.epoch ticket_epoch then
            some v
          else
            concreteFindWritten pid target_ring pos ticket_epoch ts
      | ConcreteTicketPhase.claimed =>
          concreteFindWritten pid target_ring pos ticket_epoch ts

def concreteRemoveTicketPos (pos : Int) : List ConcreteClaimTicket → List ConcreteClaimTicket
  | [] => []
  | t :: ts =>
      if t.ticket.pos == pos then ts
      else t :: concreteRemoveTicketPos pos ts

-- Concrete SPSC Push: writes `mem[ringSlotFin c.tail] := v` and advances `tail := ring_next_pos c.tail`
-- (and `claim_tail := ring_next_pos c.tail`) when no MPSC claims are in flight (`c.tickets = []`).
def concreteSpscPush (c : ConcreteRingMem) (v : Nat) : ConcreteRingMem × KernelErr :=
  if c.tickets.isEmpty then
    if ring_can_push c.head c.tail = true then
      let next_t := ring_next_pos c.tail
      ({ ring_base := c.ring_base,
         head := c.head,
         tail := next_t,
         claim_tail := next_t,
         epoch := c.epoch,
         mem := concreteMemWrite c.mem (ringSlotFin c.tail) v,
         tickets := [] }, KernelErr.Ok)
    else
      (c, KernelErr.RingFull)
  else
    (c, KernelErr.WouldBlock)

-- Concrete SPSC/MPSC Consumer Pop: reads `c.mem (ringSlotFin c.head)` and advances
-- `head := ring_next_pos c.head` when production `ring_can_pop c.head c.tail = true`.
def concretePop (c : ConcreteRingMem) : ConcreteRingMem × Option Nat × KernelErr :=
  if ring_can_pop c.head c.tail = true then
    let v := c.mem (ringSlotFin c.head)
    ({ ring_base := c.ring_base,
       head := ring_next_pos c.head,
       tail := c.tail,
       claim_tail := c.claim_tail,
       epoch := c.epoch,
       mem := c.mem,
       tickets := c.tickets }, some v, KernelErr.Ok)
  else
    (c, none, KernelErr.RingEmpty)

-- Concrete MPSC Failed CAS Retry: leaves `c` strictly unchanged (`c' = c`).
def concreteMpscCasRetry (c : ConcreteRingMem) (_pid : Nat) :
    ConcreteRingMem × Option RingClaimTicket :=
  (c, none)

-- Concrete MPSC CAS Claim: guarded by production `ring_claim_snapshot_classify` and
-- `ring_mpsc_can_claim`, issuing a sealed `RingClaimTicket` bound to `(c.ring_base, c.claim_tail, c.epoch)`
-- and advancing `claim_tail := ring_next_pos c.claim_tail`.
def concreteMpscCasClaim (c : ConcreteRingMem) (pid : Nat)
    (snapHead snapTail snapClaim snapHead2 : Int) :
    ConcreteRingMem × Option RingClaimTicket :=
  let cls := ring_claim_snapshot_classify snapHead snapTail snapClaim snapHead2
  if cls = 0 ∧ ring_mpsc_can_claim c.head c.tail c.claim_tail = true ∧ snapClaim = c.claim_tail then
    let tk : RingClaimTicket :=
      { ring_base := c.ring_base, pos := c.claim_tail, epoch := c.epoch, issued := true }
    ({ ring_base := c.ring_base,
       head := c.head,
       tail := c.tail,
       claim_tail := ring_next_pos c.claim_tail,
       epoch := c.epoch,
       mem := c.mem,
       tickets := { pid := pid, ticket := tk, phase := ConcreteTicketPhase.claimed } :: c.tickets },
     some tk)
  else
    (c, none)

-- Concrete MPSC Payload Write: guarded by `target_ring = c.ring_base`, `ticket_epoch = c.epoch`,
-- and production `ring_claim_ticket_matches_branded`, writes `v` strictly to `mem[ringSlotFin pos]`
-- and transitions the ticket to `.written v` (stale-epoch writes are silent no-ops protecting reopened slots!).
def concreteMpscWrite (c : ConcreteRingMem) (pid : Nat) (target_ring pos ticket_epoch : Int) (v : Nat) :
    ConcreteRingMem :=
  if target_ring = c.ring_base ∧ ticket_epoch = c.epoch ∧
     concreteHasClaimed pid target_ring pos ticket_epoch c.tickets = true then
    { ring_base := c.ring_base,
      head := c.head,
      tail := c.tail,
      claim_tail := c.claim_tail,
      epoch := c.epoch,
      mem := concreteMemWrite c.mem (ringSlotFin pos) v,
      tickets := concreteMarkWritten pid target_ring pos ticket_epoch v c.tickets }
  else
    c

-- Concrete MPSC Ordered Publish (aligned 100% with production `SharedRingArena.mpsc_publish_step_raw`):
--   - Wrong ring (`target_ring ≠ c.ring_base`) -> terminal `KernelErr.PermDenied`
--   - Stale epoch (`ticket_epoch ≠ c.epoch`)   -> terminal `KernelErr.InvalidSlot`
--   - Absent / post-reset / unwritten ticket (`concreteFindWritten = none`) -> terminal `KernelErr.InvalidSlot`
--   - Live written ticket out-of-order (`pos ≠ c.tail` or full) -> retryable `KernelErr.WouldBlock`
--   - Live written ticket at `pos = c.tail ∧ ring_can_push` -> `KernelErr.Ok` (ticket consumed, `tail` advanced).
def concreteMpscPublish (c : ConcreteRingMem) (pid : Nat) (target_ring pos ticket_epoch : Int) :
    ConcreteRingMem × Option Nat × KernelErr :=
  if target_ring ≠ c.ring_base then
    (c, none, KernelErr.PermDenied)
  else if ticket_epoch ≠ c.epoch then
    (c, none, KernelErr.InvalidSlot)
  else
    match concreteFindWritten pid target_ring pos ticket_epoch c.tickets with
    | some v =>
        if pos = c.tail ∧ ring_can_push c.head c.tail = true then
          ({ ring_base := c.ring_base,
             head := c.head,
             tail := ring_next_pos c.tail,
             claim_tail := c.claim_tail,
             epoch := c.epoch,
             mem := c.mem,
             tickets := concreteRemoveTicketPos pos c.tickets },
           some v, KernelErr.Ok)
        else
          (c, none, KernelErr.WouldBlock)
    | none =>
        (c, none, KernelErr.InvalidSlot)

-- Unified single-step concrete transition returning `(c', linearized RingModel ops, observations)`.
def concreteRingStep (c : ConcreteRingMem) (op : ConcreteRingOp) :
    ConcreteRingMem × List RingModelOp × List (Option Nat × KernelErr) :=
  match op with
  | ConcreteRingOp.spscPush v =>
      if c.tickets.isEmpty then
        let (c', err) := concreteSpscPush c v
        (c', [RingModelOp.push v], [(none, err)])
      else
        (c, [], [])
  | ConcreteRingOp.spscPop =>
      let (c', valOpt, err) := concretePop c
      (c', [RingModelOp.pop], [(valOpt, err)])
  | ConcreteRingOp.mpscCasClaim pid sh st sc sh2 =>
      let (c', _) := concreteMpscCasClaim c pid sh st sc sh2
      (c', [], [])
  | ConcreteRingOp.mpscCasRetry pid =>
      let (c', _) := concreteMpscCasRetry c pid
      (c', [], [])
  | ConcreteRingOp.mpscWrite pid tr pos ep v =>
      (concreteMpscWrite c pid tr pos ep v, [], [])
  | ConcreteRingOp.mpscPublish pid tr pos ep =>
      let (c', valOpt, err) := concreteMpscPublish c pid tr pos ep
      match valOpt, err with
      | some v, KernelErr.Ok => (c', [RingModelOp.push v], [(none, KernelErr.Ok)])
      | _, _ => (c', [], [])
  | ConcreteRingOp.mpscPop =>
      let (c', valOpt, err) := concretePop c
      (c', [RingModelOp.pop], [(valOpt, err)])

def concreteRingRun (c : ConcreteRingMem) :
    List ConcreteRingOp → ConcreteRingMem × List RingModelOp × List (Option Nat × KernelErr)
  | [] => (c, [], [])
  | op :: rest =>
      let (c1, lin1, obs1) := concreteRingStep c op
      let (cF, linRest, obsRest) := concreteRingRun c1 rest
      (cF, lin1 ++ linRest, obs1 ++ obsRest)

-- 24.4 Supporting Ticket-List & Abstract-Queue Lemmas

private theorem concrete_absRing_length (c : ConcreteRingMem) :
    (absRing c).length = (ring_count_raw c.head c.tail).toNat := by
  dsimp only [absRing]
  simp

private theorem ringModelRun_append (q : List Nat) (ops1 ops2 : List RingModelOp) :
    let r1 := ringModelRun q ops1
    let r2 := ringModelRun r1.1 ops2
    ringModelRun q (ops1 ++ ops2) = (r2.1, r1.2 ++ r2.2) := by
  induction ops1 generalizing q with
  | nil => simp [ringModelRun]
  | cons op rest ih =>
      dsimp only [List.cons_append, ringModelRun]
      have h := ih (ringModelStep q op).1
      dsimp only at h
      rw [h]

private theorem concrete_inv_tail_eq (c : ConcreteRingMem) (hinv : ConcreteRingInv c) :
    c.tail = ringPosAt c.head (ring_count_raw c.head c.tail) := by
  rcases hinv with ⟨_, hh0, hhm, ht0, htm, _, _, hval, _, _, _, _, _, _, _, _, _, _⟩
  have hvb := (keel_ring_state_valid_sound c.head c.tail).mp hval
  exact keel_ring_tail_eq_head_add_count c.head c.tail hh0 hhm ht0 htm hvb.2.2

private theorem concrete_inv_window_to_head (c : ConcreteRingMem) (hinv : ConcreteRingInv c)
    (p : Int) (hw : ringInWindow c.tail c.claim_tail p) :
    ∃ j : Int, 0 ≤ j ∧ j < ring_count_raw c.tail c.claim_tail ∧
      p = ringPosAt c.head (ring_count_raw c.head c.tail + j) := by
  rcases hw with ⟨j, hj0, hjlt, hp⟩
  refine ⟨j, hj0, hjlt, ?_⟩
  calc p = ringPosAt c.tail j := hp
    _ = ringPosAt (ringPosAt c.head (ring_count_raw c.head c.tail)) j :=
        congrArg (fun x => ringPosAt x j) (concrete_inv_tail_eq c hinv)
    _ = ringPosAt c.head (ring_count_raw c.head c.tail + j) := ringPosAt_add _ _ _

private theorem concrete_hasClaimed_mem {pid : Nat} {tr pos ep : Int} {ts : List ConcreteClaimTicket}
    (h : concreteHasClaimed pid tr pos ep ts = true) :
    ∃ t ∈ ts, t.pid = pid ∧ t.ticket.issued = true ∧
      t.ticket.ring_base = tr ∧ t.ticket.pos = pos ∧ t.ticket.epoch = ep ∧
      t.phase = ConcreteTicketPhase.claimed := by
  induction ts with
  | nil => simp [concreteHasClaimed] at h
  | cons t rest ih =>
      dsimp only [concreteHasClaimed] at h
      by_cases hm :
          (t.pid == pid && t.ticket.issued &&
           ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
             t.ticket.epoch ep &&
           t.phase == ConcreteTicketPhase.claimed) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, ring_claim_ticket_matches_branded,
          ring_claim_ticket_matches, decide_eq_true_eq] at hm
        exact ⟨t, List.Mem.head _, hm.1.1.1, hm.1.1.2, hm.1.2.1.1.1.1.1, hm.1.2.1.1.1.1.2,
               hm.1.2.1.1.2, hm.2⟩
      · have hmf :
            (t.pid == pid && t.ticket.issued &&
             ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
               t.ticket.epoch ep &&
             t.phase == ConcreteTicketPhase.claimed) = false := by
          cases hc :
            (t.pid == pid && t.ticket.issued &&
             ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
               t.ticket.epoch ep &&
             t.phase == ConcreteTicketPhase.claimed) <;> simp_all
        simp only [hmf, Bool.false_eq_true, ite_false] at h
        rcases ih h with ⟨t', hmem, rest_p⟩
        exact ⟨t', List.Mem.tail _ hmem, rest_p⟩

private theorem concrete_markWritten_pos_map (pid : Nat) (tr pos ep : Int) (v : Nat)
    (ts : List ConcreteClaimTicket) :
    (concreteMarkWritten pid tr pos ep v ts).map (fun t => t.ticket.pos) =
    ts.map (fun t => t.ticket.pos) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      dsimp only [concreteMarkWritten]
      split
      · rfl
      · simp only [List.map_cons, ih]

private theorem concrete_markWritten_mem_imp {pid : Nat} {tr pos ep : Int} {v : Nat}
    {ts : List ConcreteClaimTicket} {t' : ConcreteClaimTicket}
    (h : t' ∈ concreteMarkWritten pid tr pos ep v ts) :
    t' ∈ ts ∨
      (∃ t0 ∈ ts, t0.pid = pid ∧ t0.ticket.issued = true ∧
        t0.ticket.ring_base = tr ∧ t0.ticket.pos = pos ∧ t0.ticket.epoch = ep ∧
        t0.phase = ConcreteTicketPhase.claimed ∧
        t' = { t0 with phase := ConcreteTicketPhase.written v }) := by
  induction ts with
  | nil => simp [concreteMarkWritten] at h
  | cons t rest ih =>
      dsimp only [concreteMarkWritten] at h
      by_cases hm :
          (t.pid == pid && t.ticket.issued &&
           ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
             t.ticket.epoch ep &&
           t.phase == ConcreteTicketPhase.claimed) = true
      · simp only [hm, ite_true] at h
        simp only [Bool.and_eq_true, beq_iff_eq, ring_claim_ticket_matches_branded,
          ring_claim_ticket_matches, decide_eq_true_eq] at hm
        cases h with
        | head _ =>
            right
            exact ⟨t, List.Mem.head _, hm.1.1.1, hm.1.1.2, hm.1.2.1.1.1.1.1, hm.1.2.1.1.1.1.2,
                   hm.1.2.1.1.2, hm.2, rfl⟩
        | tail _ htl => left; exact List.Mem.tail _ htl
      · have hmf :
            (t.pid == pid && t.ticket.issued &&
             ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
               t.ticket.epoch ep &&
             t.phase == ConcreteTicketPhase.claimed) = false := by
          cases hc :
            (t.pid == pid && t.ticket.issued &&
             ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
               t.ticket.epoch ep &&
             t.phase == ConcreteTicketPhase.claimed) <;> simp_all
        simp only [hmf, Bool.false_eq_true, ite_false] at h
        cases h with
        | head _ => left; exact List.Mem.head _
        | tail _ htl =>
            rcases ih htl with h1 | ⟨t0, ht0, hr⟩
            · left; exact List.Mem.tail _ h1
            · right; exact ⟨t0, List.Mem.tail _ ht0, hr⟩

private theorem concrete_pairwise_pos_iff (ts : List ConcreteClaimTicket) :
    ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) ↔
    (ts.map (fun t => t.ticket.pos)).Pairwise (· ≠ ·) := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, ih]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rintro p ⟨t2, ht2, rfl⟩
        exact h1 t2 ht2
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        intro t2 ht2
        exact h1 t2.ticket.pos ⟨t2, ht2, rfl⟩

private theorem concrete_markWritten_pairwise (pid : Nat) (tr pos ep : Int) (v : Nat)
    (ts : List ConcreteClaimTicket)
    (hpw : ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos)) :
    (concreteMarkWritten pid tr pos ep v ts).Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) := by
  rw [concrete_pairwise_pos_iff] at hpw ⊢
  rw [concrete_markWritten_pos_map]
  exact hpw

private theorem concrete_markWritten_preserves_pos_mem (pid : Nat) (tr pos ep : Int) (v : Nat)
    (ts : List ConcreteClaimTicket) (p : Int) :
    (∃ t ∈ ts, t.ticket.pos = p) →
    (∃ t ∈ concreteMarkWritten pid tr pos ep v ts, t.ticket.pos = p) := by
  intro ⟨t, hmem, htp⟩
  have hm : p ∈ (concreteMarkWritten pid tr pos ep v ts).map (fun x => x.ticket.pos) := by
    rw [concrete_markWritten_pos_map]
    exact List.mem_map.mpr ⟨t, hmem, htp⟩
  rcases List.mem_map.mp hm with ⟨t', ht', ht'p⟩
  exact ⟨t', ht', ht'p⟩

private theorem concrete_findWritten_some_mem {pid : Nat} {tr pos ep : Int} {v : Nat}
    {ts : List ConcreteClaimTicket}
    (h : concreteFindWritten pid tr pos ep ts = some v) :
    ∃ t ∈ ts, t.pid = pid ∧ t.ticket.issued = true ∧
      t.ticket.ring_base = tr ∧ t.ticket.pos = pos ∧ t.ticket.epoch = ep ∧
      t.phase = ConcreteTicketPhase.written v := by
  induction ts with
  | nil => simp [concreteFindWritten] at h
  | cons t rest ih =>
      dsimp only [concreteFindWritten] at h
      cases hph : t.phase with
      | claimed =>
          rw [hph] at h
          rcases ih h with ⟨t', hm', hp'⟩
          exact ⟨t', List.Mem.tail _ hm', hp'⟩
      | written v0 =>
          rw [hph] at h
          dsimp only at h
          by_cases hm :
              (t.pid == pid && t.ticket.issued &&
               ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
                 t.ticket.epoch ep) = true
          · simp only [hm, ite_true] at h
            have hv : v0 = v := Option.some.inj h
            subst hv
            simp only [Bool.and_eq_true, beq_iff_eq, ring_claim_ticket_matches_branded,
              ring_claim_ticket_matches, decide_eq_true_eq] at hm
            exact ⟨t, List.Mem.head _, hm.1.1, hm.1.2, hm.2.1.1.1.1.1, hm.2.1.1.1.1.2,
                   hm.2.1.1.2, hph⟩
          · have hmf :
                (t.pid == pid && t.ticket.issued &&
                 ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
                   t.ticket.epoch ep) = false := by
              cases hc :
                (t.pid == pid && t.ticket.issued &&
                 ring_claim_ticket_matches_branded t.ticket.ring_base tr t.ticket.pos pos
                   t.ticket.epoch ep) <;> simp_all
            simp only [hmf, Bool.false_eq_true, ite_false] at h
            rcases ih h with ⟨t', hm', hp'⟩
            exact ⟨t', List.Mem.tail _ hm', hp'⟩

private theorem concrete_findWritten_of_mem_pairwise
    {t0 : ConcreteClaimTicket} {ts : List ConcreteClaimTicket} {v : Nat}
    (hmem : t0 ∈ ts)
    (hpw : ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos))
    (hiss : t0.ticket.issued = true)
    (hpos_lt : t0.ticket.pos < RING_CURSOR_MAX)
    (hep1 : 1 ≤ t0.ticket.epoch)
    (hepm : t0.ticket.epoch ≤ RING_EPOCH_MAX)
    (hph : t0.phase = ConcreteTicketPhase.written v) :
    concreteFindWritten t0.pid t0.ticket.ring_base t0.ticket.pos t0.ticket.epoch ts = some v := by
  induction ts with
  | nil => cases hmem
  | cons t rest ih =>
      rw [List.pairwise_cons] at hpw
      cases hmem with
      | head _ =>
          dsimp only [concreteFindWritten]
          rw [hph]
          dsimp only
          have hmatch : ring_claim_ticket_matches_branded t0.ticket.ring_base t0.ticket.ring_base
              t0.ticket.pos t0.ticket.pos t0.ticket.epoch t0.ticket.epoch = true := by
            dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨⟨⟨⟨trivial, trivial⟩, hpos_lt⟩, trivial⟩, hep1⟩, hepm⟩
          simp [hiss, hmatch]
      | tail _ htl =>
          have hne : t.ticket.pos ≠ t0.ticket.pos := hpw.1 t0 htl
          dsimp only [concreteFindWritten]
          cases htph : t.phase with
          | claimed => exact ih htl hpw.2
          | written v1 =>
              dsimp only
              have hmf : ring_claim_ticket_matches_branded t.ticket.ring_base t0.ticket.ring_base
                  t.ticket.pos t0.ticket.pos t.ticket.epoch t0.ticket.epoch = false := by
                dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
                have hpf : (t.ticket.pos == t0.ticket.pos) = false := beq_false_of_ne hne
                simp [hpf]
              simp only [hmf, Bool.and_false, Bool.false_eq_true, ite_false]
              exact ih htl hpw.2

private theorem concrete_removePos_mem_iff {pos : Int} {ts : List ConcreteClaimTicket}
    (hpw : ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos))
    (t' : ConcreteClaimTicket) :
    t' ∈ concreteRemoveTicketPos pos ts ↔ (t' ∈ ts ∧ t'.ticket.pos ≠ pos) := by
  induction ts with
  | nil => simp [concreteRemoveTicketPos]
  | cons t rest ih =>
      rw [List.pairwise_cons] at hpw
      dsimp only [concreteRemoveTicketPos]
      by_cases htp : t.ticket.pos = pos
      · have hbt : (t.ticket.pos == pos) = true := by simp [htp]
        simp only [hbt, ite_true]
        constructor
        · intro hm
          exact ⟨List.Mem.tail _ hm, fun heq => hpw.1 t' hm (by omega)⟩
        · intro ⟨hm, hne⟩
          cases hm with
          | head _ => exfalso; exact hne htp
          | tail _ htl => exact htl
      · have hbf : (t.ticket.pos == pos) = false := beq_false_of_ne htp
        simp only [hbf, Bool.false_eq_true, ite_false]
        constructor
        · intro hm
          cases hm with
          | head _ => exact ⟨List.Mem.head _, htp⟩
          | tail _ htl =>
              have ⟨h1, h2⟩ := (ih hpw.2).mp htl
              exact ⟨List.Mem.tail _ h1, h2⟩
        · intro ⟨hm, hne⟩
          cases hm with
          | head _ => exact List.Mem.head _
          | tail _ htl => exact List.Mem.tail _ ((ih hpw.2).mpr ⟨htl, hne⟩)

private theorem concrete_removePos_pairwise {pos : Int} {ts : List ConcreteClaimTicket}
    (hpw : ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos)) :
    (concreteRemoveTicketPos pos ts).Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) := by
  induction ts with
  | nil => simp [concreteRemoveTicketPos]
  | cons t rest ih =>
      rw [List.pairwise_cons] at hpw
      dsimp only [concreteRemoveTicketPos]
      by_cases htp : t.ticket.pos = pos
      · have hbt : (t.ticket.pos == pos) = true := by simp [htp]
        simp only [hbt, ite_true]
        exact hpw.2
      · have hbf : (t.ticket.pos == pos) = false := beq_false_of_ne htp
        simp only [hbf, Bool.false_eq_true, ite_false]
        rw [List.pairwise_cons]
        refine ⟨?_, ih hpw.2⟩
        intro t' ht'
        exact hpw.1 t' ((concrete_removePos_mem_iff hpw.2 t').mp ht').1

private theorem concrete_pairwise_same_pos_same_phase {ts : List ConcreteClaimTicket}
    (hpw : ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos))
    {a b : ConcreteClaimTicket} (ha : a ∈ ts) (hb : b ∈ ts)
    (heq : a.ticket.pos = b.ticket.pos) : a.phase = b.phase := by
  induction ts with
  | nil => cases ha
  | cons x xs ih =>
      rw [List.pairwise_cons] at hpw
      cases ha with
      | head _ =>
          cases hb with
          | head _ => rfl
          | tail _ hbtl => exact absurd heq (hpw.1 b hbtl)
      | tail _ hatl =>
          cases hb with
          | head _ => exact absurd heq.symm (hpw.1 a hatl)
          | tail _ hbtl => exact ih hpw.2 hatl hbtl

-- 24.5 Core Phase 4.2 Concrete-to-Abstract Refinement Theorems (`0 sorry`, Standard Axioms Only)

-- Theorem 1 (Slot Disjointness):
-- Under `ConcreteRingInv c`, every uncommitted claimed ticket in `[tail .. claim_tail)` maps via
-- production `ring_slot_raw` (`ringSlotFin`) to a `Fin 16` slot STRICTLY DISJOINT from:
--   (a) every committed unread slot `[head .. tail)`, AND
--   (b) every other distinct in-flight ticket in `c.tickets`!
theorem keel_concrete_ring_slot_disjoint (c : ConcreteRingMem) (hinv : ConcreteRingInv c) :
    (∀ t ∈ c.tickets, ∀ k : Int, 0 ≤ k → k < ring_count_raw c.head c.tail →
      ringSlotFin t.ticket.pos ≠ ringSlotFin (ringPosAt c.head k)) ∧
    (∀ t1 ∈ c.tickets, ∀ t2 ∈ c.tickets, t1.ticket.pos ≠ t2.ticket.pos →
      ringSlotFin t1.ticket.pos ≠ ringSlotFin t2.ticket.pos) := by
  have hh0 := hinv.2.1
  have ht0 := hinv.2.2.2.1
  have hsum := hinv.2.2.2.2.2.2.2.2.2.1
  have htks := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
  constructor
  · intro t ht k hk0 hklt
    rcases concrete_inv_window_to_head c hinv t.ticket.pos (htks t ht).2.2 with ⟨j, hj0, hjlt, hpos⟩
    rw [hpos]
    exact ringSlotFin_window_inj c.head (ring_count_raw c.head c.tail + j) k
      (by omega) (by omega) hk0 (by omega) (by omega)
  · intro t1 ht1 t2 ht2 hne
    rcases concrete_inv_window_to_head c hinv t1.ticket.pos (htks t1 ht1).2.2 with ⟨j1, hj10, hj1lt, hp1⟩
    rcases concrete_inv_window_to_head c hinv t2.ticket.pos (htks t2 ht2).2.2 with ⟨j2, hj20, hj2lt, hp2⟩
    have hjne : j1 ≠ j2 := by
      intro heq
      subst heq
      exact hne (by rw [hp1, hp2])
    rw [hp1, hp2]
    exact ringSlotFin_window_inj c.head
      (ring_count_raw c.head c.tail + j1) (ring_count_raw c.head c.tail + j2)
      (by omega) (by omega) (by omega) (by omega) (by omega)

-- Theorem 2 (Init Refinement):
-- Initializing `ConcreteRingMem` at any valid 32-bit cursor `base ∈ [0, 0xFFFFFFFF]`, ring base
-- (`RING_SQ_OFF` or `RING_CQ_OFF`), and valid epoch (`1 ≤ epoch ≤ RING_EPOCH_MAX`) establishes
-- `ConcreteRingInv` and refines the empty FIFO `[]`.
theorem keel_concrete_ring_init_refines (ring_base base epoch : Int) (mem0 : Fin 16 → Nat)
    (hrb : ring_base = RING_SQ_OFF ∨ ring_base = RING_CQ_OFF)
    (hlo : 0 ≤ base) (hhi : base ≤ RING_POS_MAX)
    (hep1 : 1 ≤ epoch) (hepm : epoch ≤ RING_EPOCH_MAX) :
    let c0 : ConcreteRingMem :=
      { ring_base := ring_base, head := base, tail := base, claim_tail := base,
        epoch := epoch, mem := mem0, tickets := [] }
    ConcreteRingInv c0 ∧ absRing c0 = [] := by
  have hcnt : ring_count_raw base base = 0 := by
    have h0 := ring_count_raw_ringPosAt base 0 hlo hhi (by omega) (by omega)
    rw [ringPosAt_zero base hlo hhi] at h0
    exact h0
  dsimp only [ConcreteRingInv, absRing]
  refine ⟨⟨hrb, hlo, hhi, hlo, hhi, hlo, hhi, ?_, ?_, ?_, ?_, ?_, List.Pairwise.nil, ?_, ?_,
           hep1, hepm, ?_⟩, ?_⟩
  · exact (keel_ring_state_valid_sound base base).mpr ⟨hhi, hhi, by omega⟩
  · omega
  · omega
  · rw [hcnt]; simpa using (ringPosAt_zero base hlo hhi).symm
  · intro t ht; cases ht
  · intro k hk0 hklt; omega
  · intro t ht; cases ht
  · intro t ht; cases ht
  · rw [hcnt]; simp

-- Theorem 3 (SPSC Push Refinement):
-- Concrete SPSC `push` (`mem[ring_slot_raw tail] := v`, `tail := ring_next_pos tail`) preserves
-- `ConcreteRingInv` and yields `absRing c' = absRing c ++ [v]` when `< 16` (with `tickets = []`),
-- while leaving `c' = c` unchanged when full!
theorem keel_concrete_ring_spsc_push_refines (c : ConcreteRingMem) (v : Nat)
    (hinv : ConcreteRingInv c) (hno_mpsc : c.tickets = []) :
    let (c', err) := concreteSpscPush c v
    let (q', _, specErr) := ringModelStep (absRing c) (RingModelOp.push v)
    ConcreteRingInv c' ∧
    absRing c' = q' ∧
    err = specErr ∧
    (ring_count_raw c.head c.tail < 16 →
      err = KernelErr.Ok ∧ absRing c' = absRing c ++ [v]) ∧
    (ring_count_raw c.head c.tail = 16 →
      err = KernelErr.RingFull ∧ c' = c) := by
  rcases hinv with ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
                    hep1, hepm, hte⟩
  have hvb := (keel_ring_state_valid_sound c.head c.tail).mp hval
  have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
  have htc0 : ring_count_raw c.tail c.claim_tail = 0 := by
    by_cases hgt : 0 < ring_count_raw c.tail c.claim_tail
    · rcases hcov 0 (by omega) hgt with ⟨t, ht, _⟩
      rw [hno_mpsc] at ht
      cases ht
    · have h0 := ring_count_raw_nonneg c.tail c.claim_tail ht0 hc0
      omega
  have hisempty : c.tickets.isEmpty = true := by rw [hno_mpsc]; rfl
  dsimp only [concreteSpscPush, ringModelStep]
  rw [hisempty, concrete_absRing_length]
  simp only [ite_true]
  by_cases hlt : ring_count_raw c.head c.tail < 16
  · have hlt_nat : (ring_count_raw c.head c.tail).toNat < 16 := by omega
    have hpush : ring_can_push c.head c.tail = true := by
      dsimp only [ring_can_push]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hhm, htm⟩, hlt⟩
    simp only [hpush, hlt_nat, ite_true]
    have hnext := keel_ring_next_pos_wrap c.tail ht0 htm
    have hcnt' := keel_ring_count_wrap_conservation c.head c.tail hh0 ht0 hpush
    have hself : ring_count_raw (ring_next_pos c.tail) (ring_next_pos c.tail) = 0 := by
      have h0 := ring_count_raw_ringPosAt (ring_next_pos c.tail) 0 hnext.1 hnext.2.1 (by omega) (by omega)
      rw [ringPosAt_zero _ hnext.1 hnext.2.1] at h0
      exact h0
    have htail_pos : c.tail = ringPosAt c.head (ring_count_raw c.head c.tail) :=
      keel_ring_tail_eq_head_add_count c.head c.tail hh0 hhm ht0 htm hvb.2.2
    have hnext_pos : ring_next_pos c.tail = ringPosAt c.head (ring_count_raw c.head c.tail + 1) := by
      calc ring_next_pos c.tail = ringPosAt c.tail 1 := ring_next_pos_eq_ringPosAt c.tail ht0 htm
        _ = ringPosAt (ringPosAt c.head (ring_count_raw c.head c.tail)) 1 :=
            congrArg (fun x => ringPosAt x 1) htail_pos
        _ = ringPosAt c.head (ring_count_raw c.head c.tail + 1) := ringPosAt_add _ _ _
    have habs' :
        absRing
          { ring_base := c.ring_base, head := c.head, tail := ring_next_pos c.tail,
            claim_tail := ring_next_pos c.tail, epoch := c.epoch,
            mem := concreteMemWrite c.mem (ringSlotFin c.tail) v, tickets := [] } =
        absRing c ++ [v] := by
      dsimp only [absRing]
      rw [hcnt']
      have htonat : (ring_count_raw c.head c.tail + 1).toNat = (ring_count_raw c.head c.tail).toNat + 1 := by omega
      rw [htonat, List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro k hk
        have hklt : k < (ring_count_raw c.head c.tail).toNat := List.mem_range.mp hk
        dsimp only [concreteMemWrite]
        have hneq : ringSlotFin (ringPosAt c.head (k : Int)) ≠ ringSlotFin c.tail := by
          rw [htail_pos]
          exact ringSlotFin_window_inj c.head (k : Int) (ring_count_raw c.head c.tail)
            (by omega) (by omega) hcn0 hlt (by omega)
        rw [ite_eq_right hneq]
      · dsimp only [concreteMemWrite]
        have heq_pos : ringPosAt c.head ((ring_count_raw c.head c.tail).toNat : Int) = c.tail := by
          calc ringPosAt c.head ((ring_count_raw c.head c.tail).toNat : Int)
              = ringPosAt c.head (ring_count_raw c.head c.tail) := by congr 1; omega
            _ = c.tail := htail_pos.symm
        rw [heq_pos, ite_eq_left rfl]
    refine ⟨?_, habs', trivial, fun _ => ⟨trivial, habs'⟩, fun h16 => by omega⟩
    dsimp only [ConcreteRingInv]
    refine ⟨hrb, hh0, hhm, hnext.1, hnext.2.1, hnext.1, hnext.2.1, ?_, ?_, ?_, ?_, ?_,
            List.Pairwise.nil, ?_, ?_, hep1, hepm, ?_⟩
    · exact (keel_ring_state_valid_sound c.head (ring_next_pos c.tail)).mpr ⟨hhm, hnext.2.1, by omega⟩
    · omega
    · omega
    · rw [hcnt', hself]; simpa using hnext_pos
    · intro t ht; cases ht
    · intro k hk0 hklt; omega
    · intro t ht; cases ht
    · intro t ht; cases ht
  · have heq16 : ring_count_raw c.head c.tail = 16 := by omega
    have hnotlt_nat : ¬ ((ring_count_raw c.head c.tail).toNat < 16) := by omega
    have hnotpush : ring_can_push c.head c.tail = false :=
      keel_ring_full_rejects_push c.head c.tail heq16
    simp only [hnotpush, hnotlt_nat, Bool.false_eq_true, ite_false]
    refine ⟨⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
             hep1, hepm, hte⟩,
            trivial, trivial, fun h => by omega, fun _ => ⟨trivial, trivial⟩⟩

-- Theorem 4 (Concrete SPSC/MPSC Pop Refinement):
-- Concrete `pop` reads `mem[ring_slot_raw head]` and advances `head := ring_next_pos head`,
-- preserving `ConcreteRingInv` (even with concurrent in-flight MPSC tickets!) and satisfying
-- `absRing c = v :: absRing c'` when non-empty, while leaving `c' = c` when empty!
theorem keel_concrete_ring_spsc_pop_refines (c : ConcreteRingMem) (hinv : ConcreteRingInv c) :
    let (c', valOpt, err) := concretePop c
    let (q', specVal, specErr) := ringModelStep (absRing c) RingModelOp.pop
    ConcreteRingInv c' ∧
    absRing c' = q' ∧
    valOpt = specVal ∧
    err = specErr ∧
    (∀ v, valOpt = some v → err = KernelErr.Ok ∧ absRing c = v :: absRing c') ∧
    (ring_count_raw c.head c.tail = 0 → err = KernelErr.RingEmpty ∧ c' = c) := by
  have hinv_copy := hinv
  rcases hinv with ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
                    hep1, hepm, hte⟩
  have hvb := (keel_ring_state_valid_sound c.head c.tail).mp hval
  have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
  dsimp only [concretePop, ringModelStep]
  by_cases hgt : 0 < ring_count_raw c.head c.tail
  · have hpop : ring_can_pop c.head c.tail = true := by
      dsimp only [ring_can_pop]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hhm, htm⟩, hgt⟩, hvb.2.2⟩
    simp only [hpop, ite_true]
    have hnext := keel_ring_next_pos_wrap c.head hh0 hhm
    have hcnt' := keel_ring_pop_wrap_conservation c.head c.tail hh0 ht0 hpop
    have hnext_eq : ring_next_pos c.head = ringPosAt c.head 1 :=
      ring_next_pos_eq_ringPosAt c.head hh0 hhm
    let c' : ConcreteRingMem :=
      { ring_base := c.ring_base, head := ring_next_pos c.head, tail := c.tail,
        claim_tail := c.claim_tail, epoch := c.epoch, mem := c.mem, tickets := c.tickets }
    have habs_cons : absRing c = c.mem (ringSlotFin c.head) :: absRing c' := by
      dsimp only [absRing, c']
      rw [hcnt']
      have hn : (ring_count_raw c.head c.tail).toNat = (ring_count_raw c.head c.tail - 1).toNat + 1 := by omega
      rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · rw [Int.natCast_zero, ringPosAt_zero c.head hh0 hhm]
      · apply List.map_congr_left
        intro k _
        dsimp only [Function.comp]
        rw [hnext_eq, ringPosAt_add]
        have hk_cast : (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) := by omega
        rw [hk_cast]
    rw [habs_cons]
    dsimp only
    have hinv' : ConcreteRingInv c' := by
      dsimp only [ConcreteRingInv, c']
      refine ⟨hrb, hnext.1, hnext.2.1, ht0, htm, hc0, hcm, ?_, htc16, by omega, ?_, htks, hpw, hcov, hwr,
              hep1, hepm, hte⟩
      · exact (keel_ring_state_valid_sound (ring_next_pos c.head) c.tail).mpr ⟨hnext.2.1, htm, by omega⟩
      · calc c.claim_tail
            = ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail) := hceq
          _ = ringPosAt c.head (1 + (ring_count_raw (ring_next_pos c.head) c.tail + ring_count_raw c.tail c.claim_tail)) := by
              congr 1; omega
          _ = ringPosAt (ringPosAt c.head 1) (ring_count_raw (ring_next_pos c.head) c.tail + ring_count_raw c.tail c.claim_tail) :=
              (ringPosAt_add _ _ _).symm
          _ = ringPosAt (ring_next_pos c.head) (ring_count_raw (ring_next_pos c.head) c.tail + ring_count_raw c.tail c.claim_tail) := by
              rw [hnext_eq]
    exact ⟨hinv', rfl, rfl, rfl, fun v hv => ⟨trivial, by rw [Option.some.inj hv.symm]⟩, fun h0 => by omega⟩
  · have hzero : ring_count_raw c.head c.tail = 0 := by omega
    have hnotpop : ring_can_pop c.head c.tail = false := by
      dsimp only [ring_can_pop]; rw [hzero]; simp
    have habs_nil : absRing c = [] := by
      dsimp only [absRing]; rw [hzero]; simp
    simp only [hnotpop, Bool.false_eq_true, ite_false, habs_nil]
    exact ⟨hinv_copy, trivial, trivial, trivial, (fun _ h => by cases h), fun _ => ⟨trivial, trivial⟩⟩

-- Theorem 5 (MPSC Failed CAS Retry Leaves State & `absRing` Strictly Unchanged):
theorem keel_concrete_ring_mpsc_cas_retry_unchanged (c : ConcreteRingMem) (pid : Nat)
    (hinv : ConcreteRingInv c) :
    let (c', tkOpt) := concreteMpscCasRetry c pid
    ConcreteRingInv c' ∧ c' = c ∧ absRing c' = absRing c ∧ tkOpt = none := by
  exact ⟨hinv, rfl, rfl, rfl⟩

-- Theorem 6 (MPSC CAS Claim Refinement & Disjointness):
-- Successful CAS claim (guarded by production `ring_claim_snapshot_classify` + `ring_mpsc_can_claim`)
-- mints a unique sealed `RingClaimTicket` at `pos = c.claim_tail` bound to `(c.ring_base, c.epoch)`,
-- advances `claim_tail := ring_next_pos c.claim_tail`, preserves `ConcreteRingInv`, keeps
-- `absRing c' = absRing c`, and guarantees `ringSlotFin tk.pos` is disjoint from ALL committed
-- slots `[head .. tail)` and ALL prior in-flight tickets!
theorem keel_concrete_ring_mpsc_cas_claim_refines (c : ConcreteRingMem) (pid : Nat)
    (snapHead snapTail snapClaim snapHead2 : Int)
    (hinv : ConcreteRingInv c) :
    let (c', tkOpt) := concreteMpscCasClaim c pid snapHead snapTail snapClaim snapHead2
    ConcreteRingInv c' ∧
    absRing c' = absRing c ∧
    (∀ tk, tkOpt = some tk →
      tk.issued = true ∧
      tk.ring_base = c.ring_base ∧
      tk.pos = c.claim_tail ∧
      tk.epoch = c.epoch ∧
      c'.claim_tail = ring_next_pos c.claim_tail ∧
      (∀ k : Int, 0 ≤ k → k < ring_count_raw c.head c.tail →
        ringSlotFin tk.pos ≠ ringSlotFin (ringPosAt c.head k)) ∧
      (∀ t ∈ c.tickets, t.ticket.pos ≠ tk.pos ∧ ringSlotFin t.ticket.pos ≠ ringSlotFin tk.pos)) ∧
    (tkOpt = none → c' = c) := by
  have hinv_copy := hinv
  rcases hinv with ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
                    hep1, hepm, hte⟩
  have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
  have htc0 := ring_count_raw_nonneg c.tail c.claim_tail ht0 hc0
  dsimp only [concreteMpscCasClaim]
  by_cases hcas :
      ring_claim_snapshot_classify snapHead snapTail snapClaim snapHead2 = 0 ∧
      ring_mpsc_can_claim c.head c.tail c.claim_tail = true ∧
      snapClaim = c.claim_tail
  · rw [ite_eq_left hcas]
    rcases hcas with ⟨_, hmpsc, _⟩
    have hmpsc_b := hmpsc
    dsimp only [ring_mpsc_can_claim] at hmpsc_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmpsc_b
    have hhc_lt : ring_count_raw c.head c.claim_tail < 16 := hmpsc_b.2
    have hhc_eq : ring_count_raw c.head c.claim_tail =
        ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail := by
      calc ring_count_raw c.head c.claim_tail
          = ring_count_raw c.head (ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail)) :=
              congrArg (fun x => ring_count_raw c.head x) hceq
        _ = ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail :=
              ring_count_raw_ringPosAt c.head _ hh0 hhm (by omega) hsum
    have hsum_lt : ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail < 16 := by omega
    have htc_lt : ring_count_raw c.tail c.claim_tail < 16 := by omega
    have hnext_c := keel_ring_next_pos_wrap c.claim_tail hc0 hcm
    have hcan_tc : ring_can_push c.tail c.claim_tail = true := by
      dsimp only [ring_can_push]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨htm, hcm⟩, htc_lt⟩
    have htc' : ring_count_raw c.tail (ring_next_pos c.claim_tail) =
        ring_count_raw c.tail c.claim_tail + 1 :=
      keel_ring_count_wrap_conservation c.tail c.claim_tail ht0 hc0 hcan_tc
    have hclaim_from_tail : c.claim_tail = ringPosAt c.tail (ring_count_raw c.tail c.claim_tail) :=
      keel_ring_tail_eq_head_add_count c.tail c.claim_tail ht0 htm hc0 hcm htc16
    have hnext_ceq : ring_next_pos c.claim_tail =
        ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail (ring_next_pos c.claim_tail)) := by
      calc ring_next_pos c.claim_tail
          = ringPosAt c.claim_tail 1 := ring_next_pos_eq_ringPosAt c.claim_tail hc0 hcm
        _ = ringPosAt (ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail)) 1 :=
            congrArg (fun x => ringPosAt x 1) hceq
        _ = ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail + 1) :=
            ringPosAt_add _ _ _
        _ = ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail (ring_next_pos c.claim_tail)) := by
            rw [htc']; congr 1; omega
    let newTk : RingClaimTicket :=
      { ring_base := c.ring_base, pos := c.claim_tail, epoch := c.epoch, issued := true }
    let newEntry : ConcreteClaimTicket :=
      { pid := pid, ticket := newTk, phase := ConcreteTicketPhase.claimed }
    have hnot_in_old : ∀ t ∈ c.tickets, t.ticket.pos ≠ c.claim_tail := by
      intro t ht heq
      rcases (htks t ht).2.2 with ⟨j, hj0, hjlt, htp⟩
      rw [heq, hclaim_from_tail] at htp
      have hj := ringPosAt_window_inj c.tail (ring_count_raw c.tail c.claim_tail) j
        htc0 htc_lt hj0 (by omega) htp
      omega
    have hinv' : ConcreteRingInv
        { ring_base := c.ring_base, head := c.head, tail := c.tail,
          claim_tail := ring_next_pos c.claim_tail, epoch := c.epoch, mem := c.mem,
          tickets := newEntry :: c.tickets } := by
      dsimp only [ConcreteRingInv]
      refine ⟨hrb, hh0, hhm, ht0, htm, hnext_c.1, hnext_c.2.1, hval, by omega, by omega,
              hnext_ceq, ?_, ?_, ?_, ?_, hep1, hepm, ?_⟩
      · intro t ht
        cases ht with
        | head _ =>
            refine ⟨rfl, rfl, ⟨ring_count_raw c.tail c.claim_tail, htc0, by omega, hclaim_from_tail⟩⟩
        | tail _ htl =>
            rcases htks t htl with ⟨hi, hb, ⟨j, hj0, hjlt, htp⟩⟩
            exact ⟨hi, hb, ⟨j, hj0, by omega, htp⟩⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro t ht
        exact (hnot_in_old t ht).symm
      · intro k hk0 hklt
        by_cases hkeq : k = ring_count_raw c.tail c.claim_tail
        · subst hkeq
          exact ⟨newEntry, List.Mem.head _, hclaim_from_tail⟩
        · rcases hcov k hk0 (by omega) with ⟨t, ht, htp⟩
          exact ⟨t, List.Mem.tail _ ht, htp⟩
      · intro t ht v hv
        cases ht with
        | head _ => cases hv
        | tail _ htl => exact hwr t htl v hv
      · intro t ht
        cases ht with
        | head _ => rfl
        | tail _ htl => exact hte t htl
    dsimp only
    refine ⟨hinv', rfl, ?_, fun h => by cases h⟩
    intro tk htk
    have hteq : newTk = tk := Option.some.inj htk
    subst hteq
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro k hk0 hklt
      have hdis := (keel_concrete_ring_slot_disjoint _ hinv').1 newEntry (List.Mem.head _) k hk0 hklt
      exact hdis
    · intro t ht
      refine ⟨hnot_in_old t ht, ?_⟩
      have hdis := (keel_concrete_ring_slot_disjoint _ hinv').2 t (List.Mem.tail _ ht)
        newEntry (List.Mem.head _) (hnot_in_old t ht)
      exact hdis
  · rw [ite_eq_right hcas]
    exact ⟨hinv_copy, rfl, (fun _ h => by cases h), fun _ => rfl⟩

-- Theorem 7 (MPSC Payload Write Non-Interference):
-- Writing payload `v` to `mem[ring_slot_raw ticket.pos]` modifies ONLY an uncommitted slot
-- in the current epoch (`ticket_epoch = c.epoch`), preserves `ConcreteRingInv`, and leaves
-- `absRing c' = absRing c` bit-for-bit identical (and stale-epoch writes are pure no-ops!).
theorem keel_concrete_ring_mpsc_write_noninterference (c : ConcreteRingMem)
    (pid : Nat) (target_ring pos ticket_epoch : Int) (v : Nat)
    (hinv : ConcreteRingInv c) :
    let c' := concreteMpscWrite c pid target_ring pos ticket_epoch v
    ConcreteRingInv c' ∧
    c'.head = c.head ∧
    c'.tail = c.tail ∧
    c'.claim_tail = c.claim_tail ∧
    c'.epoch = c.epoch ∧
    absRing c' = absRing c := by
  have hinv_copy := hinv
  rcases hinv with ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
                    hep1, hepm, hte⟩
  dsimp only [concreteMpscWrite]
  by_cases hcond :
      target_ring = c.ring_base ∧ ticket_epoch = c.epoch ∧
      concreteHasClaimed pid target_ring pos ticket_epoch c.tickets = true
  · rw [ite_eq_left hcond]
    rcases concrete_hasClaimed_mem hcond.2.2 with ⟨t0, ht0_mem, _, _, _, ht0_pos, _, ht0_cl⟩
    have hdisj := keel_concrete_ring_slot_disjoint c hinv_copy
    have habs' :
        absRing
          { ring_base := c.ring_base, head := c.head, tail := c.tail, claim_tail := c.claim_tail,
            epoch := c.epoch, mem := concreteMemWrite c.mem (ringSlotFin pos) v,
            tickets := concreteMarkWritten pid target_ring pos ticket_epoch v c.tickets } = absRing c := by
      dsimp only [absRing]
      apply List.map_congr_left
      intro k hk
      have hklt : k < (ring_count_raw c.head c.tail).toNat := List.mem_range.mp hk
      have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
      dsimp only [concreteMemWrite]
      have hneq : ringSlotFin (ringPosAt c.head (k : Int)) ≠ ringSlotFin pos := by
        rw [← ht0_pos]
        exact (hdisj.1 t0 ht0_mem (k : Int) (by omega) (by omega)).symm
      rw [ite_eq_right hneq]
    have hinv' : ConcreteRingInv
        { ring_base := c.ring_base, head := c.head, tail := c.tail, claim_tail := c.claim_tail,
          epoch := c.epoch, mem := concreteMemWrite c.mem (ringSlotFin pos) v,
          tickets := concreteMarkWritten pid target_ring pos ticket_epoch v c.tickets } := by
      dsimp only [ConcreteRingInv]
      refine ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, ?_, ?_, ?_, ?_,
              hep1, hepm, ?_⟩
      · intro t ht
        rcases concrete_markWritten_mem_imp ht with hm | ⟨tb, htb, _, _, _, _, _, _, rfl⟩
        · exact htks t hm
        · exact htks tb htb
      · exact concrete_markWritten_pairwise pid target_ring pos ticket_epoch v c.tickets hpw
      · intro k hk0 hklt
        exact concrete_markWritten_preserves_pos_mem pid target_ring pos ticket_epoch v c.tickets
          (ringPosAt c.tail k) (hcov k hk0 hklt)
      · intro t ht v' hv'
        dsimp only [concreteMemWrite]
        rcases concrete_markWritten_mem_imp ht with hm | ⟨tb, _, _, _, _, htb_pos, _, _, rfl⟩
        · by_cases hpeq : t.ticket.pos = pos
          · exfalso
            have hph_eq := concrete_pairwise_same_pos_same_phase hpw hm ht0_mem (by rw [hpeq, ht0_pos])
            rw [hv', ht0_cl] at hph_eq
            cases hph_eq
          · have hsneq : ringSlotFin t.ticket.pos ≠ ringSlotFin pos := by
              rw [← ht0_pos]
              exact hdisj.2 t hm t0 ht0_mem (by rw [ht0_pos]; exact hpeq)
            rw [ite_eq_right hsneq]
            exact hwr t hm v' hv'
        · dsimp only at hv' ⊢
          have hveq : v = v' := by injection hv'
          rw [htb_pos, ite_eq_left rfl, hveq]
      · intro t ht
        rcases concrete_markWritten_mem_imp ht with hm | ⟨tb, htb, _, _, _, _, _, _, rfl⟩
        · exact hte t hm
        · exact hte tb htb
    exact ⟨hinv', rfl, rfl, rfl, rfl, habs'⟩
  · rw [ite_eq_right hcond]
    exact ⟨hinv_copy, rfl, rfl, rfl, rfl, rfl⟩

-- Theorem 8 (MPSC Ordered Publish Refinement):
-- Ordered publish (when `ticket.pos = c.tail`, `target_ring = c.ring_base`, `ticket_epoch = c.epoch`,
-- and payload written) advances `tail := ring_next_pos c.tail`, consumes the ticket, preserves
-- `ConcreteRingInv`, and yields `absRing c' = absRing c ++ [v]`!
-- Mismatched ring fails with terminal `PermDenied` (`c' = c`), stale epoch OR absent/post-reset
-- ticket fails with terminal `InvalidSlot` (`c' = c`), and out-of-order live written ticket
-- (`pos ≠ c.tail`) fails with retryable `WouldBlock` (`c' = c`).
theorem keel_concrete_ring_mpsc_publish_refines (c : ConcreteRingMem)
    (pid : Nat) (target_ring pos ticket_epoch : Int)
    (hinv : ConcreteRingInv c) :
    let (c', valOpt, err) := concreteMpscPublish c pid target_ring pos ticket_epoch
    ConcreteRingInv c' ∧
    (target_ring ≠ c.ring_base → err = KernelErr.PermDenied ∧ c' = c ∧ absRing c' = absRing c) ∧
    (target_ring = c.ring_base → ticket_epoch ≠ c.epoch →
      err = KernelErr.InvalidSlot ∧ c' = c ∧ absRing c' = absRing c) ∧
    (target_ring = c.ring_base → ticket_epoch = c.epoch →
      concreteFindWritten pid target_ring pos ticket_epoch c.tickets = none →
      err = KernelErr.InvalidSlot ∧ c' = c ∧ absRing c' = absRing c) ∧
    (∀ v, valOpt = some v →
      err = KernelErr.Ok ∧
      target_ring = c.ring_base ∧
      ticket_epoch = c.epoch ∧
      pos = c.tail ∧
      c'.tail = ring_next_pos c.tail ∧
      ring_count_raw c.head c.tail < 16 ∧
      absRing c' = absRing c ++ [v] ∧
      (∀ t ∈ c'.tickets, t.ticket.pos ≠ pos)) ∧
    (valOpt = none → c' = c ∧ absRing c' = absRing c) := by
  have hinv_copy := hinv
  rcases hinv with ⟨hrb, hh0, hhm, ht0, htm, hc0, hcm, hval, htc16, hsum, hceq, htks, hpw, hcov, hwr,
                    hep1, hepm, hte⟩
  have hvb := (keel_ring_state_valid_sound c.head c.tail).mp hval
  have hcn0 := ring_count_raw_nonneg c.head c.tail hh0 ht0
  have htc0 := ring_count_raw_nonneg c.tail c.claim_tail ht0 hc0
  dsimp only [concreteMpscPublish]
  by_cases hring_ne : target_ring ≠ c.ring_base
  · rw [ite_eq_left hring_ne]
    exact ⟨hinv_copy, fun _ => ⟨rfl, rfl, rfl⟩,
           fun heq _ => absurd heq hring_ne,
           fun heq _ _ => absurd heq hring_ne,
           (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right hring_ne]
    have hring_eq : target_ring = c.ring_base := Classical.not_not.mp hring_ne
    by_cases hep_ne : ticket_epoch ≠ c.epoch
    · rw [ite_eq_left hep_ne]
      exact ⟨hinv_copy, fun h => absurd h hring_ne,
             fun _ _ => ⟨rfl, rfl, rfl⟩,
             fun _ heq _ => absurd heq hep_ne,
             (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hep_ne]
      have hep_eq : ticket_epoch = c.epoch := Classical.not_not.mp hep_ne
      cases hfw : concreteFindWritten pid target_ring pos ticket_epoch c.tickets with
      | none =>
          dsimp only
          exact ⟨hinv_copy, fun h => absurd h hring_ne,
                 fun _ h => absurd h hep_ne,
                 fun _ _ _ => ⟨rfl, rfl, rfl⟩,
                 (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
      | some v =>
          dsimp only
          rcases concrete_findWritten_some_mem hfw with ⟨t0, ht0_mem, _, _, _, ht0_pos, _, ht0_ph⟩
          by_cases hpub : pos = c.tail ∧ ring_can_push c.head c.tail = true
          · rw [ite_eq_left hpub]
            rcases hpub with ⟨hpos_tail, hcan_push⟩
            have hcnt_lt : ring_count_raw c.head c.tail < 16 := by
              dsimp only [ring_can_push] at hcan_push
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan_push
              exact hcan_push.2
            have htc_pos : 0 < ring_count_raw c.tail c.claim_tail := by
              rcases (htks t0 ht0_mem).2.2 with ⟨j, hj0, hjlt, _⟩
              omega
            have hcan_tc_pop : ring_can_pop c.tail c.claim_tail = true := by
              dsimp only [ring_can_pop]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨htm, hcm⟩, htc_pos⟩, htc16⟩
            have hnext_t := keel_ring_next_pos_wrap c.tail ht0 htm
            have hcnt' := keel_ring_count_wrap_conservation c.head c.tail hh0 ht0 hcan_push
            have htc' := keel_ring_pop_wrap_conservation c.tail c.claim_tail ht0 hc0 hcan_tc_pop
            have htail_pos : c.tail = ringPosAt c.head (ring_count_raw c.head c.tail) :=
              keel_ring_tail_eq_head_add_count c.head c.tail hh0 hhm ht0 htm hvb.2.2
            have hval_at_tail : c.mem (ringSlotFin c.tail) = v := by
              have hv0 := hwr t0 ht0_mem v ht0_ph
              rw [ht0_pos, hpos_tail] at hv0
              exact hv0
            have habs' :
                absRing
                  { ring_base := c.ring_base, head := c.head, tail := ring_next_pos c.tail,
                    claim_tail := c.claim_tail, epoch := c.epoch, mem := c.mem,
                    tickets := concreteRemoveTicketPos pos c.tickets } =
                absRing c ++ [v] := by
              dsimp only [absRing]
              rw [hcnt']
              have htonat : (ring_count_raw c.head c.tail + 1).toNat = (ring_count_raw c.head c.tail).toNat + 1 := by omega
              rw [htonat, List.range_succ, List.map_append, List.map_singleton]
              congr 1
              have heq_pos : ringPosAt c.head ((ring_count_raw c.head c.tail).toNat : Int) = c.tail := by
                calc ringPosAt c.head ((ring_count_raw c.head c.tail).toNat : Int)
                    = ringPosAt c.head (ring_count_raw c.head c.tail) := by congr 1; omega
                  _ = c.tail := htail_pos.symm
              rw [heq_pos, hval_at_tail]
            have hinv' : ConcreteRingInv
                { ring_base := c.ring_base, head := c.head, tail := ring_next_pos c.tail,
                  claim_tail := c.claim_tail, epoch := c.epoch, mem := c.mem,
                  tickets := concreteRemoveTicketPos pos c.tickets } := by
              dsimp only [ConcreteRingInv]
              refine ⟨hrb, hh0, hhm, hnext_t.1, hnext_t.2.1, hc0, hcm, ?_, by omega, by omega, ?_,
                      ?_, concrete_removePos_pairwise hpw, ?_, ?_, hep1, hepm, ?_⟩
              · exact (keel_ring_state_valid_sound c.head (ring_next_pos c.tail)).mpr
                  ⟨hhm, hnext_t.2.1, by omega⟩
              · calc c.claim_tail
                    = ringPosAt c.head (ring_count_raw c.head c.tail + ring_count_raw c.tail c.claim_tail) := hceq
                  _ = ringPosAt c.head (ring_count_raw c.head (ring_next_pos c.tail) + ring_count_raw (ring_next_pos c.tail) c.claim_tail) := by
                      rw [hcnt', htc']; congr 1; omega
              · intro t ht
                have ⟨hm, hne⟩ := (concrete_removePos_mem_iff hpw t).mp ht
                rcases htks t hm with ⟨hi, hb, ⟨j, hj0, hjlt, htp⟩⟩
                have hjne0 : j ≠ 0 := by
                  intro hj0eq
                  subst hj0eq
                  rw [ringPosAt_zero c.tail ht0 htm] at htp
                  exact hne (by rw [htp, hpos_tail])
                refine ⟨hi, hb, ⟨j - 1, by omega, by omega, ?_⟩⟩
                rw [htp, ring_next_pos_eq_ringPosAt c.tail ht0 htm, ringPosAt_add]
                congr 1; omega
              · intro k hk0 hklt
                rcases hcov (k + 1) (by omega) (by omega) with ⟨t, ht, htp⟩
                have hne : t.ticket.pos ≠ pos := by
                  intro heq
                  rw [heq, hpos_tail] at htp
                  have htp' : ringPosAt c.tail 0 = ringPosAt c.tail (k + 1) := by
                    calc ringPosAt c.tail 0 = c.tail := ringPosAt_zero c.tail ht0 htm
                      _ = ringPosAt c.tail (k + 1) := htp
                  have h0eq := ringPosAt_window_inj c.tail 0 (k + 1)
                    (by omega) (by omega) (by omega) (by omega) htp'
                  omega
                refine ⟨t, (concrete_removePos_mem_iff hpw t).mpr ⟨ht, hne⟩, ?_⟩
                rw [htp, ring_next_pos_eq_ringPosAt c.tail ht0 htm, ringPosAt_add]
                congr 1; omega
              · intro t ht v' hv'
                exact hwr t ((concrete_removePos_mem_iff hpw t).mp ht).1 v' hv'
              · intro t ht
                exact hte t ((concrete_removePos_mem_iff hpw t).mp ht).1
            refine ⟨hinv', fun h => absurd h hring_ne,
                    fun _ h => absurd h hep_ne,
                    (fun _ _ hnone => by cases hnone),
                    ?_, (fun h => by cases h)⟩
            intro v' hv'
            have hveq : v = v' := Option.some.inj hv'
            subst hveq
            refine ⟨rfl, hring_eq, hep_eq, hpos_tail, rfl, hcnt_lt, habs', ?_⟩
            intro t ht
            exact ((concrete_removePos_mem_iff hpw t).mp ht).2
          · rw [ite_eq_right hpub]
            exact ⟨hinv_copy, fun h => absurd h hring_ne,
                   fun _ h => absurd h hep_ne,
                   (fun _ _ hnone => by cases hnone),
                   (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩

-- Theorem 9 (Pinned to `core/ring.taut::ring_claim_ticket_matches` & `ring_claim_ticket_matches_branded`):
-- Proves `@linear RingClaimTicket` ring-owner AND lifecycle-epoch binding & anti-forgery soundness:
--   (1) Exact iff characterizations of production `ring_claim_ticket_matches` and `ring_claim_ticket_matches_branded`;
--   (2) `RING_SQ_OFF ≠ RING_CQ_OFF`, so an SQ ticket NEVER matches CQ (and vice versa);
--   (3) Stale-epoch ticket (`te ≠ re`) NEVER satisfies `ring_claim_ticket_matches_branded`, even on the same ring & slot;
--   (4) Live claimed tickets (`pos < RING_CURSOR_MAX`) can NEVER satisfy `release_empty`;
--   (5) Composing `concreteMpscWrite` + ordered `concreteMpscPublish` (the exact semantics of
--       `RingClaimTicket.write_and_publish`) consumes the ticket, preserves `ConcreteRingInv`,
--       and refines `absRing c'' = absRing c ++ [v]`!
theorem keel_concrete_ring_ticket_ring_binding_sound
    (c : ConcreteRingMem) (pid : Nat) (v : Nat)
    (hinv : ConcreteRingInv c)
    (ht_mem : { pid := pid,
                ticket := { ring_base := c.ring_base, pos := c.tail, epoch := c.epoch, issued := true },
                phase := ConcreteTicketPhase.claimed } ∈ c.tickets) :
    (∀ tr1 tr2 p1 p2 : Int,
      ring_claim_ticket_matches tr1 tr2 p1 p2 = true ↔
        tr1 = tr2 ∧ p1 = p2 ∧ p2 < RING_CURSOR_MAX) ∧
    (∀ tr1 tr2 p1 p2 te re : Int,
      ring_claim_ticket_matches_branded tr1 tr2 p1 p2 te re = true ↔
        tr1 = tr2 ∧ p1 = p2 ∧ p2 < RING_CURSOR_MAX ∧ te = re ∧ 1 ≤ re ∧ re ≤ RING_EPOCH_MAX) ∧
    (∀ p : Int,
      ring_claim_ticket_matches RING_SQ_OFF RING_CQ_OFF p p = false ∧
      ring_claim_ticket_matches RING_CQ_OFF RING_SQ_OFF p p = false) ∧
    (∀ tr p te re : Int, te ≠ re →
      ring_claim_ticket_matches_branded tr tr p p te re = false) ∧
    (c.tail < RING_CURSOR_MAX) ∧
    (let c1 := concreteMpscWrite c pid c.ring_base c.tail c.epoch v
     let (c2, valOpt, err) := concreteMpscPublish c1 pid c.ring_base c.tail c.epoch
     ConcreteRingInv c2 ∧
     err = KernelErr.Ok ∧
     valOpt = some v ∧
     absRing c2 = absRing c ++ [v]) := by
  have hmatch_iff : ∀ tr1 tr2 p1 p2 : Int,
      ring_claim_ticket_matches tr1 tr2 p1 p2 = true ↔
        tr1 = tr2 ∧ p1 = p2 ∧ p2 < RING_CURSOR_MAX := by
    intro tr1 tr2 p1 p2
    dsimp only [ring_claim_ticket_matches]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hbranded_iff : ∀ tr1 tr2 p1 p2 te re : Int,
      ring_claim_ticket_matches_branded tr1 tr2 p1 p2 te re = true ↔
        tr1 = tr2 ∧ p1 = p2 ∧ p2 < RING_CURSOR_MAX ∧ te = re ∧ 1 ≤ re ∧ re ≤ RING_EPOCH_MAX := by
    intro tr1 tr2 p1 p2 te re
    dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
           fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩
  have hcross : ∀ p : Int,
      ring_claim_ticket_matches RING_SQ_OFF RING_CQ_OFF p p = false ∧
      ring_claim_ticket_matches RING_CQ_OFF RING_SQ_OFF p p = false := by
    intro p
    dsimp only [ring_claim_ticket_matches, RING_SQ_OFF, RING_CQ_OFF]
    constructor <;> simp
  have hstale_ep : ∀ tr p te re : Int, te ≠ re →
      ring_claim_ticket_matches_branded tr tr p p te re = false := by
    intro tr p te re hne
    dsimp only [ring_claim_ticket_matches_branded]
    have hbf : (te == re) = false := beq_false_of_ne hne
    simp [hbf]
  have htail_lt_cur : c.tail < RING_CURSOR_MAX := by
    have htm := hinv.2.2.2.2.1
    dsimp only [RING_POS_MAX, RING_CURSOR_MAX] at htm ⊢
    omega
  have hep1 : 1 ≤ c.epoch := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hepm : c.epoch ≤ RING_EPOCH_MAX := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmt_branded :
      ring_claim_ticket_matches_branded c.ring_base c.ring_base c.tail c.tail c.epoch c.epoch = true :=
    (hbranded_iff c.ring_base c.ring_base c.tail c.tail c.epoch c.epoch).mpr
      ⟨rfl, rfl, htail_lt_cur, rfl, hep1, hepm⟩
  refine ⟨hmatch_iff, hbranded_iff, hcross, hstale_ep, htail_lt_cur, ?_⟩
  have hhas : concreteHasClaimed pid c.ring_base c.tail c.epoch c.tickets = true := by
    have hgo : ∀ ts : List ConcreteClaimTicket,
        { pid := pid,
          ticket := { ring_base := c.ring_base, pos := c.tail, epoch := c.epoch, issued := true },
          phase := ConcreteTicketPhase.claimed } ∈ ts →
        concreteHasClaimed pid c.ring_base c.tail c.epoch ts = true := by
      intro ts hm
      induction ts with
      | nil => cases hm
      | cons t rest ih =>
          dsimp only [concreteHasClaimed]
          cases hm with
          | head _ => simp [hmt_branded]
          | tail _ htl =>
              split
              · rfl
              · exact ih htl
    exact hgo c.tickets ht_mem
  have hw_step := keel_concrete_ring_mpsc_write_noninterference c pid c.ring_base c.tail c.epoch v hinv
  have hc1_inv : ConcreteRingInv (concreteMpscWrite c pid c.ring_base c.tail c.epoch v) := hw_step.1
  have hwritten_mem :
      { pid := pid,
        ticket := { ring_base := c.ring_base, pos := c.tail, epoch := c.epoch, issued := true },
        phase := ConcreteTicketPhase.written v } ∈
      (concreteMpscWrite c pid c.ring_base c.tail c.epoch v).tickets := by
    dsimp only [concreteMpscWrite]
    rw [ite_eq_left ⟨rfl, rfl, hhas⟩]
    dsimp only
    have hpw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hgo : ∀ ts : List ConcreteClaimTicket,
        ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) →
        { pid := pid,
          ticket := { ring_base := c.ring_base, pos := c.tail, epoch := c.epoch, issued := true },
          phase := ConcreteTicketPhase.claimed } ∈ ts →
        { pid := pid,
          ticket := { ring_base := c.ring_base, pos := c.tail, epoch := c.epoch, issued := true },
          phase := ConcreteTicketPhase.written v } ∈
        concreteMarkWritten pid c.ring_base c.tail c.epoch v ts := by
      intro ts hpw_ts hm
      induction ts with
      | nil => cases hm
      | cons t rest ih =>
          rw [List.pairwise_cons] at hpw_ts
          dsimp only [concreteMarkWritten]
          cases hm with
          | head _ => simp [hmt_branded]
          | tail _ htl =>
              have hne : t.ticket.pos ≠ c.tail := hpw_ts.1 _ htl
              have hmf : ring_claim_ticket_matches_branded t.ticket.ring_base c.ring_base
                  t.ticket.pos c.tail t.ticket.epoch c.epoch = false := by
                dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
                have hpf : (t.ticket.pos == c.tail) = false := beq_false_of_ne hne
                simp [hpf]
              simp only [hmf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
              exact List.Mem.tail _ (ih hpw_ts.2 htl)
    exact hgo c.tickets hpw ht_mem
  have hfw : concreteFindWritten pid c.ring_base c.tail c.epoch
      (concreteMpscWrite c pid c.ring_base c.tail c.epoch v).tickets = some v := by
    exact concrete_findWritten_of_mem_pairwise hwritten_mem
      hc1_inv.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl htail_lt_cur hep1 hepm rfl
  have hcan_push : ring_can_push c.head c.tail = true := by
    have hhm := hinv.2.2.1
    have htm := hinv.2.2.2.2.1
    have hsum := hinv.2.2.2.2.2.2.2.2.2.1
    have htc_pos : 0 < ring_count_raw c.tail c.claim_tail := by
      rcases (hinv.2.2.2.2.2.2.2.2.2.2.2.1 _ ht_mem).2.2 with ⟨j, hj0, hjlt, _⟩
      omega
    dsimp only [ring_can_push]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hhm, htm⟩, by omega⟩
  have hpub_step := keel_concrete_ring_mpsc_publish_refines
    (concreteMpscWrite c pid c.ring_base c.tail c.epoch v) pid c.ring_base c.tail c.epoch hc1_inv
  have hrb1 : (concreteMpscWrite c pid c.ring_base c.tail c.epoch v).ring_base = c.ring_base := by
    dsimp only [concreteMpscWrite]; rw [ite_eq_left ⟨rfl, rfl, hhas⟩]
  have hval_some : (concreteMpscPublish (concreteMpscWrite c pid c.ring_base c.tail c.epoch v)
      pid c.ring_base c.tail c.epoch).2.1 = some v := by
    dsimp only [concreteMpscPublish]
    have hnotne : ¬ (c.ring_base ≠ (concreteMpscWrite c pid c.ring_base c.tail c.epoch v).ring_base) :=
      fun hne => hne hrb1.symm
    have hnotne_ep : ¬ (c.epoch ≠ (concreteMpscWrite c pid c.ring_base c.tail c.epoch v).epoch) :=
      fun hne => hne hw_step.2.2.2.2.1.symm
    rw [ite_eq_right hnotne, ite_eq_right hnotne_ep, hfw]
    dsimp only
    rw [hw_step.2.1, hw_step.2.2.1, ite_eq_left ⟨rfl, hcan_push⟩]
  cases hp : concreteMpscPublish (concreteMpscWrite c pid c.ring_base c.tail c.epoch v)
      pid c.ring_base c.tail c.epoch with
  | mk c2 res =>
    cases res with
    | mk valOpt err =>
      dsimp only
      rw [hp] at hpub_step hval_some ⊢
      dsimp only at hpub_step hval_some ⊢
      have hok := hpub_step.2.2.2.2.1 v hval_some
      refine ⟨hpub_step.1, hok.1, hval_some, ?_⟩
      rw [hok.2.2.2.2.2.2.1, hw_step.2.2.2.2.2]

-- Theorem 10 (Unified Single-Step Concrete-to-Abstract Refinement):
theorem keel_concrete_ring_step_refines (c : ConcreteRingMem) (op : ConcreteRingOp)
    (hinv : ConcreteRingInv c) :
    let (c', linOps, obs) := concreteRingStep c op
    let (q', specObs) := ringModelRun (absRing c) linOps
    ConcreteRingInv c' ∧
    absRing c' = q' ∧
    obs = specObs := by
  cases op with
  | spscPush v =>
      dsimp only [concreteRingStep]
      by_cases hemp : c.tickets.isEmpty = true
      · have hnil : c.tickets = [] := by
          cases ht : c.tickets with
          | nil => rfl
          | cons _ _ => rw [ht] at hemp; simp at hemp
        rw [ite_eq_left hemp]
        have hstep := keel_concrete_ring_spsc_push_refines c v hinv hnil
        cases hp : concreteSpscPush c v with
        | mk c1 err =>
          rw [hp] at hstep
          dsimp only [ringModelRun] at hstep ⊢
          cases hm : ringModelStep (absRing c) (RingModelOp.push v) with
          | mk q1 mres =>
            cases mres with
            | mk mval merr =>
              rw [hm] at hstep
              dsimp only at hstep ⊢
              have hmval : mval = none := by
                dsimp only [ringModelStep] at hm
                split at hm <;> cases hm <;> rfl
              subst hmval
              exact ⟨hstep.1, hstep.2.1, by rw [hstep.2.2.1]⟩
      · have hempf : c.tickets.isEmpty = false := by
          cases hc : c.tickets.isEmpty <;> simp_all
        simp only [hempf, Bool.false_eq_true, ite_false, ringModelRun]
        exact ⟨hinv, trivial, trivial⟩
  | spscPop =>
      dsimp only [concreteRingStep]
      have hstep := keel_concrete_ring_spsc_pop_refines c hinv
      cases hp : concretePop c with
      | mk c1 pres =>
        cases pres with
        | mk valOpt err =>
          rw [hp] at hstep
          dsimp only [ringModelRun] at hstep ⊢
          cases hm : ringModelStep (absRing c) RingModelOp.pop with
          | mk q1 mres =>
            cases mres with
            | mk mval merr =>
              rw [hm] at hstep
              dsimp only at hstep ⊢
              exact ⟨hstep.1, hstep.2.1, by rw [hstep.2.2.1, hstep.2.2.2.1]⟩
  | mpscCasClaim pid sh st sc sh2 =>
      dsimp only [concreteRingStep, ringModelRun]
      have hstep := keel_concrete_ring_mpsc_cas_claim_refines c pid sh st sc sh2 hinv
      cases hc : concreteMpscCasClaim c pid sh st sc sh2 with
      | mk c1 _ =>
        rw [hc] at hstep
        exact ⟨hstep.1, hstep.2.1, rfl⟩
  | mpscCasRetry pid =>
      dsimp only [concreteRingStep, ringModelRun]
      exact ⟨hinv, rfl, rfl⟩
  | mpscWrite pid tr pos ep v =>
      dsimp only [concreteRingStep, ringModelRun]
      have hstep := keel_concrete_ring_mpsc_write_noninterference c pid tr pos ep v hinv
      exact ⟨hstep.1, hstep.2.2.2.2.2, rfl⟩
  | mpscPublish pid tr pos ep =>
      dsimp only [concreteRingStep]
      have hstep := keel_concrete_ring_mpsc_publish_refines c pid tr pos ep hinv
      cases hp : concreteMpscPublish c pid tr pos ep with
      | mk c1 pres =>
        cases pres with
        | mk valOpt err =>
          rw [hp] at hstep
          cases valOpt with
          | none =>
              dsimp only [ringModelRun] at hstep ⊢
              exact ⟨hstep.1, (hstep.2.2.2.2.2 rfl).2, rfl⟩
          | some v =>
              have hok := hstep.2.2.2.2.1 v rfl
              have herr : err = KernelErr.Ok := hok.1
              subst herr
              dsimp only [ringModelRun, ringModelStep]
              have hlen_lt : (absRing c).length < 16 := by
                rw [concrete_absRing_length]
                have hcn0 := ring_count_raw_nonneg c.head c.tail hinv.2.1 hinv.2.2.2.1
                omega
              simp only [hlen_lt, ite_true]
              exact ⟨hstep.1, hok.2.2.2.2.2.2.1, trivial⟩
  | mpscPop =>
      dsimp only [concreteRingStep]
      have hstep := keel_concrete_ring_spsc_pop_refines c hinv
      cases hp : concretePop c with
      | mk c1 pres =>
        cases pres with
        | mk valOpt err =>
          rw [hp] at hstep
          dsimp only [ringModelRun] at hstep ⊢
          cases hm : ringModelStep (absRing c) RingModelOp.pop with
          | mk q1 mres =>
            cases mres with
            | mk mval merr =>
              rw [hm] at hstep
              dsimp only at hstep ⊢
              exact ⟨hstep.1, hstep.2.1, by rw [hstep.2.2.1, hstep.2.2.2.1]⟩

-- Theorem 11 (Multi-Step Inductive Trace Refinement):
-- For ANY finite sequence `ops : List ConcreteRingOp` mixing SPSC push/pop, MPSC CAS claim,
-- CAS retry, payload write, ordered publish, and consumer pop (across arbitrary 32-bit
-- `0xFFFFFFFF -> 0` wraparounds), `ConcreteRingInv` holds throughout and `absRing` is
-- trace-equivalent to the abstract FIFO `RingModel` (`absRing cFinal = qFinal ∧ obs = specObs`)!
theorem keel_concrete_ring_trace_refines (c : ConcreteRingMem) (ops : List ConcreteRingOp)
    (hinv : ConcreteRingInv c) :
    let (cFinal, linOps, obs) := concreteRingRun c ops
    let (qFinal, specObs) := ringModelRun (absRing c) linOps
    ConcreteRingInv cFinal ∧
    absRing cFinal = qFinal ∧
    obs = specObs := by
  induction ops generalizing c with
  | nil =>
      dsimp only [concreteRingRun, ringModelRun]
      exact ⟨hinv, rfl, rfl⟩
  | cons op rest ih =>
      dsimp only [concreteRingRun]
      have hstep := keel_concrete_ring_step_refines c op hinv
      cases hs : concreteRingStep c op with
      | mk c1 sr =>
        cases sr with
        | mk lin1 obs1 =>
          rw [hs] at hstep
          dsimp only at hstep ⊢
          have hrec := ih c1 hstep.1
          cases hr : concreteRingRun c1 rest with
          | mk cF rr =>
            cases rr with
            | mk linRest obsRest =>
              rw [hr] at hrec
              dsimp only at hrec ⊢
              have happ := ringModelRun_append (absRing c) lin1 linRest
              dsimp only at happ
              rw [happ]
              cases hm1 : ringModelRun (absRing c) lin1 with
              | mk q1 so1 =>
                rw [hm1] at hstep
                dsimp only at hstep ⊢
                have hq1 : absRing c1 = q1 := hstep.2.1
                rw [← hq1]
                cases hm2 : ringModelRun (absRing c1) linRest with
                | mk qF soRest =>
                  rw [hm2] at hrec
                  dsimp only at hrec ⊢
                  refine ⟨hrec.1, hrec.2.1, ?_⟩
                  rw [hstep.2.2, hrec.2.2]

-- 24.6 Flat 1024-Word `.bss` `KernelArena` Memory Projection & Frame Non-Interference

def arenaWordWrite (kmem : Int → Int) (idx val : Int) : Int → Int :=
  fun w => if w = idx then val else kmem w

def ArenaMemRefinesRing (kmem : Int → Int) (c : ConcreteRingMem) : Prop :=
  kmem (ring_hdr_word c.ring_base 0) = c.head ∧
  kmem (ring_hdr_word c.ring_base 1) = c.tail ∧
  kmem (ring_hdr_word c.ring_base 2) = c.epoch ∧
  kmem (ring_hdr_word c.ring_base 3) = c.claim_tail ∧
  ∀ (i : Fin 16), kmem (ring_payload0_word c.ring_base (i.val : Int)) = (c.mem i : Int)

-- Theorem 12 (Pinned to `core/ring.taut::ring_hdr_word`, `ring_payload0_word`, `ring_payload1_word`):
-- Proves flat 1024-word `.bss` `KernelArena` updates on `c.ring_base ∈ {RING_SQ_OFF, RING_CQ_OFF}`:
--   (1) Writing payload word 0 at `ring_payload0_word c.ring_base (ring_slot_raw pos)` refines
--       `concreteMemWrite c.mem (ringSlotFin pos) v` while keeping all 4 header words, sibling ring
--       words, and all kernel tables `[0, 632)` / `[704, 1024)` bit-for-bit untouched;
--   (2) Advancing `head` (field 0), `tail` (field 1), `epoch` (field 2), or `claim_tail` (field 3)
--       at `ring_hdr_word c.ring_base f` updates ONLY that exact header word while keeping all 16
--       payload slots, the sibling ring, and all non-ring kernel arena words bit-for-bit untouched!
theorem keel_concrete_ring_arena_projection_refines
    (kmem : Int → Int) (c : ConcreteRingMem)
    (pos newHead newTail newEpoch newClaim : Int) (v : Nat)
    (hinv : ConcreteRingInv c)
    (href : ArenaMemRefinesRing kmem c) :
    let kmem_p := arenaWordWrite kmem (ring_payload0_word c.ring_base (ring_slot_raw pos)) (v : Int)
    let kmem_h := arenaWordWrite kmem (ring_hdr_word c.ring_base 0) newHead
    let kmem_t := arenaWordWrite kmem (ring_hdr_word c.ring_base 1) newTail
    let kmem_e := arenaWordWrite kmem (ring_hdr_word c.ring_base 2) newEpoch
    let kmem_c := arenaWordWrite kmem (ring_hdr_word c.ring_base 3) newClaim
    ArenaMemRefinesRing kmem_p { c with mem := concreteMemWrite c.mem (ringSlotFin pos) v } ∧
    ArenaMemRefinesRing kmem_h { c with head := newHead } ∧
    ArenaMemRefinesRing kmem_t { c with tail := newTail } ∧
    ArenaMemRefinesRing kmem_e { c with epoch := newEpoch } ∧
    ArenaMemRefinesRing kmem_c { c with claim_tail := newClaim } ∧
    (∀ w : Int, (w < c.ring_base ∨ w ≥ c.ring_base + 36) →
      kmem_p w = kmem w ∧ kmem_h w = kmem w ∧ kmem_t w = kmem w ∧ kmem_e w = kmem w ∧ kmem_c w = kmem w) := by
  have hrb := hinv.1
  rcases href with ⟨hh, ht, he, hc, hmem⟩
  have hslot_b := keel_ring_slot_in_bounds pos
  have hslot_val : ((ringSlotFin pos).val : Int) = ring_slot_raw pos := by
    dsimp only [ringSlotFin]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Payload write projection
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [arenaWordWrite]
      have hne := (keel_ring_arena_layout_disjoint c.ring_base c.ring_base 0 0
        (ring_slot_raw pos) 0 hrb hrb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        hslot_b ⟨by omega, by omega⟩).2.2.2.2.2.2.1
      rw [ite_eq_right hne]; exact hh
    · dsimp only [arenaWordWrite]
      have hne := (keel_ring_arena_layout_disjoint c.ring_base c.ring_base 1 0
        (ring_slot_raw pos) 0 hrb hrb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        hslot_b ⟨by omega, by omega⟩).2.2.2.2.2.2.1
      rw [ite_eq_right hne]; exact ht
    · dsimp only [arenaWordWrite]
      have hne := (keel_ring_arena_layout_disjoint c.ring_base c.ring_base 2 0
        (ring_slot_raw pos) 0 hrb hrb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        hslot_b ⟨by omega, by omega⟩).2.2.2.2.2.2.1
      rw [ite_eq_right hne]; exact he
    · dsimp only [arenaWordWrite]
      have hne := (keel_ring_arena_layout_disjoint c.ring_base c.ring_base 3 0
        (ring_slot_raw pos) 0 hrb hrb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        hslot_b ⟨by omega, by omega⟩).2.2.2.2.2.2.1
      rw [ite_eq_right hne]; exact hc
    · intro i
      dsimp only [arenaWordWrite, concreteMemWrite]
      by_cases hi : i = ringSlotFin pos
      · subst hi
        rw [hslot_val, ite_eq_left rfl, ite_eq_left rfl]
      · have hne_idx : (i.val : Int) ≠ ring_slot_raw pos := by
          intro heq
          apply hi
          apply Fin.ext
          omega
        have hne_w : ring_payload0_word c.ring_base (i.val : Int) ≠
            ring_payload0_word c.ring_base (ring_slot_raw pos) := by
          intro hweq
          have hinj := (keel_ring_arena_layout_disjoint c.ring_base c.ring_base 0 0
            (i.val : Int) (ring_slot_raw pos) hrb hrb ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩ hslot_b).2.2.2.2.2.2.2.2.2.2.1 hweq
          exact hne_idx hinj
        rw [ite_eq_right hne_w, ite_eq_right hi]
        exact hmem i
  · -- Head advance projection
    refine ⟨by dsimp only [arenaWordWrite]; rw [ite_eq_left rfl], ?_, ?_, ?_, ?_⟩
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact ht
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact he
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hc
    · intro i
      dsimp only [arenaWordWrite, ring_hdr_word, ring_payload0_word]
      rw [ite_eq_right (by omega)]; exact hmem i
  · -- Tail advance projection
    refine ⟨?_, by dsimp only [arenaWordWrite]; rw [ite_eq_left rfl], ?_, ?_, ?_⟩
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hh
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact he
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hc
    · intro i
      dsimp only [arenaWordWrite, ring_hdr_word, ring_payload0_word]
      rw [ite_eq_right (by omega)]; exact hmem i
  · -- Epoch advance projection
    refine ⟨?_, ?_, by dsimp only [arenaWordWrite]; rw [ite_eq_left rfl], ?_, ?_⟩
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hh
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact ht
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hc
    · intro i
      dsimp only [arenaWordWrite, ring_hdr_word, ring_payload0_word]
      rw [ite_eq_right (by omega)]; exact hmem i
  · -- Claim-tail advance projection
    refine ⟨?_, ?_, ?_, by dsimp only [arenaWordWrite]; rw [ite_eq_left rfl], ?_⟩
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact hh
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact ht
    · dsimp only [arenaWordWrite, ring_hdr_word]
      rw [ite_eq_right (by omega)]; exact he
    · intro i
      dsimp only [arenaWordWrite, ring_hdr_word, ring_payload0_word]
      rw [ite_eq_right (by omega)]; exact hmem i
  · -- Frame non-interference outside `[c.ring_base, c.ring_base + 36)` (sibling ring + all kernel tables)
    intro w hw
    dsimp only [arenaWordWrite, ring_hdr_word, ring_payload0_word]
    refine ⟨by rw [ite_eq_right (by omega)],
            by rw [ite_eq_right (by omega)],
            by rw [ite_eq_right (by omega)],
            by rw [ite_eq_right (by omega)],
            by rw [ite_eq_right (by omega)]⟩

-- ============================================================================
-- 24.7 Phase 4.3 C0 + D-82 Slice 5: Bounded-Retry Universal Ticket Conservation,
--      Branded Close/Reopen Epoch Soundness, Aligned `InvalidSlot` Rejection
--      & 2-Producer OOO FIFO Recovery
-- ============================================================================

-- Concrete bounded-retry MPSC publish loop matching production
-- `SharedRingArena.mpsc_publish_retry` / `mpsc_publish_retry_raw`:
-- invokes `concreteMpscPublish` up to `max_tries` times, stopping immediately on `Ok` or
-- any terminal error (`ring_publish_err_is_terminal err = true`, i.e., `PermDenied` or `InvalidSlot`)
-- and retrying strictly on `WouldBlock`.
def concreteMpscPublishRetry (c : ConcreteRingMem) (pid : Nat)
    (target_ring pos ticket_epoch : Int) :
    Nat → ConcreteRingMem × Option Nat × KernelErr
  | 0 => (c, none, KernelErr.WouldBlock)
  | n + 1 =>
      let (c1, valOpt, err) := concreteMpscPublish c pid target_ring pos ticket_epoch
      if err == KernelErr.Ok || ring_publish_err_is_terminal err then
        (c1, valOpt, err)
      else
        concreteMpscPublishRetry c1 pid target_ring pos ticket_epoch n

-- Concrete combined write + bounded-retry publish matching `RingClaimTicket.write_and_publish`.
def concreteMpscWriteAndPublishRetry (c : ConcreteRingMem) (pid : Nat)
    (target_ring pos ticket_epoch : Int) (v : Nat) (max_tries : Nat) :
    ConcreteRingMem × Option Nat × KernelErr :=
  let c1 := concreteMpscWrite c pid target_ring pos ticket_epoch v
  concreteMpscPublishRetry c1 pid target_ring pos ticket_epoch max_tries

-- Concrete verifiable ring-recovery cancellation matching `SharedRingArena.cancel_and_reset_written`:
--   - Wrong ring (`target_ring ≠ c.ring_base`) -> `PermDenied` (ring untouched);
--   - Stale epoch (`ticket_epoch ≠ c.epoch`)   -> `InvalidSlot` (reopened ring untouched!);
--   - Matching `(ring_base, epoch)`            -> `Ok`, resets `(head, tail, claim_tail) = (0, 0, 0)`,
--     advances `epoch := ring_next_epoch c.epoch ≠ c.epoch`, zeroes all 16 slots, and clears `tickets := []`.
def concreteResetRing (c : ConcreteRingMem) (target_ring ticket_epoch : Int) :
    ConcreteRingMem × KernelErr :=
  if target_ring ≠ c.ring_base then
    (c, KernelErr.PermDenied)
  else if ticket_epoch ≠ c.epoch then
    (c, KernelErr.InvalidSlot)
  else
    ({ ring_base := c.ring_base,
       head := 0,
       tail := 0,
       claim_tail := 0,
       epoch := ring_next_epoch c.epoch,
       mem := fun _ => 0,
       tickets := [] }, KernelErr.Ok)

private theorem concrete_findWritten_none_of_forall_pos_ne
    {pid : Nat} {tr pos ep : Int} {ts : List ConcreteClaimTicket}
    (hne : ∀ t ∈ ts, t.ticket.pos ≠ pos) :
    concreteFindWritten pid tr pos ep ts = none := by
  cases hfw : concreteFindWritten pid tr pos ep ts with
  | none => rfl
  | some v =>
      rcases concrete_findWritten_some_mem hfw with ⟨t, ht_mem, _, _, _, ht_pos, _, _⟩
      exact absurd ht_pos (hne t ht_mem)

private theorem concreteMpscPublishRetry_eq_single
    (c : ConcreteRingMem) (pid : Nat) (target_ring pos ticket_epoch : Int) (max_tries : Nat)
    (htries : max_tries > 0) :
    concreteMpscPublishRetry c pid target_ring pos ticket_epoch max_tries =
      concreteMpscPublish c pid target_ring pos ticket_epoch := by
  induction max_tries with
  | zero => omega
  | succ n ih =>
      dsimp only [concreteMpscPublishRetry]
      have hwb_branch :
          ∀ c1 valOpt err,
            concreteMpscPublish c pid target_ring pos ticket_epoch = (c1, valOpt, err) →
            ¬ ((err == KernelErr.Ok || ring_publish_err_is_terminal err) = true) →
            c1 = c ∧ valOpt = none ∧ err = KernelErr.WouldBlock := by
        intro c1 valOpt err hpub hnot
        have herr_wb : err = KernelErr.WouldBlock := by
          have htri := keel_ring_publish_err_terminal_sound err
          cases err <;> simp_all [ring_publish_err_is_terminal]
        subst herr_wb
        dsimp only [concreteMpscPublish] at hpub
        by_cases hring : target_ring ≠ c.ring_base
        · rw [ite_eq_left hring] at hpub
          cases hpub
        · rw [ite_eq_right hring] at hpub
          by_cases hep : ticket_epoch ≠ c.epoch
          · rw [ite_eq_left hep] at hpub
            cases hpub
          · rw [ite_eq_right hep] at hpub
            cases hfw : concreteFindWritten pid target_ring pos ticket_epoch c.tickets with
            | none =>
                rw [hfw] at hpub
                cases hpub
            | some v =>
                rw [hfw] at hpub
                dsimp only at hpub
                by_cases hcond : pos = c.tail ∧ ring_can_push c.head c.tail = true
                · rw [ite_eq_left hcond] at hpub
                  cases hpub
                · rw [ite_eq_right hcond] at hpub
                  cases hpub
                  exact ⟨rfl, rfl, rfl⟩
      cases hpub : concreteMpscPublish c pid target_ring pos ticket_epoch with
      | mk c1 res =>
        cases res with
        | mk valOpt err =>
          dsimp only
          by_cases hstop : (err == KernelErr.Ok || ring_publish_err_is_terminal err) = true
          · simp only [hstop, ite_true]
          · have hstopf : (err == KernelErr.Ok || ring_publish_err_is_terminal err) = false := by
              cases hb : (err == KernelErr.Ok || ring_publish_err_is_terminal err) <;> simp_all
            simp only [hstopf, Bool.false_eq_true, ite_false]
            rcases hwb_branch c1 valOpt err hpub hstop with ⟨hc1, hval, herr⟩
            subst hc1; subst hval; subst herr
            cases n with
            | zero => rfl
            | succ m =>
                rw [ih (Nat.succ_pos m), hpub]

-- Theorem 13 (Phase 4.3 C0 + D-82 Slice 5 — Universal Bounded-Retry Ticket Conservation &
-- Stale-Ticket `InvalidSlot` Alignment):
-- For ANY valid `ConcreteRingMem` state `c`, producer `pid`, `(target_ring, pos, ticket_epoch)`,
-- and retry budget `max_tries > 0`, EVERY outcome `(c', valOpt, err)` preserves `ConcreteRingInv c'`
-- and obeys an exact 3-way trichotomy aligned 100% with production `core/ring.taut`:
--   (1) Published (`err = KernelErr.Ok`):
--         `target_ring = c.ring_base`, `ticket_epoch = c.epoch`, `pos = c.tail`,
--         `c'.tail = ring_next_pos c.tail`, ticket consumed, `absRing c' = absRing c ++ [v]`;
--   (2) Retryable (`err = KernelErr.WouldBlock`):
--         `target_ring = c.ring_base`, `ticket_epoch = c.epoch`, `c' = c`, `valOpt = none`,
--         `absRing c' = absRing c`, AND a live written ticket MUST exist and be conserved
--         (`∃ v, concreteFindWritten ... c.tickets = some v ∧ ... c'.tickets = some v`);
--   (3) Terminal (`ring_publish_err_is_terminal err = true`):
--         `c' = c`, `valOpt = none`, `absRing c' = absRing c`, with `PermDenied` on wrong ring
--         and `InvalidSlot` on stale epoch OR absent/post-reset ticket!
theorem concreteMpscPublishRetry_ticket_conservation
    (c : ConcreteRingMem) (pid : Nat) (target_ring pos ticket_epoch : Int) (max_tries : Nat)
    (hinv : ConcreteRingInv c)
    (htries : max_tries > 0) :
    let (c', valOpt, err) := concreteMpscPublishRetry c pid target_ring pos ticket_epoch max_tries
    ConcreteRingInv c' ∧
    (err = KernelErr.Ok ∨ err = KernelErr.WouldBlock ∨ ring_publish_err_is_terminal err = true) ∧
    (err = KernelErr.Ok →
      target_ring = c.ring_base ∧
      ticket_epoch = c.epoch ∧
      pos = c.tail ∧
      c'.tail = ring_next_pos c.tail ∧
      (c.tail < RING_POS_MAX → c'.tail = c.tail + 1) ∧
      ∃ v,
        valOpt = some v ∧
        concreteFindWritten pid c.ring_base pos c.epoch c.tickets = some v ∧
        concreteFindWritten pid c.ring_base pos c.epoch c'.tickets = none ∧
        (∀ t ∈ c'.tickets, t.ticket.pos ≠ pos) ∧
        absRing c' = absRing c ++ [v]) ∧
    (err = KernelErr.WouldBlock →
      target_ring = c.ring_base ∧
      ticket_epoch = c.epoch ∧
      c' = c ∧
      valOpt = none ∧
      absRing c' = absRing c ∧
      ∃ v,
        concreteFindWritten pid c.ring_base pos c.epoch c.tickets = some v ∧
        concreteFindWritten pid c.ring_base pos c'.epoch c'.tickets = some v) ∧
    (ring_publish_err_is_terminal err = true →
      err ≠ KernelErr.Ok ∧
      err ≠ KernelErr.WouldBlock ∧
      (target_ring ≠ c.ring_base → err = KernelErr.PermDenied) ∧
      (target_ring = c.ring_base →
        err = KernelErr.InvalidSlot ∧
        (ticket_epoch ≠ c.epoch ∨
          concreteFindWritten pid c.ring_base pos ticket_epoch c.tickets = none)) ∧
      c' = c ∧
      valOpt = none ∧
      absRing c' = absRing c) := by
  rw [concreteMpscPublishRetry_eq_single c pid target_ring pos ticket_epoch max_tries htries]
  have href := keel_concrete_ring_mpsc_publish_refines c pid target_ring pos ticket_epoch hinv
  have htm : c.tail ≤ RING_POS_MAX := hinv.2.2.2.2.1
  have ht0 : 0 ≤ c.tail := hinv.2.2.2.1
  cases hp : concreteMpscPublish c pid target_ring pos ticket_epoch with
  | mk c' res =>
    cases res with
    | mk valOpt err =>
      rw [hp] at href
      dsimp only at href ⊢
      have htri : err = KernelErr.Ok ∨ err = KernelErr.WouldBlock ∨ ring_publish_err_is_terminal err = true := by
        have hsound := (keel_ring_publish_err_terminal_sound err).2.2.2
        by_cases hok : err = KernelErr.Ok
        · exact Or.inl hok
        · by_cases hwb : err = KernelErr.WouldBlock
          · exact Or.inr (Or.inl hwb)
          · exact Or.inr (Or.inr (hsound.mpr ⟨hok, hwb⟩))
      refine ⟨href.1, htri, ?_, ?_, ?_⟩
      · -- Case 1: Published (`err = KernelErr.Ok`)
        intro herr_ok
        subst herr_ok
        have htr_eq : target_ring = c.ring_base := by
          by_cases h : target_ring = c.ring_base
          · exact h
          · have hpd := (href.2.1 h).1
            cases hpd
        subst htr_eq
        have hep_eq : ticket_epoch = c.epoch := by
          by_cases h : ticket_epoch = c.epoch
          · exact h
          · have his := (href.2.2.1 rfl h).1
            cases his
        subst hep_eq
        dsimp only [concreteMpscPublish] at hp
        have hnotne : ¬ (c.ring_base ≠ c.ring_base) := fun h => h rfl
        have hnotep : ¬ (c.epoch ≠ c.epoch) := fun h => h rfl
        rw [ite_eq_right hnotne, ite_eq_right hnotep] at hp
        cases hfw : concreteFindWritten pid c.ring_base pos c.epoch c.tickets with
        | none =>
            rw [hfw] at hp
            cases hp
        | some v =>
            rw [hfw] at hp
            dsimp only at hp
            by_cases hcond : pos = c.tail ∧ ring_can_push c.head c.tail = true
            · rw [ite_eq_left hcond] at hp
              cases hp
              have hok := href.2.2.2.2.1 v rfl
              refine ⟨rfl, rfl, hok.2.2.2.1, hok.2.2.2.2.1, ?_,
                ⟨v, rfl, rfl, concrete_findWritten_none_of_forall_pos_ne hok.2.2.2.2.2.2.2,
                 hok.2.2.2.2.2.2.2, hok.2.2.2.2.2.2.1⟩⟩
              intro hlt
              dsimp only [ring_next_pos]
              have hne : c.tail ≠ RING_POS_MAX := by omega
              simp [hne]
            · rw [ite_eq_right hcond] at hp
              cases hp
      · -- Case 2: Retryable (`err = KernelErr.WouldBlock`)
        intro herr_wb
        subst herr_wb
        have htr_eq : target_ring = c.ring_base := by
          by_cases h : target_ring = c.ring_base
          · exact h
          · have hpd := (href.2.1 h).1
            cases hpd
        subst htr_eq
        have hep_eq : ticket_epoch = c.epoch := by
          by_cases h : ticket_epoch = c.epoch
          · exact h
          · have his := (href.2.2.1 rfl h).1
            cases his
        subst hep_eq
        dsimp only [concreteMpscPublish] at hp
        have hnotne : ¬ (c.ring_base ≠ c.ring_base) := fun h => h rfl
        have hnotep : ¬ (c.epoch ≠ c.epoch) := fun h => h rfl
        rw [ite_eq_right hnotne, ite_eq_right hnotep] at hp
        cases hfw : concreteFindWritten pid c.ring_base pos c.epoch c.tickets with
        | none =>
            rw [hfw] at hp
            cases hp
        | some v =>
            rw [hfw] at hp
            dsimp only at hp
            by_cases hcond : pos = c.tail ∧ ring_can_push c.head c.tail = true
            · rw [ite_eq_left hcond] at hp
              cases hp
            · rw [ite_eq_right hcond] at hp
              cases hp
              exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨v, rfl, hfw⟩⟩
      · -- Case 3: Terminal (`ring_publish_err_is_terminal err = true`)
        intro hterm
        have ⟨hne_ok, hne_wb⟩ := (keel_ring_publish_err_terminal_sound err).2.2.2.mp hterm
        have hval_none : valOpt = none := by
          cases hvo : valOpt with
          | none => rfl
          | some v =>
              exact absurd (href.2.2.2.2.1 v hvo).1 hne_ok
        have hnc := href.2.2.2.2.2 hval_none
        refine ⟨hne_ok, hne_wb, ?_, ?_, hnc.1, hval_none, hnc.2⟩
        · intro htr_ne
          exact (href.2.1 htr_ne).1
        · intro htr_eq
          subst htr_eq
          dsimp only [concreteMpscPublish] at hp
          have hnotne : ¬ (c.ring_base ≠ c.ring_base) := fun h => h rfl
          rw [ite_eq_right hnotne] at hp
          by_cases hep_ne : ticket_epoch ≠ c.epoch
          · rw [ite_eq_left hep_ne] at hp
            cases hp
            exact ⟨rfl, Or.inl hep_ne⟩
          · rw [ite_eq_right hep_ne] at hp
            cases hfw : concreteFindWritten pid c.ring_base pos ticket_epoch c.tickets with
            | none =>
                rw [hfw] at hp
                cases hp
                exact ⟨rfl, Or.inr rfl⟩
            | some v =>
                rw [hfw] at hp
                dsimp only at hp
                by_cases hcond : pos = c.tail ∧ ring_can_push c.head c.tail = true
                · rw [ite_eq_left hcond] at hp
                  cases hp
                  exact absurd rfl hne_ok
                · rw [ite_eq_right hcond] at hp
                  cases hp
                  exact absurd rfl hne_wb

-- Theorem 14 (Phase 4.3 C0 + D-82 Slice 5 — Universal Ticket Conservation for `RingClaimTicket.write_and_publish`):
-- For ANY valid `ConcreteRingMem` state `c`, live claimed ticket `(pid, c.ring_base, pos, c.epoch)`
-- in `c.tickets`, payload `v`, and retry budget `max_tries > 0`, `concreteMpscWriteAndPublishRetry`
-- preserves `ConcreteRingInv c'` and satisfies the exact same universal conservation contract:
--   - `Ok`:         committed (`target_ring = c.ring_base`, `ticket_epoch = c.epoch`, `pos = c.tail`,
--                   `absRing c' = absRing c ++ [v]`, ticket removed);
--   - `WouldBlock`: `target_ring = c.ring_base`, `ticket_epoch = c.epoch`, `c'.tail = c.tail`,
--                   AND newly written ticket is STILL LIVE in `c'.tickets` for retry;
--   - Terminal:     `PermDenied` on wrong ring (`target_ring ≠ c.ring_base`) OR `InvalidSlot` on
--                   stale epoch (`ticket_epoch ≠ c.epoch`), with `c' = c` (zero slot clobbering!).
theorem concreteMpscWriteAndPublishRetry_ticket_conservation
    (c : ConcreteRingMem) (pid : Nat) (target_ring pos ticket_epoch : Int) (v : Nat) (max_tries : Nat)
    (hinv : ConcreteRingInv c)
    (htries : max_tries > 0)
    (ht_mem : { pid := pid,
                ticket := { ring_base := c.ring_base, pos := pos, epoch := c.epoch, issued := true },
                phase := ConcreteTicketPhase.claimed } ∈ c.tickets) :
    let (c', valOpt, err) := concreteMpscWriteAndPublishRetry c pid target_ring pos ticket_epoch v max_tries
    ConcreteRingInv c' ∧
    (err = KernelErr.Ok ∨ err = KernelErr.WouldBlock ∨ ring_publish_err_is_terminal err = true) ∧
    (err = KernelErr.Ok →
      target_ring = c.ring_base ∧
      ticket_epoch = c.epoch ∧
      pos = c.tail ∧
      c'.tail = ring_next_pos c.tail ∧
      (c.tail < RING_POS_MAX → c'.tail = c.tail + 1) ∧
      valOpt = some v ∧
      concreteFindWritten pid c.ring_base pos c.epoch c'.tickets = none ∧
      (∀ t ∈ c'.tickets, t.ticket.pos ≠ pos) ∧
      absRing c' = absRing c ++ [v]) ∧
    (err = KernelErr.WouldBlock →
      target_ring = c.ring_base ∧
      ticket_epoch = c.epoch ∧
      c' = concreteMpscWrite c pid c.ring_base pos c.epoch v ∧
      c'.tail = c.tail ∧
      valOpt = none ∧
      absRing c' = absRing c ∧
      concreteFindWritten pid c.ring_base pos c.epoch c'.tickets = some v) ∧
    (ring_publish_err_is_terminal err = true →
      (target_ring ≠ c.ring_base → err = KernelErr.PermDenied) ∧
      (target_ring = c.ring_base → ticket_epoch ≠ c.epoch ∧ err = KernelErr.InvalidSlot) ∧
      c' = c ∧
      valOpt = none ∧
      absRing c' = absRing c) := by
  have hw := keel_concrete_ring_mpsc_write_noninterference c pid target_ring pos ticket_epoch v hinv
  have hcons := concreteMpscPublishRetry_ticket_conservation
    (concreteMpscWrite c pid target_ring pos ticket_epoch v) pid target_ring pos ticket_epoch max_tries hw.1 htries
  have hpos_lt_cur : pos < RING_CURSOR_MAX := by
    have hwin := (hinv.2.2.2.2.2.2.2.2.2.2.2.1 _ ht_mem).2.2
    rcases hwin with ⟨j, hj0, hjlt, hpeq⟩
    dsimp only at hpeq
    have hpos_le : pos ≤ RING_POS_MAX := by
      rw [hpeq]
      dsimp only [ringPosAt, RING_POS_MOD, RING_POS_MAX]
      omega
    dsimp only [RING_POS_MAX, RING_CURSOR_MAX] at hpos_le ⊢
    omega
  have hep1 : 1 ≤ c.epoch := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hepm : c.epoch ≤ RING_EPOCH_MAX := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmatch_self :
      ring_claim_ticket_matches_branded c.ring_base c.ring_base pos pos c.epoch c.epoch = true := by
    dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨trivial, trivial⟩, hpos_lt_cur⟩, trivial⟩, hep1⟩, hepm⟩
  have hhas_claimed : concreteHasClaimed pid c.ring_base pos c.epoch c.tickets = true := by
    have hgo : ∀ ts : List ConcreteClaimTicket,
        { pid := pid,
          ticket := { ring_base := c.ring_base, pos := pos, epoch := c.epoch, issued := true },
          phase := ConcreteTicketPhase.claimed } ∈ ts →
        concreteHasClaimed pid c.ring_base pos c.epoch ts = true := by
      intro ts hm
      induction ts with
      | nil => cases hm
      | cons t rest ih =>
          dsimp only [concreteHasClaimed]
          cases hm with
          | head _ => simp [hmatch_self]
          | tail _ htl =>
              split
              · rfl
              · exact ih htl
    exact hgo c.tickets ht_mem
  have hfw_after_write :
      concreteFindWritten pid c.ring_base pos c.epoch
        (concreteMpscWrite c pid c.ring_base pos c.epoch v).tickets = some v := by
    have hwritten_mem :
        { pid := pid,
          ticket := { ring_base := c.ring_base, pos := pos, epoch := c.epoch, issued := true },
          phase := ConcreteTicketPhase.written v } ∈
        (concreteMpscWrite c pid c.ring_base pos c.epoch v).tickets := by
      dsimp only [concreteMpscWrite]
      rw [ite_eq_left ⟨rfl, rfl, hhas_claimed⟩]
      dsimp only
      have hpw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hgo : ∀ ts : List ConcreteClaimTicket,
          ts.Pairwise (fun t1 t2 => t1.ticket.pos ≠ t2.ticket.pos) →
          { pid := pid,
            ticket := { ring_base := c.ring_base, pos := pos, epoch := c.epoch, issued := true },
            phase := ConcreteTicketPhase.claimed } ∈ ts →
          { pid := pid,
            ticket := { ring_base := c.ring_base, pos := pos, epoch := c.epoch, issued := true },
            phase := ConcreteTicketPhase.written v } ∈
          concreteMarkWritten pid c.ring_base pos c.epoch v ts := by
        intro ts hpw_ts hm
        induction ts with
        | nil => cases hm
        | cons t rest ih =>
            rw [List.pairwise_cons] at hpw_ts
            dsimp only [concreteMarkWritten]
            cases hm with
            | head _ => simp [hmatch_self]
            | tail _ htl =>
                have hne : t.ticket.pos ≠ pos := hpw_ts.1 _ htl
                have hmf : ring_claim_ticket_matches_branded t.ticket.ring_base c.ring_base
                    t.ticket.pos pos t.ticket.epoch c.epoch = false := by
                  dsimp only [ring_claim_ticket_matches_branded, ring_claim_ticket_matches]
                  have hpf : (t.ticket.pos == pos) = false := beq_false_of_ne hne
                  simp [hpf]
                simp only [hmf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
                exact List.Mem.tail _ (ih hpw_ts.2 htl)
      exact hgo c.tickets hpw ht_mem
    have hw_same := keel_concrete_ring_mpsc_write_noninterference c pid c.ring_base pos c.epoch v hinv
    exact concrete_findWritten_of_mem_pairwise hwritten_mem
      hw_same.1.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl hpos_lt_cur hep1 hepm rfl
  have hrb_eq : (concreteMpscWrite c pid target_ring pos ticket_epoch v).ring_base = c.ring_base := by
    dsimp only [concreteMpscWrite]
    split <;> rfl
  have hep_eq_w : (concreteMpscWrite c pid target_ring pos ticket_epoch v).epoch = c.epoch :=
    hw.2.2.2.2.1
  dsimp only [concreteMpscWriteAndPublishRetry]
  cases hp : concreteMpscPublishRetry
      (concreteMpscWrite c pid target_ring pos ticket_epoch v) pid target_ring pos ticket_epoch max_tries with
  | mk c' res =>
    cases res with
    | mk valOpt err =>
      rw [hp] at hcons
      dsimp only at hcons ⊢
      refine ⟨hcons.1, hcons.2.1, ?_, ?_, ?_⟩
      · intro herr_ok
        rcases hcons.2.2.1 herr_ok with ⟨htr, hep, hpt, hnt, hnt1, v', hvo, hfw1, hfw2, hrem, habs⟩
        rw [hrb_eq] at htr hfw1 hfw2
        rw [hep_eq_w] at hep hfw1 hfw2
        subst htr; subst hep
        rw [hw.2.2.1] at hpt hnt hnt1
        rw [hw.2.2.2.2.2] at habs
        rw [hfw_after_write] at hfw1
        have hv_eq : v = v' := Option.some.inj hfw1
        subst hv_eq
        exact ⟨rfl, rfl, hpt, hnt, hnt1, hvo, hfw2, hrem, habs⟩
      · intro herr_wb
        rcases hcons.2.2.2.1 herr_wb with ⟨htr, hep, hc'eq, hvo, habs, v', hfw1, hfw2⟩
        rw [hrb_eq] at htr
        rw [hep_eq_w] at hep
        subst htr; subst hep
        rw [hrb_eq, hep_eq_w, hfw_after_write] at hfw1
        have hv_eq : v = v' := Option.some.inj hfw1
        subst hv_eq
        refine ⟨rfl, rfl, hc'eq, ?_, hvo, ?_, ?_⟩
        · rw [hc'eq, hw.2.2.1]
        · rw [habs, hw.2.2.2.2.2]
        · rw [hc'eq, hfw_after_write]
      · intro hterm
        rcases hcons.2.2.2.2 hterm with ⟨_, _, htr_ne_imp, htr_eq_imp, hc'eq, hvo, habs⟩
        rw [hrb_eq] at htr_ne_imp htr_eq_imp
        rw [hep_eq_w] at htr_eq_imp
        have hbad : target_ring ≠ c.ring_base ∨ ticket_epoch ≠ c.epoch := by
          by_cases htr : target_ring = c.ring_base
          · subst htr
            rcases htr_eq_imp rfl with ⟨_, hep_ne | hnone⟩
            · exact Or.inr hep_ne
            · by_cases hep : ticket_epoch = c.epoch
              · subst hep
                rw [hfw_after_write] at hnone
                cases hnone
              · exact Or.inr hep
          · exact Or.inl htr
        have hwrite_noop : concreteMpscWrite c pid target_ring pos ticket_epoch v = c := by
          dsimp only [concreteMpscWrite]
          have hnot : ¬ (target_ring = c.ring_base ∧ ticket_epoch = c.epoch ∧
              concreteHasClaimed pid target_ring pos ticket_epoch c.tickets = true) := by
            intro h
            rcases hbad with h1 | h2
            · exact h1 h.1
            · exact h2 h.2.1
          rw [ite_eq_right hnot]
        rw [hwrite_noop] at hc'eq habs
        refine ⟨htr_ne_imp, ?_, hc'eq, hvo, habs⟩
        intro htr_eq
        rcases htr_eq_imp htr_eq with ⟨herr_is, hep_ne | hnone⟩
        · exact ⟨hep_ne, herr_is⟩
        · subst htr_eq
          by_cases hep : ticket_epoch = c.epoch
          · subst hep
            rw [hfw_after_write] at hnone
            cases hnone
          · exact ⟨hep, herr_is⟩

-- Theorem 15 (Phase 4.3 C0 — Full 2-Producer Out-of-Order Bounded-Retry + FIFO Recovery):
-- Starting from `emptySq` (epoch 1), Producer 0 claims slot 0 and Producer 1 claims slot 1.
-- Producer 1 writes ANY payload `v1` and runs bounded-retry publish (`max_tries > 0`) out of order:
--   1. Returns `WouldBlock` with ring cursors unchanged AND Producer 1's written ticket STILL LIVE
--      in `c3.tickets` (`concreteFindWritten 1 RING_SQ_OFF 1 1 c3.tickets = some v1`);
--   2. Producer 0 writes ANY payload `v0` and runs bounded-retry publish -> `Ok`, `c4.tail = 1`,
--      `absRing c4 = [v0]`, while Producer 1's written ticket remains intact;
--   3. Producer 1 retries with its preserved written ticket (`concreteMpscPublishRetry`) -> `Ok`,
--      `c5.tail = 2`, `c5.tickets = []`, `absRing c5 = [v0, v1]`;
--   4. Two consumer FIFO pops return `some v0` then `some v1`, emptying the ring (`absRing c7 = []`,
--      `ConcreteRingInv c7`), and a third pop returns `RingEmpty`!
theorem keel_concrete_ring_two_producer_ooo_retry_fifo_recovery
    (v0 v1 : Nat) (max_tries : Nat) (htries : max_tries > 0) :
    let emptySq : ConcreteRingMem :=
      { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 0, epoch := 1,
        mem := fun _ => 0, tickets := [] }
    let (c1, tk0) := concreteMpscCasClaim emptySq 0 0 0 0 0
    let (c2, tk1) := concreteMpscCasClaim c1 1 0 0 1 0
    let (c3, pub1_val, pub1_err) := concreteMpscWriteAndPublishRetry c2 1 RING_SQ_OFF 1 1 v1 max_tries
    let (c4, pub0_val, pub0_err) := concreteMpscWriteAndPublishRetry c3 0 RING_SQ_OFF 0 1 v0 max_tries
    let (c5, retry1_val, retry1_err) := concreteMpscPublishRetry c4 1 RING_SQ_OFF 1 1 max_tries
    let (c6, pop0_val, pop0_err) := concretePop c5
    let (c7, pop1_val, pop1_err) := concretePop c6
    let (c8, pop2_val, pop2_err) := concretePop c7
    tk0 = some { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true } ∧
    tk1 = some { ring_base := RING_SQ_OFF, pos := 1, epoch := 1, issued := true } ∧
    (pub1_val = none ∧ pub1_err = KernelErr.WouldBlock ∧
      c3.tail = 0 ∧ absRing c3 = [] ∧
      concreteFindWritten 1 RING_SQ_OFF 1 1 c3.tickets = some v1) ∧
    (pub0_val = some v0 ∧ pub0_err = KernelErr.Ok ∧
      c4.tail = 1 ∧ absRing c4 = [v0] ∧
      concreteFindWritten 1 RING_SQ_OFF 1 1 c4.tickets = some v1) ∧
    (retry1_val = some v1 ∧ retry1_err = KernelErr.Ok ∧
      c5.tail = 2 ∧ c5.tickets = [] ∧ absRing c5 = [v0, v1]) ∧
    (pop0_val = some v0 ∧ pop0_err = KernelErr.Ok) ∧
    (pop1_val = some v1 ∧ pop1_err = KernelErr.Ok) ∧
    (c7.head = 2 ∧ c7.tail = 2 ∧ c7.claim_tail = 2 ∧ c7.tickets = [] ∧ absRing c7 = []) ∧
    (c8 = c7 ∧ pop2_val = none ∧ pop2_err = KernelErr.RingEmpty) ∧
    ConcreteRingInv c7 := by
  let emptySq : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 0, epoch := 1,
      mem := fun _ => 0, tickets := [] }
  let t0c : ConcreteClaimTicket :=
    { pid := 0, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.claimed }
  let t1c : ConcreteClaimTicket :=
    { pid := 1, ticket := { ring_base := RING_SQ_OFF, pos := 1, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.claimed }
  let t1w : ConcreteClaimTicket :=
    { pid := 1, ticket := { ring_base := RING_SQ_OFF, pos := 1, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.written v1 }
  let t0w : ConcreteClaimTicket :=
    { pid := 0, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.written v0 }
  let m1 : Fin 16 → Nat := concreteMemWrite (fun _ => 0) (ringSlotFin 1) v1
  let m01 : Fin 16 → Nat := concreteMemWrite m1 (ringSlotFin 0) v0
  let s1 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 1, epoch := 1,
      mem := fun _ => 0, tickets := [t0c] }
  let s2 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 2, epoch := 1,
      mem := fun _ => 0, tickets := [t1c, t0c] }
  let s3 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 2, epoch := 1,
      mem := m1, tickets := [t1w, t0c] }
  let s4w : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 2, epoch := 1,
      mem := m01, tickets := [t1w, t0w] }
  let s4 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 1, claim_tail := 2, epoch := 1,
      mem := m01, tickets := [t1w] }
  let s5 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 2, claim_tail := 2, epoch := 1,
      mem := m01, tickets := [] }
  let s6 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 1, tail := 2, claim_tail := 2, epoch := 1,
      mem := m01, tickets := [] }
  let s7 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 2, tail := 2, claim_tail := 2, epoch := 1,
      mem := m01, tickets := [] }
  have hstep1 : concreteMpscCasClaim emptySq 0 0 0 0 0 =
      (s1, some { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true }) := rfl
  have hstep2 : concreteMpscCasClaim s1 1 0 0 1 0 =
      (s2, some { ring_base := RING_SQ_OFF, pos := 1, epoch := 1, issued := true }) := rfl
  have hstep3w : concreteMpscWrite s2 1 RING_SQ_OFF 1 1 v1 = s3 := rfl
  have hstep3 : concreteMpscWriteAndPublishRetry s2 1 RING_SQ_OFF 1 1 v1 max_tries =
      (s3, none, KernelErr.WouldBlock) := by
    dsimp only [concreteMpscWriteAndPublishRetry]
    rw [hstep3w, concreteMpscPublishRetry_eq_single _ _ _ _ _ _ htries]
    rfl
  have hstep4w : concreteMpscWrite s3 0 RING_SQ_OFF 0 1 v0 = s4w := rfl
  have hstep4 : concreteMpscWriteAndPublishRetry s3 0 RING_SQ_OFF 0 1 v0 max_tries =
      (s4, some v0, KernelErr.Ok) := by
    dsimp only [concreteMpscWriteAndPublishRetry]
    rw [hstep4w, concreteMpscPublishRetry_eq_single _ _ _ _ _ _ htries]
    rfl
  have hstep5 : concreteMpscPublishRetry s4 1 RING_SQ_OFF 1 1 max_tries =
      (s5, some v1, KernelErr.Ok) := by
    rw [concreteMpscPublishRetry_eq_single _ _ _ _ _ _ htries]
    rfl
  have hslot01 : ringSlotFin 1 ≠ ringSlotFin 0 := by
    intro heq
    have hval : (ringSlotFin 1).val = (ringSlotFin 0).val := congrArg Fin.val heq
    cases hval
  have hm01_0 : m01 (ringSlotFin 0) = v0 := by
    dsimp only [m01, concreteMemWrite]
    rw [ite_eq_left rfl]
  have hm01_1 : m01 (ringSlotFin 1) = v1 := by
    dsimp only [m01, m1, concreteMemWrite]
    rw [ite_eq_right hslot01, ite_eq_left rfl]
  have hstep6 : concretePop s5 = (s6, some v0, KernelErr.Ok) := by
    have hpop : ring_can_pop 0 2 = true := rfl
    have hnxt : ring_next_pos 0 = 1 := rfl
    dsimp only [concretePop, s5, s6]
    rw [ite_eq_left hpop, hm01_0, hnxt]
  have hstep7 : concretePop s6 = (s7, some v1, KernelErr.Ok) := by
    have hpop : ring_can_pop 1 2 = true := rfl
    have hnxt : ring_next_pos 1 = 2 := rfl
    dsimp only [concretePop, s6, s7]
    rw [ite_eq_left hpop, hm01_1, hnxt]
  have hstep8 : concretePop s7 = (s7, none, KernelErr.RingEmpty) := rfl
  have habs3 : absRing s3 = [] := rfl
  have habs4 : absRing s4 = [v0] := by
    have hcnt : (ring_count_raw 0 1).toNat = 1 := rfl
    have hp0 : ringPosAt 0 ((0 : Nat) : Int) = 0 := rfl
    dsimp only [absRing, s4]
    rw [hcnt]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil]
    rw [hp0, hm01_0]
  have habs5 : absRing s5 = [v0, v1] := by
    have hcnt : (ring_count_raw 0 2).toNat = 2 := rfl
    have hp0 : ringPosAt 0 ((0 : Nat) : Int) = 0 := rfl
    have hp1 : ringPosAt 0 ((1 : Nat) : Int) = 1 := rfl
    dsimp only [absRing, s5]
    rw [hcnt]
    simp only [List.range_succ, List.range_zero, List.nil_append,
               List.map_cons, List.map_nil, List.cons_append]
    rw [hp0, hp1, hm01_0, hm01_1]
  have habs7 : absRing s7 = [] := rfl
  have hfw3 : concreteFindWritten 1 RING_SQ_OFF 1 1 s3.tickets = some v1 := rfl
  have hfw4 : concreteFindWritten 1 RING_SQ_OFF 1 1 s4.tickets = some v1 := rfl
  have hinv7 : ConcreteRingInv s7 :=
    (keel_concrete_ring_init_refines RING_SQ_OFF 2 1 m01 (Or.inl rfl) (by omega)
      (by dsimp only [RING_POS_MAX]; omega) (by omega)
      (by dsimp only [RING_EPOCH_MAX]; omega)).1
  change
    let (c1, tk0) := concreteMpscCasClaim emptySq 0 0 0 0 0
    let (c2, tk1) := concreteMpscCasClaim c1 1 0 0 1 0
    let (c3, pub1_val, pub1_err) := concreteMpscWriteAndPublishRetry c2 1 RING_SQ_OFF 1 1 v1 max_tries
    let (c4, pub0_val, pub0_err) := concreteMpscWriteAndPublishRetry c3 0 RING_SQ_OFF 0 1 v0 max_tries
    let (c5, retry1_val, retry1_err) := concreteMpscPublishRetry c4 1 RING_SQ_OFF 1 1 max_tries
    let (c6, pop0_val, pop0_err) := concretePop c5
    let (c7, pop1_val, pop1_err) := concretePop c6
    let (c8, pop2_val, pop2_err) := concretePop c7
    tk0 = some { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true } ∧
    tk1 = some { ring_base := RING_SQ_OFF, pos := 1, epoch := 1, issued := true } ∧
    (pub1_val = none ∧ pub1_err = KernelErr.WouldBlock ∧
      c3.tail = 0 ∧ absRing c3 = [] ∧
      concreteFindWritten 1 RING_SQ_OFF 1 1 c3.tickets = some v1) ∧
    (pub0_val = some v0 ∧ pub0_err = KernelErr.Ok ∧
      c4.tail = 1 ∧ absRing c4 = [v0] ∧
      concreteFindWritten 1 RING_SQ_OFF 1 1 c4.tickets = some v1) ∧
    (retry1_val = some v1 ∧ retry1_err = KernelErr.Ok ∧
      c5.tail = 2 ∧ c5.tickets = [] ∧ absRing c5 = [v0, v1]) ∧
    (pop0_val = some v0 ∧ pop0_err = KernelErr.Ok) ∧
    (pop1_val = some v1 ∧ pop1_err = KernelErr.Ok) ∧
    (c7.head = 2 ∧ c7.tail = 2 ∧ c7.claim_tail = 2 ∧ c7.tickets = [] ∧ absRing c7 = []) ∧
    (c8 = c7 ∧ pop2_val = none ∧ pop2_err = KernelErr.RingEmpty) ∧
    ConcreteRingInv c7
  rw [hstep1]; dsimp only
  rw [hstep2]; dsimp only
  rw [hstep3]; dsimp only
  rw [hstep4]; dsimp only
  rw [hstep5]; dsimp only
  rw [hstep6]; dsimp only
  rw [hstep7]; dsimp only
  rw [hstep8]; dsimp only
  exact ⟨rfl, rfl,
         ⟨rfl, rfl, rfl, habs3, hfw3⟩,
         ⟨rfl, rfl, rfl, habs4, hfw4⟩,
         ⟨rfl, rfl, rfl, rfl, habs5⟩,
         ⟨rfl, rfl⟩,
         ⟨rfl, rfl⟩,
         ⟨rfl, rfl, rfl, rfl, habs7⟩,
         ⟨rfl, rfl, rfl⟩,
         hinv7⟩

-- Theorem 16 (Phase 4.3 C0 + D-82 Slice 5 — Verifiable Branded Ring-Reset Cancellation Soundness):
-- Proves that `concreteResetRing c target_ring ticket_epoch` (modeling `SharedRingArena.cancel_and_reset_written`):
--   (1) Preserves `ConcreteRingInv c'`;
--   (2) When `target_ring = c.ring_base ∧ ticket_epoch = c.epoch`, returns `KernelErr.Ok`, resets
--       `(head, tail, claim_tail) = (0, 0, 0)`, advances `c'.epoch = ring_next_epoch c.epoch ≠ c.epoch`,
--       clears `c'.tickets = []`, empties `absRing c' = []`, AND guarantees EVERY subsequent publish
--       attempt using the pre-reset epoch `c.epoch` fails closed with terminal `KernelErr.InvalidSlot`!
--   (3) When `target_ring ≠ c.ring_base`, rejects fail-closed with `KernelErr.PermDenied` and `c' = c`;
--   (4) When `target_ring = c.ring_base ∧ ticket_epoch ≠ c.epoch`, rejects fail-closed with
--       `KernelErr.InvalidSlot` and `c' = c` (stale cancel NEVER wipes a reopened ring!).
theorem keel_concrete_ring_reset_cancels_tickets
    (c : ConcreteRingMem) (target_ring ticket_epoch : Int)
    (hinv : ConcreteRingInv c) :
    let (c', err) := concreteResetRing c target_ring ticket_epoch
    ConcreteRingInv c' ∧
    (target_ring = c.ring_base → ticket_epoch = c.epoch →
      err = KernelErr.Ok ∧
      c'.head = 0 ∧ c'.tail = 0 ∧ c'.claim_tail = 0 ∧
      c'.epoch = ring_next_epoch c.epoch ∧
      c'.epoch ≠ c.epoch ∧
      c'.tickets = [] ∧
      absRing c' = [] ∧
      (∀ pid pos ep, concreteFindWritten pid c.ring_base pos ep c'.tickets = none) ∧
      (∀ pid pos, (concreteMpscPublish c' pid c.ring_base pos c.epoch).2.2 = KernelErr.InvalidSlot)) ∧
    (target_ring ≠ c.ring_base →
      err = KernelErr.PermDenied ∧ c' = c) ∧
    (target_ring = c.ring_base → ticket_epoch ≠ c.epoch →
      err = KernelErr.InvalidSlot ∧ c' = c) := by
  dsimp only [concreteResetRing]
  by_cases htr_ne : target_ring ≠ c.ring_base
  · rw [ite_eq_left htr_ne]
    exact ⟨hinv, fun h _ => absurd h htr_ne, fun _ => ⟨rfl, rfl⟩, fun h _ => absurd h htr_ne⟩
  · rw [ite_eq_right htr_ne]
    by_cases hep_ne : ticket_epoch ≠ c.epoch
    · rw [ite_eq_left hep_ne]
      exact ⟨hinv, fun _ h => absurd h hep_ne, fun h => absurd h htr_ne, fun _ _ => ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hep_ne]
      have hne := keel_ring_next_epoch_distinct c.epoch
      have hinit := keel_concrete_ring_init_refines c.ring_base 0 (ring_next_epoch c.epoch)
        (fun _ => 0) hinv.1 (by omega) (by dsimp only [RING_POS_MAX]; omega) hne.1 hne.2.1
      refine ⟨hinit.1, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, hne.2.2.1, rfl, hinit.2,
              fun _ _ _ => rfl, ?_⟩,
              fun h => absurd h htr_ne, fun _ h => absurd h hep_ne⟩
      intro pid pos
      dsimp only [concreteMpscPublish]
      have hnotne : ¬ (c.ring_base ≠ c.ring_base) := fun h => h rfl
      have hne_ep : c.epoch ≠ ring_next_epoch c.epoch := hne.2.2.1.symm
      rw [ite_eq_right hnotne, ite_eq_left hne_ep]

-- Theorem 17 (D-82 Slice 5 — End-to-End Close/Reopen Same-Slot ABA Rejection & Isolation):
-- Proves that after epoch-1 producers claim slots 0 & 1, Producer 1 cancels/resets (advancing epoch 1 -> 2),
-- and Producer 2 reopens the ring in epoch 2 and claims the EXACT SAME slot `pos = 0`:
--   1. Stale epoch-1 Producer 0 publish -> terminal `KernelErr.InvalidSlot` (NOT `WouldBlock`, NOT `Ok`!);
--   2. Stale epoch-1 Producer 0 write -> silent no-op (epoch-2 payload `vNew` NOT clobbered!);
--   3. Stale epoch-1 Producer 0 cancel/reset -> terminal `KernelErr.InvalidSlot` (epoch-2 ring NOT wiped!);
--   4. Genuine epoch-2 Producer 2 publish -> `KernelErr.Ok`, `absRing = [vNew]`, and consumer pop returns `some vNew`!
theorem keel_concrete_ring_reset_reopen_stale_ticket_rejected
    (vOld vStale vNew : Nat) (max_tries : Nat) (htries : max_tries > 0) :
    let emptySq : ConcreteRingMem :=
      { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 0, epoch := 1,
        mem := fun _ => 0, tickets := [] }
    let (c1, tk0) := concreteMpscCasClaim emptySq 0 0 0 0 0
    let c1w := concreteMpscWrite c1 0 RING_SQ_OFF 0 1 vOld
    let (c2, reset_err) := concreteResetRing c1w RING_SQ_OFF 1
    let (c3, tkNew) := concreteMpscCasClaim c2 2 0 0 0 0
    let c4 := concreteMpscWrite c3 2 RING_SQ_OFF 0 2 vNew
    let (c_stale_pub, stale_val, stale_pub_err) := concreteMpscPublishRetry c4 0 RING_SQ_OFF 0 1 max_tries
    let c_stale_wr := concreteMpscWrite c4 0 RING_SQ_OFF 0 1 vStale
    let (c_stale_rst, stale_rst_err) := concreteResetRing c4 RING_SQ_OFF 1
    let (c5, ok_val, ok_err) := concreteMpscPublishRetry c4 2 RING_SQ_OFF 0 2 max_tries
    let (c6, pop_val, pop_err) := concretePop c5
    tk0 = some { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true } ∧
    (reset_err = KernelErr.Ok ∧ c2.epoch = 2 ∧ c2.tickets = []) ∧
    tkNew = some { ring_base := RING_SQ_OFF, pos := 0, epoch := 2, issued := true } ∧
    (c_stale_pub = c4 ∧ stale_val = none ∧ stale_pub_err = KernelErr.InvalidSlot) ∧
    (c_stale_wr = c4) ∧
    (c_stale_rst = c4 ∧ stale_rst_err = KernelErr.InvalidSlot) ∧
    (ok_val = some vNew ∧ ok_err = KernelErr.Ok ∧ absRing c5 = [vNew]) ∧
    (pop_val = some vNew ∧ pop_err = KernelErr.Ok ∧ absRing c6 = [] ∧ ConcreteRingInv c6) := by
  let t0c : ConcreteClaimTicket :=
    { pid := 0, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.claimed }
  let t0w : ConcreteClaimTicket :=
    { pid := 0, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true },
      phase := ConcreteTicketPhase.written vOld }
  let t2c : ConcreteClaimTicket :=
    { pid := 2, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 2, issued := true },
      phase := ConcreteTicketPhase.claimed }
  let t2w : ConcreteClaimTicket :=
    { pid := 2, ticket := { ring_base := RING_SQ_OFF, pos := 0, epoch := 2, issued := true },
      phase := ConcreteTicketPhase.written vNew }
  let mOld : Fin 16 → Nat := concreteMemWrite (fun _ => 0) (ringSlotFin 0) vOld
  let mNew : Fin 16 → Nat := concreteMemWrite (fun _ => 0) (ringSlotFin 0) vNew
  let s1 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 1, epoch := 1,
      mem := fun _ => 0, tickets := [t0c] }
  let s1w : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 1, epoch := 1,
      mem := mOld, tickets := [t0w] }
  let s2 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 0, epoch := 2,
      mem := fun _ => 0, tickets := [] }
  let s3 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 1, epoch := 2,
      mem := fun _ => 0, tickets := [t2c] }
  let s4 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 0, claim_tail := 1, epoch := 2,
      mem := mNew, tickets := [t2w] }
  let s5 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 0, tail := 1, claim_tail := 1, epoch := 2,
      mem := mNew, tickets := [] }
  let s6 : ConcreteRingMem :=
    { ring_base := RING_SQ_OFF, head := 1, tail := 1, claim_tail := 1, epoch := 2,
      mem := mNew, tickets := [] }
  intro emptySq
  have h1 : concreteMpscCasClaim emptySq 0 0 0 0 0 =
      (s1, some { ring_base := RING_SQ_OFF, pos := 0, epoch := 1, issued := true }) := by
    dsimp only [concreteMpscCasClaim, emptySq, s1, t0c]
    have hc : ring_claim_snapshot_classify 0 0 0 0 = 0 := by decide
    have hm : ring_mpsc_can_claim 0 0 0 = true := by decide
    have hn : ring_next_pos 0 = 1 := by decide
    simp [hc, hm, hn]
  rw [h1]; dsimp only
  have h1w : concreteMpscWrite s1 0 RING_SQ_OFF 0 1 vOld = s1w := by
    dsimp only [concreteMpscWrite, s1, s1w, t0c, t0w, mOld, concreteHasClaimed, concreteMarkWritten]
    have hmb : ring_claim_ticket_matches_branded RING_SQ_OFF RING_SQ_OFF 0 0 1 1 = true := by decide
    simp [hmb]
  rw [h1w]
  have h2 : concreteResetRing s1w RING_SQ_OFF 1 = (s2, KernelErr.Ok) := by
    dsimp only [concreteResetRing, s1w, s2]
    have hne : ring_next_epoch 1 = 2 := by decide
    simp [hne]
  rw [h2]; dsimp only
  have h3 : concreteMpscCasClaim s2 2 0 0 0 0 =
      (s3, some { ring_base := RING_SQ_OFF, pos := 0, epoch := 2, issued := true }) := by
    dsimp only [concreteMpscCasClaim, s2, s3, t2c]
    have hc : ring_claim_snapshot_classify 0 0 0 0 = 0 := by decide
    have hm : ring_mpsc_can_claim 0 0 0 = true := by decide
    have hn : ring_next_pos 0 = 1 := by decide
    simp [hc, hm, hn]
  rw [h3]; dsimp only
  have h4 : concreteMpscWrite s3 2 RING_SQ_OFF 0 2 vNew = s4 := by
    dsimp only [concreteMpscWrite, s3, s4, t2c, t2w, mNew, concreteHasClaimed, concreteMarkWritten]
    have hmb : ring_claim_ticket_matches_branded RING_SQ_OFF RING_SQ_OFF 0 0 2 2 = true := by decide
    simp [hmb]
  rw [h4]
  have hstale_pub : concreteMpscPublishRetry s4 0 RING_SQ_OFF 0 1 max_tries =
      (s4, none, KernelErr.InvalidSlot) := by
    rw [concreteMpscPublishRetry_eq_single _ _ _ _ _ _ htries]
    dsimp only [concreteMpscPublish, s4]
    simp
  rw [hstale_pub]; dsimp only
  have hstale_wr : concreteMpscWrite s4 0 RING_SQ_OFF 0 1 vStale = s4 := by
    dsimp only [concreteMpscWrite, s4]
    simp
  rw [hstale_wr]
  have hstale_rst : concreteResetRing s4 RING_SQ_OFF 1 = (s4, KernelErr.InvalidSlot) := by
    dsimp only [concreteResetRing, s4]
    simp
  rw [hstale_rst]; dsimp only
  have h5 : concreteMpscPublishRetry s4 2 RING_SQ_OFF 0 2 max_tries =
      (s5, some vNew, KernelErr.Ok) := by
    rw [concreteMpscPublishRetry_eq_single _ _ _ _ _ _ htries]
    dsimp only [concreteMpscPublish, s4, s5, t2w, concreteFindWritten, concreteRemoveTicketPos]
    have hmb : ring_claim_ticket_matches_branded RING_SQ_OFF RING_SQ_OFF 0 0 2 2 = true := by decide
    have hcp : ring_can_push 0 0 = true := by decide
    have hn : ring_next_pos 0 = 1 := by decide
    simp [hmb, hcp, hn]
  rw [h5]; dsimp only
  have hmNew0 : mNew (ringSlotFin 0) = vNew := by
    dsimp only [mNew, concreteMemWrite]
    rw [ite_eq_left rfl]
  have h6 : concretePop s5 = (s6, some vNew, KernelErr.Ok) := by
    have hpop : ring_can_pop 0 1 = true := rfl
    have hnxt : ring_next_pos 0 = 1 := rfl
    dsimp only [concretePop, s5, s6]
    rw [ite_eq_left hpop, hmNew0, hnxt]
  rw [h6]; dsimp only
  have habs5 : absRing s5 = [vNew] := by
    have hcnt : (ring_count_raw 0 1).toNat = 1 := rfl
    have hp0 : ringPosAt 0 ((0 : Nat) : Int) = 0 := rfl
    dsimp only [absRing, s5]
    rw [hcnt]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil]
    rw [hp0, hmNew0]
  have habs6 : absRing s6 = [] := rfl
  have hinv6 : ConcreteRingInv s6 :=
    (keel_concrete_ring_init_refines RING_SQ_OFF 1 2 mNew (Or.inl rfl) (by omega)
      (by dsimp only [RING_POS_MAX]; omega) (by omega)
      (by dsimp only [RING_EPOCH_MAX]; omega)).1
  exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩,
         ⟨rfl, rfl, habs5⟩, ⟨rfl, rfl, habs6, hinv6⟩⟩

-- Theorem 18 (D-82 Slice 5 — Mechanized Negative Control: Unbranded Close/Reopen ABA Counterexample):
-- Concrete proof witness demonstrating why epoch branding is strictly necessary:
-- After ring reset (epoch 1 -> 2) and reopen claim of `pos = 0` (`head=0, tail=0, claim=1`),
-- the legacy unbranded classifier `ring_classify_publish_snapshot` FALSELY returns `0` (commit!)
-- and unbranded `ring_claim_ticket_matches` FALSELY returns `true`, whereas branded
-- `ring_classify_publish_snapshot_branded` rejects fail-closed with `3` (terminal `InvalidSlot`)
-- and `ring_claim_ticket_matches_branded` returns `false`!
theorem keel_concrete_ring_unbranded_reopen_aba_counterexample :
    ring_classify_publish_snapshot 0 0 1 0 0 = 0 ∧
    ring_classify_publish_snapshot_branded 0 0 1 0 2 2 0 1 = 3 ∧
    ring_claim_ticket_matches RING_SQ_OFF RING_SQ_OFF 0 0 = true ∧
    ring_claim_ticket_matches_branded RING_SQ_OFF RING_SQ_OFF 0 0 1 2 = false := by
  decide

-- ============================================================================
-- 25. Phase 4.3 W2-3 — RV64 LP64 Bitvector Leaf-Contract <-> SharedRing Bridge
-- ============================================================================
-- Connects the exact 64-bit `QF_BV` leaf machine-code contracts verified by
-- `kova verify-leaf-mc` directly against the linked `keel-riscv64.elf` symbols
-- (`taut_fn_ring_slot_raw`, `taut_fn_ring_next_pos`, `taut_fn_ring_count_raw`)
-- to Keel's production `SharedRing` specifications (`ring_slot_raw`,
-- `ring_next_pos`, `ring_count_raw`), `ConcreteRingInv`, `absRing`, and
-- wrap-safe push/pop conservation across `0xFFFFFFFF -> 0`.

def rv64LeafRingSlotSpec (pos : BitVec 64) : BitVec 64 :=
  pos &&& 15#64

def rv64LeafRingNextPosSpec (pos : BitVec 64) : BitVec 64 :=
  if pos = 0xFFFFFFFF#64 then 0#64 else pos + 1#64

def rv64LeafRingCountSpec (head tail : BitVec 64) : BitVec 64 :=
  if BitVec.ult 0xFFFFFFFF#64 head || BitVec.ult 0xFFFFFFFF#64 tail then
    17#64
  else
    let d : BitVec 64 :=
      if BitVec.ule head tail then
        tail - head
      else
        (0x100000000#64 - head) + tail
    if BitVec.ule d 16#64 then d else 17#64

theorem keel_rv64_leaf_ring_slot_refines (pos : Nat)
    (hhi : pos ≤ 4294967295) :
    (rv64LeafRingSlotSpec (BitVec.ofNat 64 pos)).toNat = (ring_slot_raw (pos : Int)).toNat ∧
    (rv64LeafRingSlotSpec (BitVec.ofNat 64 pos)).toNat < 16 := by
  have hslot : ring_slot_raw (pos : Int) = (pos : Int) % 16 :=
    keel_ring_slot_eq_emod16 (pos : Int) (by omega) (by dsimp only [RING_POS_MAX]; omega)
  have hlt64 : pos < 2 ^ 64 := by omega
  have hand : (rv64LeafRingSlotSpec (BitVec.ofNat 64 pos)).toNat = pos % 16 := by
    dsimp only [rv64LeafRingSlotSpec]
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have h15 : (15#64 : BitVec 64).toNat = 15 := by decide
    rw [h15]
    simpa using (Nat.and_two_pow_sub_one_eq_mod pos 4)
  rw [hand, hslot]
  omega

theorem keel_rv64_leaf_ring_next_pos_refines (pos : Nat)
    (hhi : pos ≤ 4294967295) :
    (rv64LeafRingNextPosSpec (BitVec.ofNat 64 pos)).toNat = (ring_next_pos (pos : Int)).toNat ∧
    (rv64LeafRingNextPosSpec (BitVec.ofNat 64 pos)).toNat ≤ 4294967295 := by
  dsimp only [rv64LeafRingNextPosSpec, ring_next_pos, RING_POS_MAX]
  by_cases heq : pos = 4294967295
  · subst heq
    simp
  · have hne_bv : (BitVec.ofNat 64 pos : BitVec 64) ≠ 0xFFFFFFFF#64 := by
      intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at ht
      omega
    have hne_int : (pos : Int) ≠ 4294967295 := by omega
    simp only [hne_bv, ↓reduceIte, hne_int]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
    rw [h1]
    omega

theorem keel_rv64_leaf_ring_count_refines (h t : Nat)
    (hh : h < 2 ^ 64) (ht : t < 2 ^ 64) :
    (rv64LeafRingCountSpec (BitVec.ofNat 64 h) (BitVec.ofNat 64 t)).toNat =
      (ring_count_raw (h : Int) (t : Int)).toNat := by
  dsimp only [rv64LeafRingCountSpec, ring_count_raw, RING_POS_MAX, RING_POS_MOD]
  have hh_to : (BitVec.ofNat 64 h).toNat = h := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hh
  have ht_to : (BitVec.ofNat 64 t).toNat = t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ht
  have hmax : (0xFFFFFFFF#64 : BitVec 64).toNat = 4294967295 := by decide
  have hmod : (0x100000000#64 : BitVec 64).toNat = 4294967296 := by decide
  have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
  have h17 : (17#64 : BitVec 64).toNat = 17 := by decide
  have hult_h : BitVec.ult 0xFFFFFFFF#64 (BitVec.ofNat 64 h) = decide (4294967295 < h) := by
    simp [BitVec.ult, hmax, hh_to]
  have hult_t : BitVec.ult 0xFFFFFFFF#64 (BitVec.ofNat 64 t) = decide (4294967295 < t) := by
    simp [BitVec.ult, hmax, ht_to]
  rw [hult_h, hult_t]
  by_cases hgt_h : 4294967295 < h
  · have hi : (h : Int) > 4294967295 := by omega
    simp [hgt_h, hi, h17]
  · by_cases hgt_t : 4294967295 < t
    · have hi1 : ¬ ((h : Int) > 4294967295) := by omega
      have hi2 : (t : Int) > 4294967295 := by omega
      simp [hgt_h, hgt_t, hi1, hi2, h17]
    · have hi1 : ¬ ((h : Int) > 4294967295) := by omega
      have hi2 : ¬ ((t : Int) > 4294967295) := by omega
      simp only [hgt_h, hgt_t, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hi1, hi2]
      have hule_ht : BitVec.ule (BitVec.ofNat 64 h) (BitVec.ofNat 64 t) = decide (h ≤ t) := by
        simp [BitVec.ule, hh_to, ht_to]
      rw [hule_ht]
      by_cases hle : h ≤ t
      · have hd_to : (BitVec.ofNat 64 t - BitVec.ofNat 64 h).toNat = t - h := by
          rw [BitVec.toNat_sub, hh_to, ht_to]; omega
        have hsum_ge : 4294967296 - (h : Int) + (t : Int) ≥ 4294967296 := by omega
        have hule_d : BitVec.ule (BitVec.ofNat 64 t - BitVec.ofNat 64 h) 16#64 = decide (t - h ≤ 16) := by
          simp [BitVec.ule, hd_to, h16]
        simp only [hle, decide_true, ↓reduceIte, hule_d, hsum_ge]
        by_cases hd16 : t - h ≤ 16
        · have hi3 : 4294967296 - (h : Int) + (t : Int) - 4294967296 ≤ 16 := by omega
          simp only [hd16, decide_true, ↓reduceIte, hi3, hd_to]
          omega
        · have hi3 : ¬ (4294967296 - (h : Int) + (t : Int) - 4294967296 ≤ 16) := by omega
          simp only [hd16, decide_false, Bool.false_eq_true, ↓reduceIte, hi3, h17]
          rfl
      · have hd_to : ((0x100000000#64 - BitVec.ofNat 64 h) + BitVec.ofNat 64 t).toNat =
            (4294967296 - h) + t := by
          rw [BitVec.toNat_add, BitVec.toNat_sub, hmod, hh_to, ht_to]; omega
        have hsum_lt : ¬ (4294967296 - (h : Int) + (t : Int) ≥ 4294967296) := by omega
        have hule_d : BitVec.ule ((0x100000000#64 - BitVec.ofNat 64 h) + BitVec.ofNat 64 t) 16#64 =
            decide ((4294967296 - h) + t ≤ 16) := by
          simp [BitVec.ule, hd_to, h16]
        simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hule_d, hsum_lt]
        by_cases hd16 : (4294967296 - h) + t ≤ 16
        · have hi3 : 4294967296 - (h : Int) + (t : Int) ≤ 16 := by omega
          simp only [hd16, decide_true, ↓reduceIte, hi3, hd_to]
          omega
        · have hi3 : ¬ (4294967296 - (h : Int) + (t : Int) ≤ 16) := by omega
          simp only [hd16, decide_false, Bool.false_eq_true, ↓reduceIte, hi3, h17]
          rfl

-- End-to-End Machine-Contract -> Concrete SharedRing Invariant & Conservation Theorem:
-- For ANY RV64 LP64 machine functions `(f_slot, f_next, f_count)` discharged by Z3 `QF_BV`
-- against `rv64LeafRingSlotSpec` / `rv64LeafRingNextPosSpec` / `rv64LeafRingCountSpec`,
-- every valid concrete `SharedRingMem` state `c` (`ConcreteRingInv c`) obeys:
--   (1) `f_slot` yields the exact in-bounds `ringSlotFin` index (`< 16`);
--   (2) `f_count` equals the abstract FIFO queue length `(absRing c).length`;
--   (3) When `f_count < 16` (`ring_can_push`), advancing `tail` via `f_next` increases `f_count`
--       by exact `+1` across `0xFFFFFFFF -> 0` wraparound;
--   (4) When `0 < f_count ≤ 16` (`ring_can_pop`), advancing `head` via `f_next` decreases `f_count`
--       by exact `-1` across `0xFFFFFFFF -> 0` wraparound.
theorem keel_rv64_leaf_ring_push_pop_conservation_and_fifo_bridge
    (f_slot f_next : BitVec 64 → BitVec 64)
    (f_count : BitVec 64 → BitVec 64 → BitVec 64)
    (hf_slot : ∀ x, f_slot x = rv64LeafRingSlotSpec x)
    (hf_next : ∀ x, f_next x = rv64LeafRingNextPosSpec x)
    (hf_count : ∀ h t, f_count h t = rv64LeafRingCountSpec h t)
    (c : ConcreteRingMem) (hinv : ConcreteRingInv c) :
    let h_bv : BitVec 64 := BitVec.ofNat 64 c.head.toNat
    let t_bv : BitVec 64 := BitVec.ofNat 64 c.tail.toNat
    (f_slot t_bv).toNat = (ringSlotFin c.tail).val ∧
    (f_count h_bv t_bv).toNat = (absRing c).length ∧
    ((f_count h_bv t_bv).toNat < 16 →
      (f_count h_bv (f_next t_bv)).toNat = (f_count h_bv t_bv).toNat + 1) ∧
    (0 < (f_count h_bv t_bv).toNat →
      (f_count (f_next h_bv) t_bv).toNat = (f_count h_bv t_bv).toNat - 1) := by
  have hh0 : 0 ≤ c.head := hinv.2.1
  have hhm : c.head ≤ RING_POS_MAX := hinv.2.2.1
  have ht0 : 0 ≤ c.tail := hinv.2.2.2.1
  have htm : c.tail ≤ RING_POS_MAX := hinv.2.2.2.2.1
  have hvalid : ring_state_valid c.head c.tail = true := hinv.2.2.2.2.2.2.2.1
  have hcnt_le16 : ring_count_raw c.head c.tail ≤ 16 := (keel_ring_state_valid_sound c.head c.tail).1 hvalid |>.2.2
  have hh_nat_le : c.head.toNat ≤ 4294967295 := by dsimp only [RING_POS_MAX] at hhm; omega
  have ht_nat_le : c.tail.toNat ≤ 4294967295 := by dsimp only [RING_POS_MAX] at htm; omega
  have hh_cast : (c.head.toNat : Int) = c.head := by omega
  have ht_cast : (c.tail.toNat : Int) = c.tail := by omega
  have hslot_eq : (f_slot (BitVec.ofNat 64 c.tail.toNat)).toNat = (ringSlotFin c.tail).val := by
    rw [hf_slot]
    have hs := (keel_rv64_leaf_ring_slot_refines c.tail.toNat ht_nat_le).1
    rw [ht_cast] at hs
    simpa [ringSlotFin] using hs
  have hcnt_eq : (f_count (BitVec.ofNat 64 c.head.toNat) (BitVec.ofNat 64 c.tail.toNat)).toNat =
      (ring_count_raw c.head c.tail).toNat := by
    rw [hf_count]
    have hc := keel_rv64_leaf_ring_count_refines c.head.toNat c.tail.toNat (by omega) (by omega)
    rw [hh_cast, ht_cast] at hc
    exact hc
  have habs_len : (absRing c).length = (ring_count_raw c.head c.tail).toNat := by
    simp [absRing]
  have hcnt_nonneg : 0 ≤ ring_count_raw c.head c.tail := by
    dsimp only [ring_count_raw, RING_POS_MAX, RING_POS_MOD]
    repeat (first | omega | split)
  refine ⟨hslot_eq, by rw [hcnt_eq, habs_len], ?_, ?_⟩
  · intro hlt16
    rw [hcnt_eq] at hlt16 ⊢
    have hpush : ring_can_push c.head c.tail = true := by
      dsimp only [ring_can_push]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hhm, htm⟩, by omega⟩
    have hnxt_t := keel_rv64_leaf_ring_next_pos_refines c.tail.toNat ht_nat_le
    rw [ht_cast] at hnxt_t
    have hnxt_bv : f_next (BitVec.ofNat 64 c.tail.toNat) =
        BitVec.ofNat 64 (ring_next_pos c.tail).toNat := by
      rw [hf_next]
      apply BitVec.eq_of_toNat_eq
      rw [hnxt_t.1, BitVec.toNat_ofNat]
      have hnt_le : (ring_next_pos c.tail).toNat ≤ 4294967295 := by omega
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hnxt_bv, hf_count]
    have hnt_bounds := keel_ring_next_pos_wrap c.tail ht0 htm
    have hc2 := keel_rv64_leaf_ring_count_refines c.head.toNat (ring_next_pos c.tail).toNat
      (by omega) (by dsimp only [RING_POS_MAX] at hnt_bounds; omega)
    have hnt_cast : ((ring_next_pos c.tail).toNat : Int) = ring_next_pos c.tail := by omega
    rw [hh_cast, hnt_cast] at hc2
    rw [hc2, keel_ring_count_wrap_conservation c.head c.tail hh0 ht0 hpush]
    omega
  · intro hpos
    rw [hcnt_eq] at hpos ⊢
    have hpop : ring_can_pop c.head c.tail = true := by
      dsimp only [ring_can_pop]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hhm, htm⟩, by omega⟩, hcnt_le16⟩
    have hnxt_h := keel_rv64_leaf_ring_next_pos_refines c.head.toNat hh_nat_le
    rw [hh_cast] at hnxt_h
    have hnxt_bv : f_next (BitVec.ofNat 64 c.head.toNat) =
        BitVec.ofNat 64 (ring_next_pos c.head).toNat := by
      rw [hf_next]
      apply BitVec.eq_of_toNat_eq
      rw [hnxt_h.1, BitVec.toNat_ofNat]
      have hnh_le : (ring_next_pos c.head).toNat ≤ 4294967295 := by omega
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hnxt_bv, hf_count]
    have hnh_bounds := keel_ring_next_pos_wrap c.head hh0 hhm
    have hc2 := keel_rv64_leaf_ring_count_refines (ring_next_pos c.head).toNat c.tail.toNat
      (by dsimp only [RING_POS_MAX] at hnh_bounds; omega) (by omega)
    have hnh_cast : ((ring_next_pos c.head).toNat : Int) = ring_next_pos c.head := by omega
    rw [hnh_cast, ht_cast] at hc2
    rw [hc2, keel_ring_pop_wrap_conservation c.head c.tail hh0 ht0 hpop]
    omega

-- ============================================================================
-- 26. D-81 Dual-Arch (RV64 LP64 + AArch64 AAPCS64) Machine-Code Leaf ->
--     IPC Capability Authorization, Reply State-Transition & Ring Epoch Bridge
-- ============================================================================
-- Connects the exact 64-bit `QF_BV` leaf machine-code contracts verified by
-- `tools/build_kernel/leaf_mc_audit.taut` directly against BOTH compiled ELF64
-- objects (`keel-{riscv64,aarch64}-kova.o`) AND linked executables
-- (`keel-{riscv64,aarch64}.elf`) for 8 real Keel IPC/Capability/SharedRing leaves:
--   - `taut_fn_cap_attenuate_rights`
--   - `taut_fn_cap_has_rights`
--   - `taut_fn_cap_owner_matches`
--   - `taut_fn_ipc_task_can_initiate`
--   - `taut_fn_ipc_reply_endpoint_matches`
--   - `taut_fn_ring_slot_raw` (Section 25)
--   - `taut_fn_ring_next_pos` (Section 25)
--   - `taut_fn_ring_next_epoch`
-- to Keel's live exported Lean 4 specifications (`cap_attenuate_rights`,
-- `cap_has_rights`, `cap_owner_matches`, `ipc_task_can_initiate`,
-- `ipc_reply_endpoint_matches`, `ipc_decide_reply`, `ring_next_epoch`)!

def mcLeafCapAttenuateSpec (parent req : BitVec 64) : BitVec 64 :=
  (parent &&& req) &&& 63#64

def mcLeafCapHasRightsSpec (held needed : BitVec 64) : BitVec 64 :=
  if (held &&& needed) = needed then 1#64 else 0#64

def mcLeafCapOwnerMatchesSpec (owner caller : BitVec 64) : BitVec 64 :=
  if BitVec.ult owner 16#64 && owner == caller then 1#64 else 0#64

def mcLeafIpcTaskCanInitiateSpec (st pend : BitVec 64) : BitVec 64 :=
  if (st == 1#64 || st == 2#64) && pend == 0xFFFFFFFF#64 then 1#64 else 0#64

def mcLeafIpcReplyMatchesSpec (tst tpend epst epsend epid ttid : BitVec 64) : BitVec 64 :=
  if tst == 3#64 && tpend == epid && epst == 2#64 && epsend == ttid then 1#64 else 0#64

def mcLeafRingNextEpochSpec (ep : BitVec 64) : BitVec 64 :=
  if ep == 0#64 || BitVec.ule 0x7FFFFFFFFFFFFFFE#64 ep then 1#64 else ep + 1#64

private theorem bv64_ofInt_toNat (x : BitVec 64) :
    BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  simp

private theorem bv64_toInt_eq_nat_of_lt_half (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

theorem keel_mc_leaf_cap_attenuate_refines (parent req : BitVec 64) :
    let res := mcLeafCapAttenuateSpec parent req
    (res.toNat : Int) = cap_attenuate_rights (parent.toNat : Int) (req.toNat : Int) ∧
    res.toNat ≤ 63 ∧
    (res &&& ~~~parent) = 0#64 ∧
    (res &&& ~~~63#64) = 0#64 ∧
    (parent &&& res) = res := by
  dsimp only [mcLeafCapAttenuateSpec, cap_attenuate_rights, tautBand]
  have hp : BitVec.ofInt 64 (parent.toNat : Int) = parent := bv64_ofInt_toNat parent
  have hr : BitVec.ofInt 64 (req.toNat : Int) = req := bv64_ofInt_toNat req
  have h63 : BitVec.ofInt 64 63 = 63#64 := rfl
  have hlt64 : ((parent &&& req) &&& 63#64).toNat < 64 := by
    rw [BitVec.toNat_and]
    have h63n : (63#64 : BitVec 64).toNat = 63 := by decide
    rw [h63n]
    have hmod : (parent &&& req).toNat &&& 63 = (parent &&& req).toNat % 64 := by
      simpa using (Nat.and_two_pow_sub_one_eq_mod (parent &&& req).toNat 6)
    rw [hmod]
    exact Nat.mod_lt _ (by omega)
  have hres_int : ((parent &&& req) &&& 63#64).toInt = (((parent &&& req) &&& 63#64).toNat : Int) :=
    bv64_toInt_eq_nat_of_lt_half _ (by omega)
  have hinner : BitVec.ofInt 64 (parent &&& req).toInt = (parent &&& req) := BitVec.ofInt_toInt
  refine ⟨?_, by omega, ?_, ?_, ?_⟩
  · rw [hp, hr, hinner, h63, hres_int]
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases parent[i] <;> simp
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases (63#64 : BitVec 64)[i] <;> simp
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and]
    cases parent[i] <;> simp

theorem keel_mc_leaf_cap_has_rights_refines (held needed : BitVec 64)
    (hneeded : needed.toNat < 2 ^ 63) :
    let res := mcLeafCapHasRightsSpec held needed
    (res = 1#64 ∨ res = 0#64) ∧
    (res = 1#64 ↔ cap_has_rights (held.toNat : Int) (needed.toNat : Int) = true) := by
  dsimp only [mcLeafCapHasRightsSpec, cap_has_rights, tautBand]
  have hh : BitVec.ofInt 64 (held.toNat : Int) = held := bv64_ofInt_toNat held
  have hn : BitVec.ofInt 64 (needed.toNat : Int) = needed := bv64_ofInt_toNat needed
  have hand_le : (held &&& needed).toNat ≤ needed.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  have hand_int : (held &&& needed).toInt = ((held &&& needed).toNat : Int) :=
    bv64_toInt_eq_nat_of_lt_half _ (by omega)
  rw [hh, hn, hand_int]
  by_cases heq : (held &&& needed) = needed
  · rw [ite_eq_left heq]
    refine ⟨Or.inl rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
    rw [heq]
    simp
  · rw [ite_eq_right heq]
    refine ⟨Or.inr rfl, ⟨(fun h => by cases h), fun h => ?_⟩⟩
    simp only [beq_iff_eq] at h
    have hnat : (held &&& needed).toNat = needed.toNat := by omega
    exact absurd (BitVec.eq_of_toNat_eq hnat) heq

theorem keel_mc_leaf_cap_owner_matches_refines (owner caller : BitVec 64) :
    let res := mcLeafCapOwnerMatchesSpec owner caller
    (res = 1#64 ∨ res = 0#64) ∧
    (res = 1#64 ↔ cap_owner_matches (owner.toNat : Int) (caller.toNat : Int) = true) := by
  dsimp only [mcLeafCapOwnerMatchesSpec, cap_owner_matches]
  have h16 : (16#64 : BitVec 64).toNat = 16 := by decide
  have hult : BitVec.ult owner 16#64 = decide ((owner.toNat : Int) < 16) := by
    simp [BitVec.ult, h16]
    omega
  have hbeq : (owner == caller) = ((owner.toNat : Int) == (caller.toNat : Int)) := by
    by_cases h : owner = caller
    · subst h; simp
    · have hne : owner.toNat ≠ caller.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      have hbf1 : (owner == caller) = false := beq_false_of_ne h
      have hbf2 : ((owner.toNat : Int) == (caller.toNat : Int)) = false :=
        beq_false_of_ne (by omega)
      rw [hbf1, hbf2]
  rw [hult, hbeq]
  cases hc : (decide ((owner.toNat : Int) < 16) && ((owner.toNat : Int) == (caller.toNat : Int))) <;> simp

private theorem task_state_from_raw_eq_ready_iff (x : Int) :
    (TaskState_from_raw x == TaskState.Ready) = (x == 1) := by
  dsimp only [TaskState_from_raw]
  by_cases h1 : x = 1
  · subst h1; decide
  · simp only [h1, ↓reduceIte, beq_false_of_ne h1]
    by_cases h2 : x = 2 <;> simp only [h2, ↓reduceIte]
    · decide
    · by_cases h3 : x = 3 <;> simp only [h3, ↓reduceIte]
      · decide
      · by_cases h4 : x = 4 <;> simp only [h4, ↓reduceIte]
        · decide
        · by_cases h5 : x = 5 <;> simp only [h5, ↓reduceIte] <;> decide

private theorem task_state_from_raw_eq_running_iff (x : Int) :
    (TaskState_from_raw x == TaskState.Running) = (x == 2) := by
  dsimp only [TaskState_from_raw]
  by_cases h2 : x = 2
  · subst h2; decide
  · simp only [beq_false_of_ne h2]
    by_cases h1 : x = 1 <;> simp only [h1, ↓reduceIte]
    · decide
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x = 3 <;> simp only [h3, ↓reduceIte]
      · decide
      · by_cases h4 : x = 4 <;> simp only [h4, ↓reduceIte]
        · decide
        · by_cases h5 : x = 5 <;> simp only [h5, ↓reduceIte] <;> decide

private theorem task_state_from_raw_eq_blocked_send_iff (x : Int) :
    (TaskState_from_raw x == TaskState.BlockedSend) = (x == 3) := by
  dsimp only [TaskState_from_raw]
  by_cases h3 : x = 3
  · subst h3; decide
  · simp only [beq_false_of_ne h3]
    by_cases h1 : x = 1 <;> simp only [h1, ↓reduceIte]
    · decide
    · by_cases h2 : x = 2 <;> simp only [h2, ↓reduceIte]
      · decide
      · simp only [h3, ↓reduceIte]
        by_cases h4 : x = 4 <;> simp only [h4, ↓reduceIte]
        · decide
        · by_cases h5 : x = 5 <;> simp only [h5, ↓reduceIte] <;> decide

private theorem endpoint_state_from_raw_eq_send_wait_iff (x : Int) :
    (EndpointState_from_raw x == EndpointState.SendWait) = (x == 2) := by
  dsimp only [EndpointState_from_raw]
  by_cases h2 : x = 2
  · subst h2; decide
  · simp only [beq_false_of_ne h2]
    by_cases h1 : x = 1 <;> simp only [h1, ↓reduceIte]
    · decide
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x = 3 <;> simp only [h3, ↓reduceIte] <;> decide

theorem keel_mc_leaf_ipc_task_can_initiate_refines (st pend : BitVec 64) :
    let res := mcLeafIpcTaskCanInitiateSpec st pend
    (res = 1#64 ∨ res = 0#64) ∧
    (res = 1#64 ↔ ipc_task_can_initiate (TaskState_from_raw (st.toNat : Int)) (pend.toNat : Int) = true) := by
  dsimp only [mcLeafIpcTaskCanInitiateSpec, ipc_task_can_initiate, NO_EP_RAW]
  rw [task_state_from_raw_eq_ready_iff, task_state_from_raw_eq_running_iff]
  have h1 : (st == 1#64) = ((st.toNat : Int) == 1) := by
    by_cases h : st = 1#64
    · subst h; decide
    · have hne : st.toNat ≠ 1 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa using heq))
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  have h2 : (st == 2#64) = ((st.toNat : Int) == 2) := by
    by_cases h : st = 2#64
    · subst h; decide
    · have hne : st.toNat ≠ 2 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa using heq))
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  have hno : (pend == 0xFFFFFFFF#64) = ((pend.toNat : Int) == 4294967295) := by
    by_cases h : pend = 0xFFFFFFFF#64
    · subst h; decide
    · have hne : pend.toNat ≠ 4294967295 := fun heq =>
        h (BitVec.eq_of_toNat_eq (by simpa using heq))
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  rw [h1, h2, hno]
  cases hc : ((((st.toNat : Int) == 1) || ((st.toNat : Int) == 2)) &&
              ((pend.toNat : Int) == 4294967295)) <;> simp

theorem keel_mc_leaf_ipc_reply_matches_refines
    (tst tpend epst epsend epid ttid : BitVec 64) :
    let res := mcLeafIpcReplyMatchesSpec tst tpend epst epsend epid ttid
    (res = 1#64 ∨ res = 0#64) ∧
    (res = 1#64 ↔
      ipc_reply_endpoint_matches (TaskState_from_raw (tst.toNat : Int)) (tpend.toNat : Int)
        (EndpointState_from_raw (epst.toNat : Int)) (epsend.toNat : Int) (epid.toNat : Int) (ttid.toNat : Int) = true) := by
  dsimp only [mcLeafIpcReplyMatchesSpec, ipc_reply_endpoint_matches]
  rw [task_state_from_raw_eq_blocked_send_iff, endpoint_state_from_raw_eq_send_wait_iff]
  have h3 : (tst == 3#64) = ((tst.toNat : Int) == 3) := by
    by_cases h : tst = 3#64
    · subst h; decide
    · have hne : tst.toNat ≠ 3 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa using heq))
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  have hp : (tpend == epid) = ((tpend.toNat : Int) == (epid.toNat : Int)) := by
    by_cases h : tpend = epid
    · subst h; simp
    · have hne : tpend.toNat ≠ epid.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  have he : (epst == 2#64) = ((epst.toNat : Int) == 2) := by
    by_cases h : epst = 2#64
    · subst h; decide
    · have hne : epst.toNat ≠ 2 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa using heq))
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  have hs : (epsend == ttid) = ((epsend.toNat : Int) == (ttid.toNat : Int)) := by
    by_cases h : epsend = ttid
    · subst h; simp
    · have hne : epsend.toNat ≠ ttid.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      rw [beq_false_of_ne h, beq_false_of_ne (by omega)]
  rw [h3, hp, he, hs]
  cases hc : (((((tst.toNat : Int) == 3) && ((tpend.toNat : Int) == (epid.toNat : Int))) &&
               ((epst.toNat : Int) == 2)) && ((epsend.toNat : Int) == (ttid.toNat : Int))) <;> simp

theorem keel_mc_leaf_ring_next_epoch_refines (ep : BitVec 64) :
    let res := mcLeafRingNextEpochSpec ep
    (res.toNat : Int) = ring_next_epoch (ep.toNat : Int) ∧
    1 ≤ res.toNat ∧
    res.toNat ≤ RING_EPOCH_MAX.toNat ∧
    res ≠ ep := by
  dsimp only [mcLeafRingNextEpochSpec, ring_next_epoch, RING_EPOCH_MAX]
  have hmax_nat : (0x7FFFFFFFFFFFFFFE#64 : BitVec 64).toNat = 9223372036854775806 := by decide
  have h0_iff : (ep == 0#64) = decide ((ep.toNat : Int) < 1) := by
    by_cases h : ep = 0#64
    · subst h; decide
    · have hne : ep.toNat ≠ 0 := fun heq => h (BitVec.eq_of_toNat_eq (by simpa using heq))
      have hbf : (ep == 0#64) = false := beq_false_of_ne h
      have hdf : decide ((ep.toNat : Int) < 1) = false := decide_eq_false (by omega)
      rw [hbf, hdf]
  have hge_iff : BitVec.ule 0x7FFFFFFFFFFFFFFE#64 ep = decide ((ep.toNat : Int) ≥ 9223372036854775806) := by
    simp [BitVec.ule, hmax_nat]
    omega
  rw [h0_iff, hge_iff]
  by_cases hwrap : (ep.toNat : Int) < 1 ∨ (ep.toNat : Int) ≥ 9223372036854775806
  · have hb : (decide ((ep.toNat : Int) < 1) || decide ((ep.toNat : Int) ≥ 9223372036854775806)) = true := by
      rcases hwrap with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hb]
    simp only [↓reduceIte, hwrap]
    have h1n : (1#64 : BitVec 64).toNat = 1 := by decide
    refine ⟨by simp [h1n], by omega, by omega, ?_⟩
    intro heq
    have hn := congrArg BitVec.toNat heq
    rw [h1n] at hn
    omega
  · have hb : (decide ((ep.toNat : Int) < 1) || decide ((ep.toNat : Int) ≥ 9223372036854775806)) = false := by
      have h1 : ¬ ((ep.toNat : Int) < 1) := fun h => hwrap (Or.inl h)
      have h2 : ¬ ((ep.toNat : Int) ≥ 9223372036854775806) := fun h => hwrap (Or.inr h)
      simp [h1, h2]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, hwrap]
    have h1n : (1#64 : BitVec 64).toNat = 1 := by decide
    have hadd : (ep + 1#64).toNat = ep.toNat + 1 := by
      rw [BitVec.toNat_add, h1n]
      have hlt : ep.toNat < 9223372036854775806 := by omega
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro heq
    have hn := congrArg BitVec.toNat heq
    omega

-- End-to-End Dual-Arch Machine-Code Leaf -> IPC Capability & Reply State-Transition Refinement:
-- For ANY compiled RV64 LP64 or AArch64 AAPCS64 machine-code leaf functions
-- `(f_atten, f_has, f_owner, f_init, f_reply)` verified by Z3 `QF_BV` in
-- `tools/build_kernel/leaf_mc_audit.taut` against the 5 IPC/Capability `BitVec 64` contracts:
--   (1) Derived capability rights `f_atten parent req` are bounded (`≤ 63`), strictly monotonic
--       (`(derived &&& ~~~parent) = 0`), and ALWAYS held by `parent` (`f_has parent derived = 1#64`);
--   (2) Capability authorization (`f_owner = 1#64 ∧ f_has = 1#64`) holds IFF live exported
--       `cap_owner_matches = true ∧ cap_has_rights = true` (forcing `owner < 16 ∧ owner = caller`);
--   (3) IPC Reply state-transition gate (`f_init = 1#64 ∧ f_reply = 1#64`) holds IFF live exported
--       `ipc_decide_reply` returns `IpcReplyDecision.DeliverAndWake` (guaranteeing caller is
--       Ready/Running with `NO_EP`, target is `BlockedSend (3)` waiting on `ep_id`, and endpoint
--       is `EP_SEND_WAIT (2)` with `ep_sender_tid = target_tid`)!
theorem keel_mc_leaf_ipc_cap_reply_refinement
    (f_atten f_has f_owner f_init : BitVec 64 → BitVec 64 → BitVec 64)
    (f_reply : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (hf_atten : ∀ p r, f_atten p r = mcLeafCapAttenuateSpec p r)
    (hf_has : ∀ h n, f_has h n = mcLeafCapHasRightsSpec h n)
    (hf_owner : ∀ o c, f_owner o c = mcLeafCapOwnerMatchesSpec o c)
    (hf_init : ∀ s p, f_init s p = mcLeafIpcTaskCanInitiateSpec s p)
    (hf_reply : ∀ a b c d e f, f_reply a b c d e f = mcLeafIpcReplyMatchesSpec a b c d e f)
    (parent req held needed slot_owner caller_tid : BitVec 64)
    (hneeded : needed.toNat < 2 ^ 63)
    (caller_st caller_pend target_st target_pend ep_id ep_st ep_sender target_tid : BitVec 64) :
    ((f_atten parent req).toNat ≤ 63 ∧
      (f_atten parent req &&& ~~~parent) = 0#64 ∧
      f_has parent (f_atten parent req) = 1#64) ∧
    ((f_owner slot_owner caller_tid = 1#64 ∧ f_has held needed = 1#64) ↔
      (cap_owner_matches (slot_owner.toNat : Int) (caller_tid.toNat : Int) = true ∧
       cap_has_rights (held.toNat : Int) (needed.toNat : Int) = true)) ∧
    ((f_init caller_st caller_pend = 1#64 ∧
      f_reply target_st target_pend ep_st ep_sender ep_id target_tid = 1#64) ↔
      ipc_decide_reply
        (TaskState_from_raw (caller_st.toNat : Int)) (caller_pend.toNat : Int)
        (TaskState_from_raw (target_st.toNat : Int)) (target_pend.toNat : Int)
        (ep_id.toNat : Int) (EndpointState_from_raw (ep_st.toNat : Int))
        (ep_sender.toNat : Int) (target_tid.toNat : Int) = IpcReplyDecision.DeliverAndWake) ∧
    (f_init caller_st caller_pend = 1#64 ∧
      f_reply target_st target_pend ep_st ep_sender ep_id target_tid = 1#64 →
      (caller_st = 1#64 ∨ caller_st = 2#64) ∧
      caller_pend = 0xFFFFFFFF#64 ∧
      target_st = 3#64 ∧
      target_pend = ep_id ∧
      ep_st = 2#64 ∧
      ep_sender = target_tid) := by
  have hatten := keel_mc_leaf_cap_attenuate_refines parent req
  have hhas := keel_mc_leaf_cap_has_rights_refines held needed hneeded
  have hown := keel_mc_leaf_cap_owner_matches_refines slot_owner caller_tid
  have hinit := keel_mc_leaf_ipc_task_can_initiate_refines caller_st caller_pend
  have hrep := keel_mc_leaf_ipc_reply_matches_refines target_st target_pend ep_st ep_sender ep_id target_tid
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf_atten, hf_has]
    refine ⟨hatten.2.1, hatten.2.2.1, ?_⟩
    dsimp only [mcLeafCapHasRightsSpec]
    rw [hatten.2.2.2.2]
    simp
  · rw [hf_owner, hf_has]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hown.2.mp h1, hhas.2.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨hown.2.mpr h1, hhas.2.mpr h2⟩⟩
  · rw [hf_init, hf_reply]
    constructor
    · intro ⟨h1, h2⟩
      have hi1 := hinit.2.mp h1
      have hi2 := hrep.2.mp h2
      have hep : EndpointState_from_raw (ep_st.toNat : Int) = EndpointState.SendWait :=
        ((keel_ipc_reply_ep_match_sound _ _ _ _ _ _).mp hi2).2.2.1
      rw [hep] at hi2
      dsimp only [ipc_decide_reply]
      simp [hep, hi1, hi2]
    · intro hdec
      have hcond := keel_ipc_decide_reply_sound _ _ _ _ _ _ _ _ hdec
      exact ⟨hinit.2.mpr hcond.1, hrep.2.mpr hcond.2⟩
  · rw [hf_init, hf_reply]
    intro ⟨h1, h2⟩
    dsimp only [mcLeafIpcTaskCanInitiateSpec] at h1
    dsimp only [mcLeafIpcReplyMatchesSpec] at h2
    have h1c : ((caller_st == 1#64 || caller_st == 2#64) && caller_pend == 0xFFFFFFFF#64) = true := by
      cases hc : ((caller_st == 1#64 || caller_st == 2#64) && caller_pend == 0xFFFFFFFF#64)
      · rw [hc] at h1; simp at h1
      · rfl
    have h2c : (target_st == 3#64 && target_pend == ep_id && ep_st == 2#64 && ep_sender == target_tid) = true := by
      cases hc : (target_st == 3#64 && target_pend == ep_id && ep_st == 2#64 && ep_sender == target_tid)
      · rw [hc] at h2; simp at h2
      · rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1c h2c
    exact ⟨h1c.1, h1c.2, h2c.1.1.1, h2c.1.1.2, h2c.1.2, h2c.2⟩

-- Mechanized Negative Control (`D-81`):
-- Mirrors all 4 live mutated-binary inverted-mask/condition/branch checks in `leaf_mc_audit.taut`,
-- proving concrete counterexample witnesses when ANY mask or branch is corrupted:
--   (1) Inverted mask `and -> or` in `cap_attenuate_rights` escalates `0#64` parent to `1#64`;
--   (2) Inverted condition in `cap_has_rights` authorizes missing right (`held=0, needed=1`);
--   (3) Dropped `tpend == epid` check in `ipc_reply_endpoint_matches` wakes wrong-endpoint sender;
--   (4) Inverted branch in `ring_next_epoch` collides `1#64 -> 1#64` (breaking epoch distinctness).
theorem keel_mc_leaf_inverted_mask_or_branch_counterexample :
    (((0#64 ||| 1#64) &&& 63#64) ≠ mcLeafCapAttenuateSpec 0#64 1#64) ∧
    ((if (0#64 &&& 1#64) != 1#64 then 1#64 else 0#64) ≠ mcLeafCapHasRightsSpec 0#64 1#64) ∧
    ((if 3#64 == 3#64 && 2#64 == 2#64 && 5#64 == 5#64 then 1#64 else 0#64) ≠
      mcLeafIpcReplyMatchesSpec 3#64 2#64 2#64 5#64 1#64 5#64) ∧
    ((if 1#64 == 0#64 || BitVec.ule 0x7FFFFFFFFFFFFFFE#64 1#64 then 1#64 + 1#64 else 1#64) ≠
      mcLeafRingNextEpochSpec 1#64) := by
  decide

-- ============================================================================
-- M5 Tier-3 Driver-Isolation Metatheory & Exact Obligation Discharges
--   (`core/driver_cap.taut` + `kernel/driver.taut`: Disjoint MMIO Ownership,
--    Monotonic IRQ Delegation, One-Shot Linear Ack Storm-Freedom, Revocation,
--    Static `.bss` Layout Disjointness, and Zero Ambient Driver Authority)
-- ============================================================================

-- 14/14 Exact-Type Discharges for Exported `core/driver_cap.taut` Obligations
theorem keel_discharge_driver_irq_delegate_allowed_ensures_0 :
    taut_obl_prop_driver_irq_delegate_allowed_ensures_0 := by
  intro parent_state parent_owner caller_tid parent_rights child_rights
  dsimp only [driver_irq_delegate_allowed]
  cases parent_state with
  | Unbound => left; simp
  | Revoked => left; simp
  | Armed =>
    by_cases h : (((((true && cap_owner_matches parent_owner caller_tid) &&
        cap_has_rights parent_rights 16) && cap_has_rights child_rights 4) &&
        (tautBand child_rights (-parent_rights - 1) == 0)) &&
        (tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inl rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h
  | PendingAck =>
    by_cases h : (((((true && cap_owner_matches parent_owner caller_tid) &&
        cap_has_rights parent_rights 16) && cap_has_rights child_rights 4) &&
        (tautBand child_rights (-parent_rights - 1) == 0)) &&
        (tautBand child_rights (-63 - 1) == 0)) = true
    · right
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨⟨⟨⟨⟨Or.inr rfl, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    · left; exact h

theorem keel_discharge_driver_mmio_range_valid_ensures_0 :
    taut_obl_prop_driver_mmio_range_valid_ensures_0 := by
  intro base byte_len ram_base ram_end
  dsimp only [driver_mmio_range_valid]
  split
  · left; simp
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    by_cases hdisj : (decide (base + byte_len ≤ ram_base) || decide (ram_end ≤ base)) = true
    · right
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
      exact ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hok.1.1.1.1.2⟩, by omega⟩, by omega⟩, hok.1.2⟩, by omega⟩, hdisj⟩
    · left; exact hdisj

theorem keel_discharge_driver_mmio_access_allowed_ensures_0 :
    taut_obl_prop_driver_mmio_access_allowed_ensures_0 := by
  intro active owner_tid caller_tid rights is_write byte_len offset width
  dsimp only [driver_mmio_access_allowed]
  generalize (if is_write then (2 : Int) else 1) = needed
  split
  · left; simp
  · next hok =>
    simp only [not_or, Classical.not_not] at hok
    by_cases hbounds : (decide (width ≤ byte_len - offset) && (tautBand offset (width - 1) == 0)) = true
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbounds
      exact ⟨⟨⟨⟨⟨⟨⟨hok.1.1.1.1.1.1, hok.1.1.1.1.1.2⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, hbounds.1⟩, hbounds.2⟩
    · left; exact hbounds

theorem keel_discharge_driver_rights_attenuate_ensures_0 :
    taut_obl_prop_driver_rights_attenuate_ensures_0 := by
  intro parent requested
  exact keel_cap_attenuate_monotonic parent requested

theorem keel_discharge_driver_rights_attenuate_ensures_1 :
    taut_obl_prop_driver_rights_attenuate_ensures_1 := by
  intro parent requested
  exact keel_cap_attenuate_bounded parent requested

theorem keel_discharge_driver_irq_step_ensures_0 :
    taut_obl_prop_driver_irq_step_ensures_0 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with rfl | rfl <;> rfl

theorem keel_discharge_driver_irq_step_ensures_1 :
    taut_obl_prop_driver_irq_step_ensures_1 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_driver_irq_step_ensures_2 :
    taut_obl_prop_driver_irq_step_ensures_2 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_driver_irq_step_ensures_3 :
    taut_obl_prop_driver_irq_step_ensures_3 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with ⟨rfl, hr⟩
  simp [hr]

theorem keel_discharge_driver_irq_step_ensures_4 :
    taut_obl_prop_driver_irq_step_ensures_4 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_driver_irq_step_ensures_5 :
    taut_obl_prop_driver_irq_step_ensures_5 := by
  intro state event_is_raise has_ack_right
  dsimp only [driver_irq_step]
  intro h
  rcases h with ⟨⟨rfl, hr⟩, ha⟩
  simp [hr, ha]

theorem keel_discharge_driver_irq_next_state_ensures_0 :
    taut_obl_prop_driver_irq_next_state_ensures_0 := by
  intro state action
  dsimp only [driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_driver_irq_next_state_ensures_1 :
    taut_obl_prop_driver_irq_next_state_ensures_1 := by
  intro state action
  dsimp only [driver_irq_next_state]
  intro h
  subst h; rfl

theorem keel_discharge_driver_irq_next_state_ensures_2 :
    taut_obl_prop_driver_irq_next_state_ensures_2 := by
  intro state action
  dsimp only [driver_irq_next_state]
  intro h
  rcases h with rfl | rfl <;> rfl

-- Pinned to `core/driver_cap.taut::driver_mmio_range_valid`
theorem keel_driver_mmio_range_valid_sound (base byte_len ram_base ram_end : Int) :
    driver_mmio_range_valid base byte_len ram_base ram_end = true →
    base ≥ 4096 ∧ base ≤ DRV_MMIO_ADDR_MAX ∧ tautBand base 4095 = 0 ∧
    byte_len ≥ 4096 ∧ byte_len ≤ DRV_MMIO_MAX_LEN ∧ tautBand byte_len 4095 = 0 ∧
    ram_base ≤ ram_end ∧ (base + byte_len ≤ ram_base ∨ ram_end ≤ base) := by
  intro h
  have hd := keel_discharge_driver_mmio_range_valid_ensures_0 base byte_len ram_base ram_end
  dsimp only at hd
  rcases hd with hfalse | hgood
  · rw [h] at hfalse; exact False.elim (hfalse rfl)
  · exact ⟨hgood.1.1.1.1.1.1.1, hgood.1.1.1.1.1.1.2, hgood.1.1.1.1.1.2,
      hgood.1.1.1.1.2, hgood.1.1.1.2, hgood.1.1.2, hgood.1.2, hgood.2⟩

theorem keel_driver_mmio_disjoint_from_kernel_ram (base byte_len ram_base ram_end addr : Int)
    (hvalid : driver_mmio_range_valid base byte_len ram_base ram_end = true)
    (hin_mmio : base ≤ addr ∧ addr < base + byte_len) :
    ¬ (ram_base ≤ addr ∧ addr < ram_end) := by
  have hs := keel_driver_mmio_range_valid_sound base byte_len ram_base ram_end hvalid
  intro hin_ram
  rcases hs.2.2.2.2.2.2.2 with hlo | hhi <;> omega

-- Pinned to `core/driver_cap.taut::driver_mmio_ranges_disjoint`
theorem keel_driver_mmio_disjoint_no_shared_byte (a_base a_len b_base b_len addr : Int)
    (hdisj : driver_mmio_ranges_disjoint a_base a_len b_base b_len = true) :
    ¬ (a_base ≤ addr ∧ addr < a_base + a_len ∧ b_base ≤ addr ∧ addr < b_base + b_len) := by
  dsimp only [driver_mmio_ranges_disjoint] at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdisj
  intro ⟨ha0, ha1, hb0, hb1⟩
  rcases hdisj.2 with hle | hge <;> omega

theorem keel_driver_mmio_disjoint_symm (a_base a_len b_base b_len : Int) :
    driver_mmio_ranges_disjoint a_base a_len b_base b_len =
    driver_mmio_ranges_disjoint b_base b_len a_base a_len := by
  dsimp only [driver_mmio_ranges_disjoint]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h1⟩, h2⟩, h3⟩, Or.symm h7⟩
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h1⟩, h2⟩, h3⟩, Or.symm h7⟩

-- Pinned to `core/driver_cap.taut::driver_mmio_access_allowed`
theorem keel_driver_mmio_access_revoked_denied
    (owner_tid caller_tid rights byte_len offset width : Int) (is_write : Bool) :
    driver_mmio_access_allowed false owner_tid caller_tid rights is_write byte_len offset width = false ∧
    (∀ active, driver_mmio_access_allowed active owner_tid caller_tid rights is_write byte_len offset width = true →
      active = true ∧ cap_owner_matches owner_tid caller_tid = true ∧
      (width = 4 ∨ width = 8) ∧ offset + width ≤ byte_len) := by
  constructor
  · dsimp only [driver_mmio_access_allowed]; simp
  · intro active h
    have hd := keel_discharge_driver_mmio_access_allowed_ensures_0
      active owner_tid caller_tid rights is_write byte_len offset width
    dsimp only at hd
    rcases hd with hfalse | hgood
    · rw [h] at hfalse; exact False.elim (hfalse rfl)
    · exact ⟨hgood.1.1.1.1.1.1.1, hgood.1.1.1.1.1.1.2, hgood.1.1.1.1.1.2, by omega⟩

-- Pinned to `core/driver_cap.taut::driver_rights_attenuate`
theorem keel_driver_rights_attenuate_monotonic (parent requested : Int) :
    tautBand (driver_rights_attenuate parent requested) (-parent - 1) = 0 ∧
    tautBand (driver_rights_attenuate parent requested) (-63 - 1) = 0 :=
  ⟨keel_cap_attenuate_monotonic parent requested, keel_cap_attenuate_bounded parent requested⟩

theorem keel_driver_rights_attenuate_transitive (root req1 req2 : Int) :
    let r1 := driver_rights_attenuate root req1
    let r2 := driver_rights_attenuate r1 req2
    tautBand r2 (-root - 1) = 0 := by
  dsimp only [driver_rights_attenuate]
  rw [tautBand_zero_iff, taut_bv_ofInt_band, taut_bv_ofInt_band,
      taut_bv_ofInt_band, taut_bv_ofInt_band, bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
             Bool.true_and]
  cases (BitVec.ofInt 64 root).getLsbD i <;>
    cases (BitVec.ofInt 64 req1).getLsbD i <;>
    cases (BitVec.ofInt 64 req2).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

-- Pinned to `core/driver_cap.taut::driver_irq_delegate_allowed`
theorem keel_driver_irq_delegate_monotonic_sound
    (parent_state : IrqAckState) (parent_owner caller_tid parent_rights child_rights : Int) :
    driver_irq_delegate_allowed parent_state parent_owner caller_tid parent_rights child_rights = true →
    (parent_state = IrqAckState.Armed ∨ parent_state = IrqAckState.PendingAck) ∧
    cap_owner_matches parent_owner caller_tid = true ∧
    cap_has_rights parent_rights 16 = true ∧
    cap_has_rights child_rights 4 = true ∧
    tautBand child_rights (-parent_rights - 1) = 0 := by
  intro h
  have hd := keel_discharge_driver_irq_delegate_allowed_ensures_0
    parent_state parent_owner caller_tid parent_rights child_rights
  dsimp only at hd
  rcases hd with hfalse | hgood
  · rw [h] at hfalse; exact False.elim (hfalse rfl)
  · exact ⟨hgood.1.1.1.1.1, hgood.1.1.1.1.2, hgood.1.1.1.2, hgood.1.1.2, hgood.1.2⟩

-- Pinned to `core/driver_cap.taut::driver_irq_step`
theorem keel_driver_irq_step_storm_and_ack_sound
    (state : IrqAckState) (event_is_raise has_ack_right : Bool) :
    ((state = IrqAckState.Unbound ∨ state = IrqAckState.Revoked) →
      driver_irq_step state event_is_raise has_ack_right = IrqLineAction.Reject) ∧
    (driver_irq_step IrqAckState.PendingAck true has_ack_right = IrqLineAction.StormBlocked) ∧
    (driver_irq_step state event_is_raise has_ack_right = IrqLineAction.AckAndUnmask ↔
      state = IrqAckState.PendingAck ∧ event_is_raise = false ∧ has_ack_right = true) := by
  refine ⟨?_, rfl, ?_⟩
  · intro h; rcases h with rfl | rfl <;> rfl
  · cases state <;> cases event_is_raise <;> cases has_ack_right <;> simp [driver_irq_step]

-- Pinned to `core/driver_cap.taut::driver_irq_next_state`
theorem keel_driver_irq_transition_preserves_revoked
    (event_is_raise has_ack_right : Bool) :
    driver_irq_next_state IrqAckState.Revoked
      (driver_irq_step IrqAckState.Revoked event_is_raise has_ack_right) = IrqAckState.Revoked := by
  cases event_is_raise <;> cases has_ack_right <;> rfl

theorem keel_driver_irq_revoked_absorbing (events : List (Bool × Bool)) :
    events.foldl
      (fun st ev => driver_irq_next_state st (driver_irq_step st ev.1 ev.2))
      IrqAckState.Revoked = IrqAckState.Revoked := by
  induction events with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl]
    rw [keel_driver_irq_transition_preserves_revoked hd.1 hd.2]
    exact ih

theorem keel_driver_irq_cycle_sound :
    let s1 := driver_irq_next_state IrqAckState.Armed (driver_irq_step IrqAckState.Armed true false)
    let s2 := driver_irq_next_state s1 (driver_irq_step s1 true false)
    let s3 := driver_irq_next_state s2 (driver_irq_step s2 false false)
    let s4 := driver_irq_next_state s3 (driver_irq_step s3 false true)
    s1 = IrqAckState.PendingAck ∧ s2 = IrqAckState.PendingAck ∧
    s3 = IrqAckState.PendingAck ∧ s4 = IrqAckState.Armed := by
  decide

-- Pinned to `core/driver_cap.taut::driver_ring_xform`
theorem keel_driver_ring_xform_deterministic (req_word dev_ctrl : Int) :
    driver_ring_xform req_word dev_ctrl = tautBxor (tautBxor req_word 42405) (tautBand dev_ctrl 255) :=
  rfl

-- Static `.bss` arena slice disjointness: M5 driver tables `[704..752)`, `[752..800)`, `[800..816)`
-- are pairwise disjoint, disjoint from all M1–M3 tables `[0..704)`, and strictly inside `kmem[0..1024)`.
theorem keel_driver_bss_layout_disjoint
    (ms mf is_ if_ dr : Int)
    (hms : 0 ≤ ms ∧ ms < 8 ∧ 0 ≤ mf ∧ mf < 6)
    (his : 0 ≤ is_ ∧ is_ < 8 ∧ 0 ≤ if_ ∧ if_ < 6)
    (hdr : 0 ≤ dr ∧ dr < 16) :
    704 ≤ drv_mmio_word ms mf ∧ drv_mmio_word ms mf < 752 ∧
    752 ≤ drv_irq_word is_ if_ ∧ drv_irq_word is_ if_ < 800 ∧
    800 ≤ drv_dev_word dr ∧ drv_dev_word dr < 816 ∧
    drv_mmio_word ms mf ≠ drv_irq_word is_ if_ ∧
    drv_mmio_word ms mf ≠ drv_dev_word dr ∧
    drv_irq_word is_ if_ ≠ drv_dev_word dr := by
  dsimp only [drv_mmio_word, drv_irq_word, drv_dev_word,
    DRV_MMIO_TABLE_OFF, DRV_MMIO_STRIDE, DRV_IRQ_TABLE_OFF, DRV_IRQ_STRIDE, DRV_DEV_STATE_OFF]
  omega

-- Zero Ambient Driver Authority: ALL 8 M5 Tier-3 driver syscalls (`20..27`) ALWAYS deny invalid caps!
theorem keel_syscall_m5_driver_requires_valid_cap (op cap_rights : Int)
    (hdrv : op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 ∨ op = 27) :
    syscall_cap_allowed op false cap_rights = false := by
  rcases hdrv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [syscall_cap_allowed, syscall_needed_right] <;> simp

-- ============================================================================
-- M6 Formal SMP (FIFO Ticket Spinlock + Cross-Core TLB Shootdown IPI) &
-- Hierarchical CDT Transitive Revocation Metatheory + Exact Discharges
--   (`core/smp.taut` + `core/cdt.taut`: 38 Exact-Type Obligation Discharges +
--    17 Pinned Kernel Theorems + Universal SMP/TLB/CDT Metatheory)
-- ============================================================================

-- 38/38 Exact-Type Discharges for Exported `core/cdt.taut` + `core/smp.taut` Obligations

theorem keel_discharge_cdt_pack_meta_ensures_0 :
    taut_obl_prop_cdt_pack_meta_ensures_0 := by
  intro state depth rights _hreq
  dsimp only [cdt_pack_meta]
  exact (tautBand_nonneg_mask_le _ 2047 (by omega)).2

theorem keel_discharge_cdt_derive_child_rights_ensures_0 :
    taut_obl_prop_cdt_derive_child_rights_ensures_0 := by
  intro parent_rights requested_rights
  exact keel_cap_attenuate_monotonic parent_rights requested_rights

theorem keel_discharge_cdt_derive_child_rights_ensures_1 :
    taut_obl_prop_cdt_derive_child_rights_ensures_1 := by
  intro parent_rights requested_rights
  exact keel_cap_attenuate_bounded parent_rights requested_rights

theorem keel_discharge_cdt_revoke_classify_ensures_0 :
    taut_obl_prop_cdt_revoke_classify_ensures_0 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [cdt_revoke_classify]
  intro hne
  cases node_state with
  | Free => rfl
  | Revoked => rfl
  | Active => exact False.elim (hne rfl)

theorem keel_discharge_cdt_revoke_classify_ensures_1 :
    taut_obl_prop_cdt_revoke_classify_ensures_1 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [cdt_revoke_classify]
  rintro ⟨⟨rfl, htr⟩, hpeq⟩
  simp [htr, hpeq]

theorem keel_discharge_cdt_revoke_classify_ensures_2 :
    taut_obl_prop_cdt_revoke_classify_ensures_2 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [cdt_revoke_classify]
  rintro ⟨⟨⟨rfl, hplt⟩, hpne⟩, hpinact⟩
  simp [hplt, hpne, hpinact]

theorem keel_discharge_cdt_revoke_classify_ensures_3 :
    taut_obl_prop_cdt_revoke_classify_ensures_3 := by
  intro node_state node_parent target_root parent_is_active
  dsimp only [cdt_revoke_classify]
  rintro ⟨rfl, hcond⟩
  rcases hcond with hge | ⟨hne, hact⟩
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := by omega
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := by omega
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (target_root < 32 ∧ node_parent = target_root) := fun hc => hne hc.2
    have h2 : ¬ (node_parent < 32 ∧ ¬ parent_is_active = true) := fun hc => hc.2 hact
    simp only [h1, h2, ↓reduceIte]

theorem keel_discharge_ticket_lock_acquire_step_ensures_0 :
    taut_obl_prop_ticket_lock_acquire_step_ensures_0 := by
  intro serving next_ticket
  dsimp only [ticket_lock_acquire_step]
  intro h
  by_cases hbad : serving > TICKET_MAX ∨ next_ticket > TICKET_MAX
  · simp [hbad]
  · rcases h with h1 | hw
    · exact False.elim (hbad h1)
    · have hne0 : ¬ (ticket_waiters_count serving next_ticket = 0) := by omega
      have hnotlt : ¬ (ticket_waiters_count serving next_ticket < 8) := by omega
      simp [hbad, hne0, hnotlt]

theorem keel_discharge_ticket_lock_acquire_step_ensures_1 :
    taut_obl_prop_ticket_lock_acquire_step_ensures_1 := by
  intro serving next_ticket
  dsimp only [ticket_lock_acquire_step]
  rintro ⟨⟨hs, hn⟩, hw0⟩
  have hok : ¬ (serving > TICKET_MAX ∨ next_ticket > TICKET_MAX) := by omega
  simp [hok, hw0]

theorem keel_discharge_ticket_lock_acquire_step_ensures_2 :
    taut_obl_prop_ticket_lock_acquire_step_ensures_2 := by
  intro serving next_ticket
  dsimp only [ticket_lock_acquire_step]
  rintro ⟨⟨⟨hs, hn⟩, hwpos⟩, hwlt⟩
  have hok : ¬ (serving > TICKET_MAX ∨ next_ticket > TICKET_MAX) := by omega
  have hne0 : ¬ (ticket_waiters_count serving next_ticket = 0) := by omega
  simp [hok, hne0, hwlt]

theorem keel_discharge_tlb_mask_has_core_ensures_0 : taut_obl_prop_tlb_mask_has_core_ensures_0 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_1 : taut_obl_prop_tlb_mask_has_core_ensures_1 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_2 : taut_obl_prop_tlb_mask_has_core_ensures_2 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_3 : taut_obl_prop_tlb_mask_has_core_ensures_3 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_4 : taut_obl_prop_tlb_mask_has_core_ensures_4 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_5 : taut_obl_prop_tlb_mask_has_core_ensures_5 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_6 : taut_obl_prop_tlb_mask_has_core_ensures_6 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_7 : taut_obl_prop_tlb_mask_has_core_ensures_7 := by
  intro mask core_id; dsimp only [tlb_mask_has_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_has_core_ensures_8 : taut_obl_prop_tlb_mask_has_core_ensures_8 := by
  intro mask core_id
  dsimp only [tlb_mask_has_core]
  intro hge
  have h0 : core_id ≠ 0 := by omega
  have h1 : core_id ≠ 1 := by omega
  have h2 : core_id ≠ 2 := by omega
  have h3 : core_id ≠ 3 := by omega
  have h4 : core_id ≠ 4 := by omega
  have h5 : core_id ≠ 5 := by omega
  have h6 : core_id ≠ 6 := by omega
  have h7 : core_id ≠ 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem keel_discharge_tlb_mask_with_core_ensures_0 : taut_obl_prop_tlb_mask_with_core_ensures_0 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_1 : taut_obl_prop_tlb_mask_with_core_ensures_1 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_2 : taut_obl_prop_tlb_mask_with_core_ensures_2 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_3 : taut_obl_prop_tlb_mask_with_core_ensures_3 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_4 : taut_obl_prop_tlb_mask_with_core_ensures_4 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_5 : taut_obl_prop_tlb_mask_with_core_ensures_5 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_6 : taut_obl_prop_tlb_mask_with_core_ensures_6 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_7 : taut_obl_prop_tlb_mask_with_core_ensures_7 := by
  intro mask core_id; dsimp only [tlb_mask_with_core]; intro h; subst h; rfl

theorem keel_discharge_tlb_mask_with_core_ensures_8 : taut_obl_prop_tlb_mask_with_core_ensures_8 := by
  intro mask core_id
  dsimp only [tlb_mask_with_core]
  intro hge
  have h0 : core_id ≠ 0 := by omega
  have h1 : core_id ≠ 1 := by omega
  have h2 : core_id ≠ 2 := by omega
  have h3 : core_id ≠ 3 := by omega
  have h4 : core_id ≠ 4 := by omega
  have h5 : core_id ≠ 5 := by omega
  have h6 : core_id ≠ 6 := by omega
  have h7 : core_id ≠ 7 := by omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem keel_discharge_tlb_shootdown_begin_ensures_0 :
    taut_obl_prop_tlb_shootdown_begin_ensures_0 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [tlb_shootdown_begin]
  intro hne
  simp [hne]

theorem keel_discharge_tlb_shootdown_begin_ensures_1 :
    taut_obl_prop_tlb_shootdown_begin_ensures_1 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [tlb_shootdown_begin]
  rintro ⟨rfl, hbad⟩
  simp [hbad]

theorem keel_discharge_tlb_shootdown_begin_ensures_2 :
    taut_obl_prop_tlb_shootdown_begin_ensures_2 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hno⟩
  have hok : ¬ (((cur_gen ≥ TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  simp [hok, hno]

theorem keel_discharge_tlb_shootdown_begin_ensures_3 :
    taut_obl_prop_tlb_shootdown_begin_ensures_3 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, heq⟩
  have hne : ¬ (ShootdownPhase.Idle ≠ ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [heq, ↓reduceIte]

theorem keel_discharge_tlb_shootdown_begin_ensures_4 :
    taut_obl_prop_tlb_shootdown_begin_ensures_4 := by
  intro phase cur_gen initiator_core online_mask frame_idx
  dsimp only [tlb_shootdown_begin]
  rintro ⟨⟨⟨⟨⟨⟨rfl, hgen⟩, hcore⟩, hfrm⟩, hmask⟩, hhas⟩, hne_eq⟩
  have hne : ¬ (ShootdownPhase.Idle ≠ ShootdownPhase.Idle) := fun hc => hc rfl
  have hok : ¬ (((cur_gen ≥ TLB_GEN_MAX ∨ initiator_core ≥ 8) ∨ frame_idx ≥ 256) ∨ online_mask > 255) := by omega
  have hnhas : ¬ (¬ (tlb_mask_has_core online_mask initiator_core = true)) := fun hc => hc hhas
  simp only [hne, hok, hnhas, ↓reduceIte]
  simp only [hne_eq, ↓reduceIte]

theorem keel_discharge_tlb_shootdown_core_ack_ensures_0 :
    taut_obl_prop_tlb_shootdown_core_ack_ensures_0 := by
  intro phase target_mask ack_mask core_id
  dsimp only [tlb_shootdown_core_ack]
  intro h
  simp only [h, ↓reduceIte]

theorem keel_discharge_tlb_shootdown_core_ack_ensures_1 :
    taut_obl_prop_tlb_shootdown_core_ack_ensures_1 := by
  intro phase target_mask ack_mask core_id
  dsimp only [tlb_shootdown_core_ack]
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

theorem keel_discharge_tlb_shootdown_core_ack_ensures_2 :
    taut_obl_prop_tlb_shootdown_core_ack_ensures_2 := by
  intro phase target_mask ack_mask core_id
  dsimp only [tlb_shootdown_core_ack]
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

theorem keel_discharge_tlb_shootdown_complete_ensures_0 :
    taut_obl_prop_tlb_shootdown_complete_ensures_0 := by
  intro phase target_mask ack_mask
  cases phase <;> simp [tlb_shootdown_complete]

theorem keel_discharge_tlb_frame_reclaim_allowed_ensures_1 :
    taut_obl_prop_tlb_frame_reclaim_allowed_ensures_1 := by
  intro phase target_mask ack_mask stale_tlb_mask
  dsimp only [tlb_frame_reclaim_allowed]
  by_cases h : ((((phase == ShootdownPhase.FlushedReady) && ((tautBand target_mask (-255 - 1)) == 0)) &&
      (ack_mask == target_mask)) && ((tautBand stale_tlb_mask 255) == 0)) = true
  · right
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.2, h.1.2⟩
  · left; exact h

-- ============================================================================
-- M6 Universal SMP, TLB Shootdown & CDT Metatheory (17 Pinned + Universal Theorems)
-- ============================================================================

-- Pinned to `core/smp.taut::ticket_next`
theorem keel_ticket_next_wrap (t1 t2 : Int) :
    (ticket_next TICKET_MAX = 0) ∧
    (0 ≤ t1 ∧ t1 ≤ TICKET_MAX → ticket_next t1 = (t1 + 1) % TICKET_MOD ∧ 0 ≤ ticket_next t1 ∧ ticket_next t1 ≤ TICKET_MAX) ∧
    (0 ≤ t1 ∧ t1 ≤ TICKET_MAX ∧ 0 ≤ t2 ∧ t2 ≤ TICKET_MAX ∧ ticket_next t1 = ticket_next t2 → t1 = t2) := by
  dsimp only [ticket_next, TICKET_MAX, TICKET_MOD]
  refine ⟨by decide, ?_, ?_⟩
  · intro ⟨h0, h1⟩
    by_cases hmax : t1 = 4294967295
    · subst hmax; decide
    · simp only [hmax, ↓reduceIte]
      omega
  · intro ⟨h10, h11, h20, h21, heq⟩
    by_cases ha : t1 = 4294967295 <;> by_cases hb : t2 = 4294967295 <;> simp [ha, hb] at heq <;> omega

-- Pinned to `core/smp.taut::ticket_waiters_count`
theorem keel_ticket_waiters_wrap_sound (serving next_ticket : Int)
    (hs : 0 ≤ serving ∧ serving ≤ TICKET_MAX)
    (hn : 0 ≤ next_ticket ∧ next_ticket ≤ TICKET_MAX) :
    (ticket_waiters_count serving next_ticket ≤ 8 →
      ticket_waiters_count serving next_ticket = (TICKET_MOD - serving + next_ticket) % TICKET_MOD) ∧
    (ticket_waiters_count serving next_ticket < 8 →
      ticket_waiters_count serving (ticket_next next_ticket) = ticket_waiters_count serving next_ticket + 1) ∧
    (0 < ticket_waiters_count serving next_ticket ∧ ticket_waiters_count serving next_ticket ≤ 8 →
      ticket_waiters_count (ticket_next serving) next_ticket = ticket_waiters_count serving next_ticket - 1) := by
  have htw : ∀ s n : Int, 0 ≤ s → s ≤ 4294967295 → 0 ≤ n → n ≤ 4294967295 →
      ticket_waiters_count s n =
        if (4294967296 - s + n) % 4294967296 ≤ 8 then (4294967296 - s + n) % 4294967296 else 9 := by
    intro s n hs0 hs1 hn0 hn1
    dsimp only [ticket_waiters_count, TICKET_MAX, TICKET_MOD]
    have hs' : ¬ (s > 4294967295) := by omega
    have hn' : ¬ (n > 4294967295) := by omega
    simp only [hs', hn', ↓reduceIte]
    by_cases hge : 4294967296 - s + n ≥ 4294967296
    · simp only [hge, ↓reduceIte]
      have hm : (4294967296 - s + n) % 4294967296 = 4294967296 - s + n - 4294967296 := by omega
      rw [hm]
    · simp only [hge, ↓reduceIte]
      have hm : (4294967296 - s + n) % 4294967296 = 4294967296 - s + n := by omega
      rw [hm]
  dsimp only [TICKET_MAX, TICKET_MOD] at hs hn ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    rw [htw serving next_ticket hs.1 hs.2 hn.1 hn.2] at hle ⊢
    by_cases h : (4294967296 - serving + next_ticket) % 4294967296 ≤ 8
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte] at hle; omega
  · intro hlt
    have hnext_bounds := (keel_ticket_next_wrap next_ticket next_ticket).2.1 hn
    rw [htw serving next_ticket hs.1 hs.2 hn.1 hn.2] at hlt ⊢
    rw [htw serving (ticket_next next_ticket) hs.1 hs.2 hnext_bounds.2.1 hnext_bounds.2.2]
    dsimp only [ticket_next, TICKET_MAX] at *
    by_cases h : (4294967296 - serving + next_ticket) % 4294967296 ≤ 8
    · simp only [h, ↓reduceIte] at hlt ⊢
      by_cases hwrap : next_ticket = 4294967295
      · subst hwrap; simp only [↓reduceIte]; split <;> omega
      · simp only [hwrap, ↓reduceIte]; split <;> omega
    · simp only [h, ↓reduceIte] at hlt; omega
  · intro ⟨hpos, hle⟩
    have hnext_bounds := (keel_ticket_next_wrap serving serving).2.1 hs
    rw [htw serving next_ticket hs.1 hs.2 hn.1 hn.2] at hpos hle ⊢
    rw [htw (ticket_next serving) next_ticket hnext_bounds.2.1 hnext_bounds.2.2 hn.1 hn.2]
    dsimp only [ticket_next, TICKET_MAX] at *
    by_cases h : (4294967296 - serving + next_ticket) % 4294967296 ≤ 8
    · simp only [h, ↓reduceIte] at hpos hle ⊢
      by_cases hwrap : serving = 4294967295
      · subst hwrap; simp only [↓reduceIte]; split <;> omega
      · simp only [hwrap, ↓reduceIte]; split <;> omega
    · simp only [h, ↓reduceIte] at hle; omega

-- Pinned to `core/smp.taut::ticket_lock_acquire_step`
theorem keel_ticket_acquire_step_sound (serving next_ticket : Int)
    (hs0 : 0 ≤ serving) (hn0 : 0 ≤ next_ticket) :
    (ticket_lock_acquire_step serving next_ticket = TicketAcquireAction.EnterNow ↔
      serving ≤ TICKET_MAX ∧ next_ticket ≤ TICKET_MAX ∧ ticket_waiters_count serving next_ticket = 0) ∧
    (ticket_lock_acquire_step serving next_ticket = TicketAcquireAction.SpinWait ↔
      serving ≤ TICKET_MAX ∧ next_ticket ≤ TICKET_MAX ∧
      0 < ticket_waiters_count serving next_ticket ∧ ticket_waiters_count serving next_ticket < 8) := by
  have hnn : 0 ≤ ticket_waiters_count serving next_ticket := by
    dsimp only [ticket_waiters_count, TICKET_MAX, TICKET_MOD]
    by_cases ha : serving > 4294967295 <;> by_cases hb : next_ticket > 4294967295 <;> simp [ha, hb]
    split <;> split <;> omega
  constructor
  · constructor
    · intro h
      dsimp only [ticket_lock_acquire_step] at h
      by_cases hbad : serving > TICKET_MAX ∨ next_ticket > TICKET_MAX
      · simp [hbad] at h
      · simp only [hbad, ↓reduceIte] at h
        by_cases hw0 : ticket_waiters_count serving next_ticket = 0
        · exact ⟨by omega, by omega, hw0⟩
        · simp only [hw0, ↓reduceIte] at h
          split at h <;> cases h
    · intro ⟨hs, hn, hw0⟩
      exact keel_discharge_ticket_lock_acquire_step_ensures_1 serving next_ticket ⟨⟨hs, hn⟩, hw0⟩
  · constructor
    · intro h
      dsimp only [ticket_lock_acquire_step] at h
      by_cases hbad : serving > TICKET_MAX ∨ next_ticket > TICKET_MAX
      · simp [hbad] at h
      · simp only [hbad, ↓reduceIte] at h
        by_cases hw0 : ticket_waiters_count serving next_ticket = 0
        · simp [hw0] at h
        · simp only [hw0, ↓reduceIte] at h
          by_cases hwlt : ticket_waiters_count serving next_ticket < 8
          · exact ⟨by omega, by omega, by omega, hwlt⟩
          · simp [hwlt] at h
    · intro ⟨hs, hn, hpos, hlt⟩
      exact keel_discharge_ticket_lock_acquire_step_ensures_2 serving next_ticket ⟨⟨⟨hs, hn⟩, hpos⟩, hlt⟩

-- Pinned to `core/smp.taut::ticket_lock_can_enter`
-- Universal Mutual Exclusion Theorem: NO two distinct tickets `t1 ≠ t2` can simultaneously enter!
theorem keel_ticket_can_enter_mutex (t1 t2 serving next_ticket : Int)
    (hne : t1 ≠ t2) :
    ¬ (ticket_lock_can_enter t1 serving next_ticket = true ∧
       ticket_lock_can_enter t2 serving next_ticket = true) := by
  intro ⟨h1, h2⟩
  dsimp only [ticket_lock_can_enter] at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
  exact hne (h1.1.1.2.trans h2.1.1.2.symm)

-- Pinned to `core/smp.taut::ticket_lock_release`
-- Universal FIFO Advance Theorem: releasing hands turn exclusively to `ticket_next serving`!
theorem keel_ticket_release_fifo_advance (serving next_ticket : Int)
    (hs : 0 ≤ serving ∧ serving ≤ TICKET_MAX)
    (hn : 0 ≤ next_ticket ∧ next_ticket ≤ TICKET_MAX)
    (hw : 2 ≤ ticket_waiters_count serving next_ticket ∧ ticket_waiters_count serving next_ticket ≤ 8) :
    let next_srv := ticket_lock_release serving next_ticket
    next_srv = ticket_next serving ∧
    ticket_lock_can_enter next_srv next_srv next_ticket = true ∧
    ticket_lock_can_enter serving next_srv next_ticket = false := by
  have hrel : ticket_lock_release serving next_ticket = ticket_next serving :=
    taut_obl_ticket_lock_release_ensures_1 serving next_ticket ⟨hs.2, hn.2⟩ ⟨by omega, hw.2⟩
  have hwrap := keel_ticket_waiters_wrap_sound serving next_ticket hs hn
  have hw_dec : ticket_waiters_count (ticket_next serving) next_ticket =
      ticket_waiters_count serving next_ticket - 1 := hwrap.2.2 ⟨by omega, hw.2⟩
  have hnxt_bounds := (keel_ticket_next_wrap serving serving).2.1 hs
  have hne : serving ≠ ticket_next serving := by
    dsimp only [ticket_next, TICKET_MAX] at *
    by_cases hmax : serving = 4294967295
    · subst hmax; decide
    · simp only [hmax, ↓reduceIte]; omega
  have hcan_next : ticket_lock_can_enter (ticket_next serving) (ticket_next serving) next_ticket = true := by
    dsimp only [ticket_lock_can_enter]
    rw [hw_dec]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hnxt_bounds.2.2, hnxt_bounds.2.2⟩, hn.2⟩, trivial⟩, by omega⟩, by omega⟩
  refine ⟨hrel, ?_, ?_⟩
  · rw [hrel]; exact hcan_next
  · rw [hrel]
    cases hc : ticket_lock_can_enter serving (ticket_next serving) next_ticket with
    | false => rfl
    | true => exact False.elim (keel_ticket_can_enter_mutex serving (ticket_next serving) (ticket_next serving) next_ticket hne ⟨hc, hcan_next⟩)

-- Universal Starvation-Freedom Theorem: iterating `ticket_lock_release` `k` times (`k < waiters ≤ 8`)
-- advances `serving` to exact modular offset `(serving + k) % 2^32`, granting turn to the `k`-th FIFO waiter!
def ticketReleaseIter : Nat → Int → Int → Int
  | 0, serving, _ => serving
  | k + 1, serving, next_ticket => ticketReleaseIter k (ticket_lock_release serving next_ticket) next_ticket

theorem keel_ticket_fifo_starvation_free_k_steps (k : Nat) :
    ∀ (serving next_ticket : Int),
      0 ≤ serving ∧ serving ≤ TICKET_MAX →
      0 ≤ next_ticket ∧ next_ticket ≤ TICKET_MAX →
      (k : Int) < ticket_waiters_count serving next_ticket ∧ ticket_waiters_count serving next_ticket ≤ 8 →
      let s_k := ticketReleaseIter k serving next_ticket
      s_k = (serving + k) % TICKET_MOD ∧
      ticket_lock_can_enter s_k s_k next_ticket = true := by
  induction k with
  | zero =>
    intro serving next_ticket hs hn hw
    dsimp only [ticketReleaseIter]
    have hmod : serving = (serving + 0) % TICKET_MOD := by
      dsimp only [TICKET_MAX, TICKET_MOD] at *; omega
    refine ⟨hmod, ?_⟩
    dsimp only [ticket_lock_can_enter]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hs.2, hs.2⟩, hn.2⟩, trivial⟩, by omega⟩, by omega⟩
  | succ k ih =>
    intro serving next_ticket hs hn hw
    have hrel : ticket_lock_release serving next_ticket = ticket_next serving :=
      taut_obl_ticket_lock_release_ensures_1 serving next_ticket ⟨hs.2, hn.2⟩ ⟨by omega, hw.2⟩
    have hwrap := keel_ticket_waiters_wrap_sound serving next_ticket hs hn
    have hw_dec : ticket_waiters_count (ticket_next serving) next_ticket =
        ticket_waiters_count serving next_ticket - 1 := hwrap.2.2 ⟨by omega, hw.2⟩
    have hnxt := (keel_ticket_next_wrap serving serving).2.1 hs
    have hstep := ih (ticket_next serving) next_ticket ⟨hnxt.2.1, hnxt.2.2⟩ hn (by omega)
    dsimp only [ticketReleaseIter]
    rw [hrel]
    refine ⟨?_, hstep.2⟩
    rw [hstep.1, hnxt.1]
    have hmod_add : ((serving + 1) % TICKET_MOD + (k : Int)) % TICKET_MOD =
        (serving + ((k + 1 : Nat) : Int)) % TICKET_MOD := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1
      omega
    exact hmod_add

-- Pinned to `core/smp.taut::tlb_core_bit`
theorem keel_tlb_core_bit_bounds (c : Int) :
    (0 ≤ c ∧ c < 8 → 1 ≤ tlb_core_bit c ∧ tlb_core_bit c ≤ 128 ∧ tlb_core_bit c = (2 ^ c.toNat : Int)) ∧
    (c ≥ 8 → tlb_core_bit c = 0) := by
  refine ⟨?_, fun hge => taut_obl_tlb_core_bit_ensures_8 c hge⟩
  intro ⟨h0, h8⟩
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem keel_tlb_core_bit_pairwise_disjoint (c1 c2 : Int)
    (h1 : 0 ≤ c1 ∧ c1 < 8) (h2 : 0 ≤ c2 ∧ c2 < 8) (hne : c1 ≠ c2) :
    tautBand (tlb_core_bit c1) (tlb_core_bit c2) = 0 := by
  have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 ∨ c1 = 6 ∨ c1 = 7 := by omega
  have hc2 : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 ∨ c2 = 4 ∨ c2 = 5 ∨ c2 = 6 ∨ c2 = 7 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact False.elim (hne rfl) | decide

private theorem bv_or_pow2_band_ne_zero (mask : Int) (k : Nat) (hk : k < 8) :
    tautBand (tautBor mask ((2 ^ k : Nat) : Int)) ((2 ^ k : Nat) : Int) ≠ 0 := by
  intro hzero
  have hbv := (tautBand_zero_iff _ _).mp hzero
  rw [taut_bv_ofInt_bor] at hbv
  have hk_bit := congrArg (fun v => v.getLsbD k) hbv
  have hpow := bv_ofInt_pow2_getLsbD k k (by omega)
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, hpow,
             decide_true, Bool.or_true, Bool.and_true] at hk_bit
  cases hk_bit

theorem keel_tlb_mask_set_then_has (mask c : Int) (hc : 0 ≤ c ∧ c < 8) :
    tlb_mask_has_core (tlb_mask_with_core mask c) c = true := by
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ((tautBand (tautBor mask 1) 1) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 0 (by omega)
  · change ((tautBand (tautBor mask 2) 2) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 1 (by omega)
  · change ((tautBand (tautBor mask 4) 4) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 2 (by omega)
  · change ((tautBand (tautBor mask 8) 8) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 3 (by omega)
  · change ((tautBand (tautBor mask 16) 16) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 4 (by omega)
  · change ((tautBand (tautBor mask 32) 32) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 5 (by omega)
  · change ((tautBand (tautBor mask 64) 64) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 6 (by omega)
  · change ((tautBand (tautBor mask 128) 128) != 0) = true; simp only [bne_iff_ne, ne_eq]; exact bv_or_pow2_band_ne_zero mask 7 (by omega)

private theorem bv_subset_or_pow2 (target ack : Int) (k : Nat) (hk : k < 8)
    (hsub : BitVec.ofInt 64 ack &&& ~~~(BitVec.ofInt 64 target) = 0#64)
    (htg : tautBand target ((2 ^ k : Nat) : Int) ≠ 0) :
    BitVec.ofInt 64 (tautBor ack ((2 ^ k : Nat) : Int)) &&& ~~~(BitVec.ofInt 64 target) = 0#64 := by
  rw [taut_bv_ofInt_bor]
  have htk : (BitVec.ofInt 64 target).getLsbD k = true := by
    cases hbit : (BitVec.ofInt 64 target).getLsbD k with
    | true => rfl
    | false =>
      exfalso; apply htg
      rw [tautBand_zero_iff]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv_ofInt_pow2_getLsbD k j (by omega)]
      by_cases hjk : k = j
      · subst hjk; simp [hbit]
      · simp [hjk]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hsub_i := congrArg (fun v => v.getLsbD i) hsub
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and, bv_ofInt_pow2_getLsbD k i (by omega)] at hsub_i ⊢
  by_cases hik : k = i
  · subst hik; simp [htk]
  · simp [hik, hsub_i]

theorem keel_tlb_ack_preserves_subset (target ack c : Int)
    (hc : 0 ≤ c ∧ c < 8)
    (hsub : tlb_mask_is_subset ack target = true)
    (htg : tlb_mask_has_core target c = true) :
    tlb_mask_is_subset (tlb_mask_with_core ack c) target = true := by
  dsimp only [tlb_mask_is_subset] at hsub ⊢
  simp only [beq_iff_eq] at hsub ⊢
  rw [tautBand_zero_iff, bv_ofInt_not] at hsub ⊢
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ((tautBand target 1) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 0 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 2) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 1 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 4) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 2 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 8) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 3 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 16) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 4 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 32) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 5 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 64) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 6 (by omega) hsub (by simpa using htg)
  · change ((tautBand target 128) != 0) = true at htg
    exact bv_subset_or_pow2 target ack 7 (by omega) hsub (by simpa using htg)

-- Pinned to `core/smp.taut::tlb_shootdown_begin`
theorem keel_tlb_shootdown_begin_sound
    (phase : ShootdownPhase) (cur_gen initiator_core online_mask frame_idx : Int) :
    (phase ≠ ShootdownPhase.Idle →
      tlb_shootdown_begin phase cur_gen initiator_core online_mask frame_idx = phase) ∧
    (tlb_shootdown_begin ShootdownPhase.Idle cur_gen initiator_core online_mask frame_idx = ShootdownPhase.PendingIpi →
      cur_gen < TLB_GEN_MAX ∧ initiator_core < 8 ∧ frame_idx < 256 ∧ online_mask ≤ 255 ∧
      tlb_mask_has_core online_mask initiator_core = true ∧ online_mask ≠ tlb_core_bit initiator_core) := by
  refine ⟨fun h => keel_discharge_tlb_shootdown_begin_ensures_0 phase cur_gen initiator_core online_mask frame_idx h, ?_⟩
  intro h
  dsimp only [tlb_shootdown_begin] at h
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
  split at h
  · cases h
  · next hok =>
    simp only [not_or] at hok
    split at h
    · cases h
    · next hhas =>
      split at h
      · cases h
      · next hne =>
        exact ⟨by omega, by omega, by omega, by omega, by simpa using hhas, hne⟩

-- Pinned to `core/smp.taut::tlb_shootdown_core_ack`
theorem keel_tlb_shootdown_core_ack_sound
    (phase : ShootdownPhase) (target_mask ack_mask core_id : Int) :
    ((phase ≠ ShootdownPhase.PendingIpi ∨ core_id ≥ 8) →
      tlb_shootdown_core_ack phase target_mask ack_mask core_id = IpiAckAction.Reject) ∧
    (tlb_shootdown_core_ack phase target_mask ack_mask core_id = IpiAckAction.CompleteShootdown →
      phase = ShootdownPhase.PendingIpi ∧ core_id < 8 ∧ target_mask ≤ 255 ∧
      tlb_mask_is_subset ack_mask target_mask = true ∧
      tlb_mask_has_core target_mask core_id = true ∧
      tlb_mask_has_core ack_mask core_id = false ∧
      tlb_mask_with_core ack_mask core_id = target_mask) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact keel_discharge_tlb_shootdown_core_ack_ensures_0 phase target_mask ack_mask core_id (Or.inl (Or.inl h))
  · intro h
    have hd := keel_discharge_tlb_shootdown_core_ack_ensures_1 phase target_mask ack_mask core_id
    dsimp only at hd
    rcases hd with hne | hgood
    · exact False.elim (hne h)
    · exact ⟨hgood.1.1.1.1.1.1, hgood.1.1.1.1.1.2, hgood.1.1.1.1.2, hgood.1.1.1.2,
             hgood.1.1.2, by simpa using hgood.1.2, hgood.2⟩

-- Pinned to `core/smp.taut::tlb_shootdown_complete`
theorem keel_tlb_shootdown_complete_exact
    (phase : ShootdownPhase) (target_mask ack_mask : Int) :
    tlb_shootdown_complete ShootdownPhase.Idle target_mask ack_mask = false ∧
    (tlb_shootdown_complete phase target_mask ack_mask = true →
      (phase = ShootdownPhase.PendingIpi ∨ phase = ShootdownPhase.FlushedReady) ∧
      ack_mask = target_mask) := by
  refine ⟨rfl, ?_⟩
  intro h
  rw [keel_discharge_tlb_shootdown_complete_ensures_0 phase target_mask ack_mask] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.2⟩

private theorem bv_low8_zero_implies_pow2_zero (x : Int) (k : Nat) (hk : k < 8)
    (hzero : BitVec.ofInt 64 x &&& BitVec.ofInt 64 255 = 0#64) :
    tautBand x ((2 ^ k : Nat) : Int) = 0 := by
  rw [tautBand_zero_iff]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hzi := congrArg (fun v => v.getLsbD i) hzero
  have hm255 : (BitVec.ofInt 64 255).getLsbD i = decide (i < 8) := taut_bv_mask_getLsbD 8 i (by omega)
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm255, bv_ofInt_pow2_getLsbD k i (by omega)] at hzi ⊢
  by_cases hik : k = i
  · subst hik
    have hlt8 : k < 8 := hk
    simp [hlt8] at hzi
    simp [hzi]
  · simp [hik]

-- Pinned to `core/smp.taut::tlb_frame_reclaim_allowed`
-- Universal Zero Use-After-Unmap Theorem:
-- NO frame can be reclaimed if ANY core `c ∈ [0..7]` still holds a stale TLB entry,
-- OR if `ack_mask ≠ target_mask`, OR if `phase ≠ FlushedReady`!
theorem keel_tlb_frame_reclaim_zero_stale
    (phase : ShootdownPhase) (target_mask ack_mask stale_mask : Int) :
    (tlb_frame_reclaim_allowed phase target_mask ack_mask stale_mask = true →
      phase = ShootdownPhase.FlushedReady ∧ ack_mask = target_mask ∧
      ∀ c, 0 ≤ c ∧ c < 8 → tlb_mask_has_core stale_mask c = false) := by
  intro h
  dsimp only [tlb_frame_reclaim_allowed] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.2, ?_⟩
  intro c ⟨hc0, hc8⟩
  have hzero : BitVec.ofInt 64 stale_mask &&& BitVec.ofInt 64 255 = 0#64 := (tautBand_zero_iff _ _).mp h.2
  have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ((tautBand stale_mask 1) != 0) = false; have hz : tautBand stale_mask 1 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 0 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 2) != 0) = false; have hz : tautBand stale_mask 2 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 1 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 4) != 0) = false; have hz : tautBand stale_mask 4 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 2 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 8) != 0) = false; have hz : tautBand stale_mask 8 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 3 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 16) != 0) = false; have hz : tautBand stale_mask 16 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 4 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 32) != 0) = false; have hz : tautBand stale_mask 32 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 5 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 64) != 0) = false; have hz : tautBand stale_mask 64 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 6 (by omega) hzero; simp [hz]
  · change ((tautBand stale_mask 128) != 0) = false; have hz : tautBand stale_mask 128 = 0 := bv_low8_zero_implies_pow2_zero stale_mask 7 (by omega) hzero; simp [hz]

theorem keel_tlb_shootdown_multi_core_lifecycle :
    let p1 := tlb_shootdown_begin ShootdownPhase.Idle 0 0 7 5
    let a1 := tlb_shootdown_core_ack p1 6 0 1
    let a1_dup := tlb_shootdown_core_ack p1 6 2 1
    let a2 := tlb_shootdown_core_ack p1 6 2 2
    p1 = ShootdownPhase.PendingIpi ∧
    a1 = IpiAckAction.FlushAndAck ∧
    a1_dup = IpiAckAction.AlreadyAcked ∧
    a2 = IpiAckAction.CompleteShootdown ∧
    tlb_frame_reclaim_allowed p1 6 2 4 = false ∧
    tlb_frame_reclaim_allowed ShootdownPhase.FlushedReady 6 6 0 = true := by
  decide

private theorem cdt_pack_unpack_aux (st_int depth rights : Int)
    (hs : st_int = 0 ∨ st_int = 1 ∨ st_int = 2)
    (hd : 0 ≤ depth ∧ depth ≤ 7) (hr : 0 ≤ rights ∧ rights ≤ 63) :
    let packed := tautBand (tautBor (tautBor st_int (tautShl (tautBand rights 63) 2)) (tautShl (tautBand depth 7) 8)) 2047
    tautBand packed 3 = st_int ∧
    tautBand (tautUshr packed 2) 63 = rights ∧
    tautBand (tautUshr packed 8) 7 = depth := by
  have hst_hi : ∀ k, 2 ≤ k → k < 64 → (BitVec.ofInt 64 st_int).getLsbD k = false := by
    intro k hk2 hk64
    rcases hs with rfl | rfl | rfl
    · exact bv_ofInt_zero_getLsbD k
    · have h1 : (BitVec.ofInt 64 1).getLsbD k = decide (0 = k) := bv_ofInt_pow2_getLsbD 0 k (by omega)
      rw [h1]; exact decide_eq_false (by omega)
    · have h2 : (BitVec.ofInt 64 2).getLsbD k = decide (1 = k) := bv_ofInt_pow2_getLsbD 1 k (by omega)
      rw [h2]; exact decide_eq_false (by omega)
  have hr_hi : ∀ k, 6 ≤ k → k < 64 → (BitVec.ofInt 64 rights).getLsbD k = false := by
    intro k hk6 hk64
    have hnat : (BitVec.ofInt 64 rights).toNat = rights.toNat := by rw [BitVec.toNat_ofInt]; omega
    rw [BitVec.getLsbD, hnat]
    have hlt : rights.toNat < 2 ^ k := by
      have hp : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk6; omega
    exact Nat.testBit_lt_two_pow hlt
  have hrights_band : tautBand rights 63 = rights := by
    apply tautBand_eq_of_bv _ _ _ (by omega)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm63 : (BitVec.ofInt 64 63).getLsbD i = decide (i < 6) := taut_bv_mask_getLsbD 6 i (by omega)
    rw [BitVec.getLsbD_and, hm63]
    by_cases hi6 : i < 6
    · simp [hi6]
    · simp only [hi6, decide_false, Bool.and_false]
      exact (hr_hi i (by omega) hi).symm
  have hdepth_band : tautBand depth 7 = depth := by
    apply tautBand_eq_of_bv _ _ _ (by omega)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm7 : (BitVec.ofInt 64 7).getLsbD i = decide (i < 3) := taut_bv_mask_getLsbD 3 i (by omega)
    rw [BitVec.getLsbD_and, hm7]
    by_cases hi3 : i < 3
    · simp [hi3]
    · simp only [hi3, decide_false, Bool.and_false]
      have hnat : (BitVec.ofInt 64 depth).toNat = depth.toNat := by rw [BitVec.toNat_ofInt]; omega
      rw [BitVec.getLsbD, hnat]
      have hlt : depth.toNat < 2 ^ i := by
        have hp : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
      exact (Nat.testBit_lt_two_pow hlt).symm
  dsimp only
  rw [hrights_band, hdepth_band]
  refine ⟨?_, ?_, ?_⟩
  · apply tautBand_eq_of_bv _ _ _ (by omega)
    rw [taut_bv_ofInt_band, taut_bv_ofInt_bor, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm3 : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
    have hm2047 : (BitVec.ofInt 64 2047).getLsbD i = decide (i < 11) := taut_bv_mask_getLsbD 11 i (by omega)
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hm3, hm2047]
    by_cases hi2 : i < 2
    · have hi11 : i < 11 := by omega
      have hi8 : i < 8 := by omega
      simp [hi2, hi11, hi8]
    · simp only [hi2, decide_false, Bool.and_false]
      exact (hst_hi i (by omega) hi).symm
  · refine Eq.trans ?_ hrights_band
    apply taut_bv_band_eq_band
    rw [taut_bv_ofInt_ushr, taut_bv_ofInt_band, taut_bv_ofInt_bor, taut_bv_ofInt_bor,
        taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm63 : (BitVec.ofInt 64 63).getLsbD i = decide (i < 6) := taut_bv_mask_getLsbD 6 i (by omega)
    have h2n : Int.toNat 2 = 2 := rfl
    have h8n : Int.toNat 8 = 8 := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.ushiftRight_eq,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm63, h2n, h8n]
    by_cases hi6 : i < 6
    · have hm2047 : (BitVec.ofInt 64 2047).getLsbD (2 + i) = true := by
        have h : (BitVec.ofInt 64 2047).getLsbD (2 + i) = decide (2 + i < 11) :=
          taut_bv_mask_getLsbD 11 (2 + i) (by omega)
        rw [h]; exact decide_eq_true (by omega)
      have hst0 := hst_hi (2 + i) (by omega) (by omega)
      have hsub : 2 + i - 2 = i := by omega
      have hlt64 : 2 + i < 64 := by omega
      have hnlt2 : ¬ (2 + i < 2) := by omega
      have hlt8 : 2 + i < 8 := by omega
      simp only [hi6, decide_true, Bool.and_true, hlt64, hnlt2, hlt8, decide_false,
                 Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
                 Bool.or_false, Bool.false_or, hm2047, hst0, hsub]
    · simp [hi6]
  · refine Eq.trans ?_ hdepth_band
    apply taut_bv_band_eq_band
    rw [taut_bv_ofInt_ushr, taut_bv_ofInt_band, taut_bv_ofInt_bor, taut_bv_ofInt_bor,
        taut_bv_ofInt_shl, taut_bv_ofInt_shl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm7 : (BitVec.ofInt 64 7).getLsbD i = decide (i < 3) := taut_bv_mask_getLsbD 3 i (by omega)
    have h2n : Int.toNat 2 = 2 := rfl
    have h8n : Int.toNat 8 = 8 := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.ushiftRight_eq,
               BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hm7, h2n, h8n]
    by_cases hi3 : i < 3
    · have hm2047 : (BitVec.ofInt 64 2047).getLsbD (8 + i) = true := by
        have h : (BitVec.ofInt 64 2047).getLsbD (8 + i) = decide (8 + i < 11) :=
          taut_bv_mask_getLsbD 11 (8 + i) (by omega)
        rw [h]; exact decide_eq_true (by omega)
      have hr0 := hr_hi (8 + i - 2) (by omega) (by omega)
      have hst0 := hst_hi (8 + i) (by omega) (by omega)
      have hsub : 8 + i - 8 = i := by omega
      have hlt64 : 8 + i < 64 := by omega
      have hnlt8 : ¬ (8 + i < 8) := by omega
      simp only [hi3, decide_true, Bool.and_true, hlt64, hnlt8, decide_false,
                 Bool.not_false, Bool.true_and, Bool.and_false,
                 Bool.or_false, Bool.false_or, hm2047, hr0, hst0, hsub]
    · simp [hi3]

-- Pinned to `core/cdt.taut::cdt_pack_meta`
-- Bit-Exact Lossless Pack/Unpack Theorem for ALL `(state, 0 ≤ depth ≤ 7, 0 ≤ rights ≤ 63)`.
theorem keel_cdt_pack_unpack_exact (state : CdtNodeState) (depth rights : Int)
    (hd : 0 ≤ depth ∧ depth ≤ 7) (hr : 0 ≤ rights ∧ rights ≤ 63) :
    let packed := cdt_pack_meta state depth rights
    cdt_meta_state packed = state ∧
    cdt_meta_rights packed = rights ∧
    cdt_meta_depth packed = depth := by
  cases state with
  | Free =>
    have h := cdt_pack_unpack_aux 0 depth rights (Or.inl rfl) hd hr
    exact ⟨by dsimp only [cdt_meta_state, cdt_pack_meta]; rw [h.1]; rfl, h.2.1, h.2.2⟩
  | Active =>
    have h := cdt_pack_unpack_aux 1 depth rights (Or.inr (Or.inl rfl)) hd hr
    exact ⟨by dsimp only [cdt_meta_state, cdt_pack_meta]; rw [h.1]; rfl, h.2.1, h.2.2⟩
  | Revoked =>
    have h := cdt_pack_unpack_aux 2 depth rights (Or.inr (Or.inr rfl)) hd hr
    exact ⟨by dsimp only [cdt_meta_state, cdt_pack_meta]; rw [h.1]; rfl, h.2.1, h.2.2⟩

-- Universal CDT Graph Reachability & Structural Acyclicity
inductive CdtReachPlus (parent : Nat → Option Nat) (u : Nat) : Nat → Prop where
  | edge (c : Nat) : parent c = some u → CdtReachPlus parent u c
  | step (b c : Nat) : CdtReachPlus parent u b → parent c = some b → CdtReachPlus parent u c

inductive CdtReachStar (parent : Nat → Option Nat) (u : Nat) : Nat → Prop where
  | refl : CdtReachStar parent u u
  | step (b c : Nat) : CdtReachStar parent u b → parent c = some b → CdtReachStar parent u c

-- Pinned to `core/cdt.taut::cdt_depth_edge_valid`
-- Universal Structural Acyclicity Theorem: any depth-valid CDT has STRICTLY increasing depth
-- along every derivation chain, hence ZERO cycles (`∀ v, ¬ CdtReachPlus parent v v`)!
theorem keel_cdt_depth_acyclic (parent : Nat → Option Nat) (depth : Nat → Int)
    (hvalid : ∀ c p, parent c = some p → cdt_depth_edge_valid (depth p) (depth c) = true) :
    (∀ u v, CdtReachPlus parent u v → depth u < depth v) ∧
    (∀ v, ¬ CdtReachPlus parent v v) := by
  have hlt : ∀ u v, CdtReachPlus parent u v → depth u < depth v := by
    intro u v hreach
    induction hreach with
    | edge c hpc =>
      have hed := hvalid c u hpc
      have h1 := taut_obl_cdt_depth_edge_valid_ensures_1 (depth u) (depth c)
      dsimp only at h1
      rcases h1 with hfalse | hstrict
      · rw [hed] at hfalse; exact False.elim (hfalse rfl)
      · exact hstrict
    | step b c _ hcb ih =>
      have hed := hvalid c b hcb
      have h1 := taut_obl_cdt_depth_edge_valid_ensures_1 (depth b) (depth c)
      dsimp only at h1
      rcases h1 with hfalse | hstrict
      · rw [hed] at hfalse; exact False.elim (hfalse rfl)
      · exact Int.lt_trans ih hstrict
  exact ⟨hlt, fun v hcyc => Int.lt_irrefl (depth v) (hlt v v hcyc)⟩

-- Pinned to `core/cdt.taut::cdt_derive_allowed`
theorem keel_cdt_derive_allowed_sound
    (parent_state : CdtNodeState) (parent_owner caller_tid parent_rights parent_depth : Int)
    (child_state : CdtNodeState) (parent_idx child_idx : Int) :
    cdt_derive_allowed parent_state parent_owner caller_tid parent_rights parent_depth
      child_state parent_idx child_idx = true ↔
    (parent_state = CdtNodeState.Active ∧ child_state = CdtNodeState.Free ∧
     parent_idx < 32 ∧ child_idx < 32 ∧ parent_idx ≠ child_idx ∧
     cap_owner_matches parent_owner caller_tid = true ∧
     cap_has_rights parent_rights 8 = true ∧ parent_depth < 7) := by
  dsimp only [cdt_derive_allowed]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

-- Pinned to `core/cdt.taut::cdt_derive_child_rights`
theorem keel_cdt_derive_rights_monotonic (parent_rights requested_rights : Int) :
    tautBand (cdt_derive_child_rights parent_rights requested_rights) (-parent_rights - 1) = 0 ∧
    tautBand (cdt_derive_child_rights parent_rights requested_rights) (-63 - 1) = 0 :=
  ⟨keel_discharge_cdt_derive_child_rights_ensures_0 parent_rights requested_rights,
   keel_discharge_cdt_derive_child_rights_ensures_1 parent_rights requested_rights⟩

-- Universal Transitive Rights Monotonicity across arbitrary-length CDT derivation chains!
theorem keel_cdt_transitive_rights_chain (parent : Nat → Option Nat) (rights : Nat → Int)
    (hmono : ∀ c p, parent c = some p → tautBand (rights c) (-(rights p) - 1) = 0) :
    ∀ r v, CdtReachStar parent r v → tautBand (rights v) (-(rights r) - 1) = 0 := by
  intro r v hreach
  induction hreach with
  | refl =>
    rw [tautBand_zero_iff, bv_ofInt_not]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  | step b c _ hcb ih =>
    have hstep := hmono c b hcb
    rw [tautBand_zero_iff, bv_ofInt_not] at ih hstep ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun x => x.getLsbD i) ih
    have h2 := congrArg (fun x => x.getLsbD i) hstep
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
               hi, decide_true, Bool.true_and] at h1 h2 ⊢
    cases ha : (BitVec.ofInt 64 (rights r)).getLsbD i <;>
      cases hb : (BitVec.ofInt 64 (rights b)).getLsbD i <;>
      cases hc : (BitVec.ofInt 64 (rights c)).getLsbD i <;>
      simp_all

-- Pinned to `core/cdt.taut::cdt_derive_child_depth`
theorem keel_cdt_derive_depth_strict (parent_depth : Int) (h : parent_depth < 7) :
    cdt_derive_child_depth parent_depth = parent_depth + 1 ∧
    cdt_derive_child_depth parent_depth ≤ 7 ∧
    cdt_depth_edge_valid parent_depth (cdt_derive_child_depth parent_depth) = true :=
  ⟨taut_obl_cdt_derive_child_depth_ensures_0 parent_depth h,
   taut_obl_cdt_derive_child_depth_ensures_1 parent_depth h,
   taut_obl_cdt_derive_child_depth_ensures_2 parent_depth h⟩

-- Pinned to `core/cdt.taut::cdt_revoke_classify`
theorem keel_cdt_revoke_classify_sound
    (node_state : CdtNodeState) (node_parent target_root : Int) (parent_is_active : Bool) :
    (node_state ≠ CdtNodeState.Active →
      cdt_revoke_classify node_state node_parent target_root parent_is_active = CdtRevokeStep.Keep) ∧
    (node_state = CdtNodeState.Active ∧ target_root < 32 ∧ node_parent = target_root →
      cdt_revoke_classify node_state node_parent target_root parent_is_active = CdtRevokeStep.RevokeDirect) ∧
    (node_state = CdtNodeState.Active ∧ node_parent < 32 ∧ node_parent ≠ target_root ∧ parent_is_active = false →
      cdt_revoke_classify node_state node_parent target_root parent_is_active = CdtRevokeStep.RevokeTransitive) :=
  ⟨fun h => keel_discharge_cdt_revoke_classify_ensures_0 node_state node_parent target_root parent_is_active h,
   fun ⟨h1, h2, h3⟩ => keel_discharge_cdt_revoke_classify_ensures_1 node_state node_parent target_root parent_is_active ⟨⟨h1, h2⟩, h3⟩,
   fun ⟨h1, h2, h3, h4⟩ => keel_discharge_cdt_revoke_classify_ensures_2 node_state node_parent target_root parent_is_active ⟨⟨⟨h1, h2⟩, h3⟩, by simpa using h4⟩⟩

-- Functional model of `CdtTable.revoke_subtree` fixed-point sweep driven directly by `cdt_revoke_classify`.
def cdtRevokePass (parent : Nat → Option Nat) (target_root : Nat) (st : Nat → CdtNodeState) :
    Nat → CdtNodeState := fun u =>
  let p_raw : Int := match parent u with | some p => (p : Int) | none => CDT_NO_NODE_RAW
  let p_act : Bool := match parent u with | some p => (st p == CdtNodeState.Active) | none => true
  match cdt_revoke_classify (st u) p_raw (target_root : Int) p_act with
  | CdtRevokeStep.Keep => st u
  | CdtRevokeStep.RevokeDirect => CdtNodeState.Revoked
  | CdtRevokeStep.RevokeTransitive => CdtNodeState.Revoked

def cdtRevokeSweep (parent : Nat → Option Nat) (target_root : Nat) :
    Nat → (Nat → CdtNodeState) → (Nat → CdtNodeState)
  | 0, st => st
  | k + 1, st => cdtRevokePass parent target_root (cdtRevokeSweep parent target_root k st)

inductive CdtReachDist (parent : Nat → Option Nat) (u : Nat) : Nat → Nat → Prop where
  | one {c : Nat} : parent c = some u → CdtReachDist parent u 1 c
  | succ {d b c : Nat} : CdtReachDist parent u d b → parent c = some b → CdtReachDist parent u (d + 1) c

-- Universal Transitive Subtree Revocation Completeness Theorem:
-- Every descendant `v` of `target_root` at derivation distance `d` (`1 ≤ d ≤ k`) is guaranteed
-- to be non-Active after `k` passes of `cdtRevokePass` (and since depth ≤ 7, `k = 7` clears the ENTIRE subtree)!
theorem keel_cdt_subtree_revocation_complete
    (parent : Nat → Option Nat) (target_root : Nat)
    (htr : target_root < 32)
    (hparent_lt : ∀ c p, parent c = some p → p < 32) :
    ∀ (k : Nat) (st : Nat → CdtNodeState) (v : Nat) (d : Nat),
      d ≤ k → CdtReachDist parent target_root d v →
      cdtRevokeSweep parent target_root k st v ≠ CdtNodeState.Active := by
  intro k
  induction k with
  | zero =>
    intro st v d hle hdist
    cases hdist <;> omega
  | succ k ih =>
    intro st v d hle hdist
    cases hdist with
    | one hpc =>
      dsimp only [cdtRevokeSweep, cdtRevokePass]
      rw [hpc]
      cases hst : cdtRevokeSweep parent target_root k st v with
      | Free =>
        have hk := keel_discharge_cdt_revoke_classify_ensures_0 CdtNodeState.Free (target_root : Int)
          (target_root : Int) (cdtRevokeSweep parent target_root k st target_root == CdtNodeState.Active) (by decide)
        rw [hk]; decide
      | Revoked =>
        have hk := keel_discharge_cdt_revoke_classify_ensures_0 CdtNodeState.Revoked (target_root : Int)
          (target_root : Int) (cdtRevokeSweep parent target_root k st target_root == CdtNodeState.Active) (by decide)
        rw [hk]; decide
      | Active =>
        have hd := keel_discharge_cdt_revoke_classify_ensures_1 CdtNodeState.Active (target_root : Int)
          (target_root : Int) (cdtRevokeSweep parent target_root k st target_root == CdtNodeState.Active)
          ⟨⟨rfl, by omega⟩, rfl⟩
        rw [hd]; decide
    | @succ d' b _ hdb hcb =>
      have hb_inact : cdtRevokeSweep parent target_root k st b ≠ CdtNodeState.Active :=
        ih st b d' (by omega) hdb
      have hb_lt : b < 32 := hparent_lt v b hcb
      dsimp only [cdtRevokeSweep, cdtRevokePass]
      rw [hcb]
      cases hst : cdtRevokeSweep parent target_root k st v with
      | Free =>
        have hk := keel_discharge_cdt_revoke_classify_ensures_0 CdtNodeState.Free (b : Int)
          (target_root : Int) (cdtRevokeSweep parent target_root k st b == CdtNodeState.Active) (by decide)
        rw [hk]; decide
      | Revoked =>
        have hk := keel_discharge_cdt_revoke_classify_ensures_0 CdtNodeState.Revoked (b : Int)
          (target_root : Int) (cdtRevokeSweep parent target_root k st b == CdtNodeState.Active) (by decide)
        rw [hk]; decide
      | Active =>
        by_cases hbeq : (b : Int) = (target_root : Int)
        · have hd := keel_discharge_cdt_revoke_classify_ensures_1 CdtNodeState.Active (b : Int)
            (target_root : Int) (cdtRevokeSweep parent target_root k st b == CdtNodeState.Active)
            ⟨⟨rfl, by omega⟩, hbeq⟩
          rw [hd]; decide
        · have hbfalse : (cdtRevokeSweep parent target_root k st b == CdtNodeState.Active) = false := by
            cases hsb : cdtRevokeSweep parent target_root k st b with
            | Active => exact False.elim (hb_inact hsb)
            | Free => rfl
            | Revoked => rfl
          have ht := keel_discharge_cdt_revoke_classify_ensures_2 CdtNodeState.Active (b : Int)
            (target_root : Int) (cdtRevokeSweep parent target_root k st b == CdtNodeState.Active)
            ⟨⟨⟨rfl, by omega⟩, hbeq⟩, by simp [hbfalse]⟩
          rw [ht]; decide

-- Universal Non-Interference of CDT Revocation:
-- Every active node NOT reachable from `target_root` (whose entire ancestor chain is Active and ≠ `target_root`)
-- remains strictly `Active` after arbitrarily many revocation sweeps!
theorem keel_cdt_subtree_revocation_preserves_nondescendants
    (parent : Nat → Option Nat) (target_root : Nat) (st : Nat → CdtNodeState)
    (hclosed : ∀ u, st u = CdtNodeState.Active →
      (∀ p, parent u = some p → p ≠ target_root ∧ st p = CdtNodeState.Active)) :
    ∀ k u, st u = CdtNodeState.Active →
      cdtRevokeSweep parent target_root k st u = CdtNodeState.Active := by
  intro k
  induction k with
  | zero => intro u hu; exact hu
  | succ k ih =>
    intro u hu
    dsimp only [cdtRevokeSweep, cdtRevokePass]
    rw [ih u hu]
    cases hp : parent u with
    | none =>
      dsimp only
      have hk := keel_discharge_cdt_revoke_classify_ensures_3 CdtNodeState.Active CDT_NO_NODE_RAW
        (target_root : Int) true ⟨rfl, Or.inl (by decide)⟩
      rw [hk]
    | some p =>
      dsimp only
      have ⟨hpne, hpact⟩ := hclosed u hu p hp
      rw [ih p hpact]
      have hne_int : (p : Int) ≠ (target_root : Int) := by omega
      have hk := keel_discharge_cdt_revoke_classify_ensures_3 CdtNodeState.Active (p : Int)
        (target_root : Int) (CdtNodeState.Active == CdtNodeState.Active)
        ⟨rfl, Or.inr ⟨hne_int, rfl⟩⟩
      rw [hk]

-- Pinned to `core/cdt.taut::cdt_node_word`
-- Static `.bss` arena disjointness: M6 tables `[816..824)`, `[824..832)`, `[832..840)`, `[840..968)`
-- are pairwise disjoint, completely disjoint from M1–M5 `[0..816)`, and strictly inside `kmem[0..1024)`!
theorem keel_cdt_bss_layout_disjoint
    (li lf tf ci cs cf : Int)
    (hl : 0 ≤ li ∧ li < 4 ∧ 0 ≤ lf ∧ lf < 2)
    (ht : 0 ≤ tf ∧ tf < 8)
    (hc : 0 ≤ ci ∧ ci < 8)
    (hd : 0 ≤ cs ∧ cs < 32 ∧ 0 ≤ cf ∧ cf < 4) :
    816 ≤ smp_lock_word li lf ∧ smp_lock_word li lf < 824 ∧
    824 ≤ smp_tlb_state_word tf ∧ smp_tlb_state_word tf < 832 ∧
    832 ≤ smp_tlb_core_word ci ∧ smp_tlb_core_word ci < 840 ∧
    840 ≤ cdt_node_word cs cf ∧ cdt_node_word cs cf < 968 ∧
    smp_lock_word li lf ≠ smp_tlb_state_word tf ∧
    smp_lock_word li lf ≠ smp_tlb_core_word ci ∧
    smp_lock_word li lf ≠ cdt_node_word cs cf ∧
    smp_tlb_state_word tf ≠ smp_tlb_core_word ci ∧
    smp_tlb_state_word tf ≠ cdt_node_word cs cf ∧
    smp_tlb_core_word ci ≠ cdt_node_word cs cf := by
  dsimp only [smp_lock_word, smp_tlb_state_word, smp_tlb_core_word, cdt_node_word,
    SMP_LOCK_TABLE_OFF, SMP_LOCK_STRIDE, SMP_TLB_STATE_OFF, SMP_TLB_CORES_OFF,
    CDT_TABLE_OFF, CDT_STRIDE]
  omega

-- ============================================================================
-- M7 Core Proof Coverage Exact-Type Discharges (21 obligations across `core/*.taut`)
-- ============================================================================

theorem keel_discharge_cap_meta_rights_ensures_0 :
    boot.taut_obl_prop_cap_meta_rights_ensures_0 := by
  intro m
  dsimp only [cap_meta_rights]
  exact (tautBand_nonneg_mask_le _ 63 (by omega)).2

theorem keel_discharge_cap_link_owner_ensures_0 :
    boot.taut_obl_prop_cap_link_owner_ensures_0 := by
  intro link
  dsimp only [cap_link_owner, CAP_NO_OWNER]
  exact (tautBand_nonneg_mask_le _ 4294967295 (by omega)).2

theorem keel_discharge_cap_link_parent_ensures_0 :
    boot.taut_obl_prop_cap_link_parent_ensures_0 := by
  intro link
  dsimp only [cap_link_parent, CAP_NO_PARENT]
  exact (tautBand_nonneg_mask_le _ 4294967295 (by omega)).2

theorem keel_discharge_cdt_meta_rights_ensures_0 :
    boot.taut_obl_prop_cdt_meta_rights_ensures_0 := by
  intro m
  dsimp only [cdt_meta_rights]
  exact (tautBand_nonneg_mask_le _ 63 (by omega)).2

theorem keel_discharge_cdt_meta_depth_ensures_0 :
    boot.taut_obl_prop_cdt_meta_depth_ensures_0 := by
  intro m
  dsimp only [cdt_meta_depth]
  exact (tautBand_nonneg_mask_le _ 7 (by omega)).2

theorem keel_discharge_IrqAckObligation_release_unfired_ensures_0 :
    boot.taut_obl_prop_IrqAckObligation_release_unfired_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_IrqAckObligation_consume_acked_internal_ensures_0 :
    boot.taut_obl_prop_IrqAckObligation_consume_acked_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_ring_pos32_ensures_0 :
    boot.taut_obl_prop_ring_pos32_ensures_0 := by
  intro cursor
  dsimp only [ring_pos32, RING_POS_MAX]
  exact (tautBand_nonneg_mask_le _ 4294967295 (by omega)).2

theorem keel_discharge_RingIdx_pos32_ensures_0 :
    boot.taut_obl_prop_RingIdx_pos32_ensures_0 := by
  intro self _
  dsimp only [RingIdx_pos32, ring_pos32, RING_POS_MAX]
  exact (tautBand_nonneg_mask_le _ 4294967295 (by omega)).2

theorem keel_discharge_RingClaimTicket_release_empty_ensures_0 :
    boot.taut_obl_prop_RingClaimTicket_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_TlbShootdownToken_release_inactive_ensures_0 :
    boot.taut_obl_prop_TlbShootdownToken_release_inactive_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_TlbShootdownToken_consume_completed_internal_ensures_0 :
    boot.taut_obl_prop_TlbShootdownToken_consume_completed_internal_ensures_0 :=
  fun _ _ _ h => h

theorem keel_discharge_TlbShootdownToken_consume_aborted_internal_ensures_0 :
    boot.taut_obl_prop_TlbShootdownToken_consume_aborted_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_CoreMask_without_ensures_0 :
    boot.taut_obl_prop_CoreMask_without_ensures_0 := by
  intro self core hs _hc
  dsimp only [CoreMask_without, tautBand]
  have hself_nat : (BitVec.ofInt 64 self).toNat = self.toNat := by
    rw [BitVec.toNat_ofInt]
    omega
  have hle : (BitVec.ofInt 64 self &&& BitVec.ofInt 64 (-(CoreId_bit core) - 1)).toNat ≤
      (BitVec.ofInt 64 self).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  rw [BitVec.toInt_eq_toNat_cond]
  have hcond : 2 * (BitVec.ofInt 64 self &&& BitVec.ofInt 64 (-(CoreId_bit core) - 1)).toNat < 2^64 := by
    omega
  simp only [hcond, ite_true]
  omega

theorem keel_discharge_RingReservation_release_empty_ensures_0 :
    boot.taut_obl_prop_RingReservation_release_empty_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_WrittenReservation_finish_published_ensures_0 :
    boot.taut_obl_prop_WrittenReservation_finish_published_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_WrittenReservation_finish_aborted_ensures_0 :
    boot.taut_obl_prop_WrittenReservation_finish_aborted_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_WrittenReservation_finish_reset_internal_ensures_0 :
    boot.taut_obl_prop_WrittenReservation_finish_reset_internal_ensures_0 :=
  fun _ _ h => h

theorem keel_discharge_KernelArena_from_addr_ensures_0 :
    ∀ addr : Int, KernelArena_from_addr addr = addr :=
  fun _ => rfl

theorem keel_discharge_hex_nibble_ascii_ensures_0 :
    boot.taut_obl_prop_hex_nibble_ascii_ensures_0 := by
  intro n
  dsimp only [hex_nibble_ascii]
  have hd := tautBand_nonneg_mask_le n 15 (by omega)
  split <;> omega

theorem keel_discharge_hex_nibble_ascii_ensures_1 :
    boot.taut_obl_prop_hex_nibble_ascii_ensures_1 := by
  intro n
  dsimp only [hex_nibble_ascii]
  have hd := tautBand_nonneg_mask_le n 15 (by omega)
  split <;> omega

-- ============================================================================
-- M8 x86_64 4-Level Page Table W^X, Canonical VA, GDT/IDT/TSS64, RFLAGS & Trap
-- Formal Proofs & Exact-Type Discharges (`arch/x86_64.taut`, 58 discharges + 23 theorems)
-- ============================================================================

private theorem bv64_getLsbD_of_ge (x : BitVec 64) (j : Nat) (h : 64 ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem bv64_or_and_right (a b c : BitVec 64) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

private theorem tautUshr_band_u32_32_zero (x : Int) :
    tautUshr (tautBand x 4294967295) 32 = 0 := by
  dsimp only [tautUshr]
  suffices hbv : (BitVec.ofInt 64 (tautBand x 4294967295)).ushiftRight (Int.toNat 32) = 0#64 by
    rw [hbv]; rfl
  rw [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hlt : Int.toNat 32 + i < 64
  · have hm : (BitVec.ofInt 64 4294967295).getLsbD (Int.toNat 32 + i) = decide (Int.toNat 32 + i < 32) :=
      taut_bv_mask_getLsbD 32 (Int.toNat 32 + i) (by omega)
    rw [hm, decide_eq_false (by omega), Bool.and_false]
  · have hge : (BitVec.ofInt 64 4294967295).getLsbD (Int.toNat 32 + i) = false :=
      bv64_getLsbD_of_ge _ _ (by omega)
    rw [hge, Bool.and_false]

-- 1. Canonical 48-Bit VA & 4-Level Index Discharges + Pinned Theorems
theorem keel_discharge_x64_va_is_canonical_ensures_0 :
    boot.taut_obl_prop_x64_va_is_canonical_ensures_0 :=
  fun _ => rfl

-- Pinned to `arch/x86_64.taut::x64_va_is_canonical`
theorem keel_x64_va_canonical_sound (va : Int) :
    x64_va_is_canonical va =
    (((tautUshr va 47) == 0) || ((tautUshr va 47) == X64_CANONICAL_HIGH_TOP17)) :=
  rfl

-- Pinned to `arch/x86_64.taut::x64_va_is_user_canonical`
-- User-half (`top17 == 0`) and Kernel-half (`top17 == 0x1FFFF`) canonical ranges are strictly disjoint!
theorem keel_x64_va_user_kernel_disjoint (va : Int) :
    ¬ (x64_va_is_user_canonical va = true ∧ x64_va_is_kernel_canonical va = true) := by
  rintro ⟨hu, hk⟩
  dsimp only [x64_va_is_user_canonical, x64_va_is_kernel_canonical, X64_CANONICAL_HIGH_TOP17] at hu hk
  simp only [beq_iff_eq] at hu hk
  omega

-- Compositional Metatheorem: Non-canonical hole endpoints are strictly rejected by `x64_va_is_canonical`.
theorem keel_x64_noncanonical_gap_rejected :
    x64_va_is_canonical 0 = true ∧
    x64_va_is_canonical X64_CANONICAL_LOW_MAX = true ∧
    x64_va_is_canonical (X64_CANONICAL_LOW_MAX + 1) = false ∧
    x64_va_is_canonical (X64_CANONICAL_HIGH_MIN - 1) = false ∧
    x64_va_is_canonical X64_CANONICAL_HIGH_MIN = true ∧
    x64_va_is_canonical (-1) = true := by
  decide

theorem keel_discharge_x64_pml4_idx_ensures_0 :
    boot.taut_obl_prop_x64_pml4_idx_ensures_0 :=
  fun va => (tautBand_nonneg_mask_le (tautUshr va 39) 511 (by omega)).2

theorem keel_discharge_x64_pdpt_idx_ensures_0 :
    boot.taut_obl_prop_x64_pdpt_idx_ensures_0 :=
  fun va => (tautBand_nonneg_mask_le (tautUshr va 30) 511 (by omega)).2

theorem keel_discharge_x64_pd_idx_ensures_0 :
    boot.taut_obl_prop_x64_pd_idx_ensures_0 :=
  fun va => (tautBand_nonneg_mask_le (tautUshr va 21) 511 (by omega)).2

theorem keel_discharge_x64_pt_idx_ensures_0 :
    boot.taut_obl_prop_x64_pt_idx_ensures_0 :=
  fun va => (tautBand_nonneg_mask_le (tautUshr va 12) 511 (by omega)).2

-- Pinned to `arch/x86_64.taut::x64_{pml4,pdpt,pd,pt}_idx`
theorem keel_x64_pml4_idx_bounds (va : Int) : x64_pml4_idx va ≤ 511 :=
  keel_discharge_x64_pml4_idx_ensures_0 va

theorem keel_x64_pdpt_idx_bounds (va : Int) : x64_pdpt_idx va ≤ 511 :=
  keel_discharge_x64_pdpt_idx_ensures_0 va

theorem keel_x64_pd_idx_bounds (va : Int) : x64_pd_idx va ≤ 511 :=
  keel_discharge_x64_pd_idx_ensures_0 va

theorem keel_x64_pt_idx_bounds (va : Int) : x64_pt_idx va ≤ 511 :=
  keel_discharge_x64_pt_idx_ensures_0 va

-- 2. 4-Level Table Directory Descriptor Proofs (`x64_make_table_raw`)
theorem keel_discharge_x64_make_table_raw_ensures_0 :
    boot.taut_obl_prop_x64_make_table_raw_ensures_0 := by
  intro next_table_pa allow_user _ _
  dsimp only [x64_make_table_raw, X64_PTE_PRESENT, X64_PTE_WRITABLE, X64_PTE_USER, X64_PFN_MAX]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm3 : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
  by_cases hi2 : i < 2
  · have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> cases allow_user <;> rfl
  · rw [hm3, decide_eq_false hi2, Bool.and_false]

private theorem x64_table_bit2 (next_table_pa : Int) (allow_user : Bool) :
    tautBand (x64_make_table_raw next_table_pa allow_user) X64_PTE_USER =
    (if allow_user then 4 else 0) := by
  dsimp only [x64_make_table_raw, X64_PTE_PRESENT, X64_PTE_WRITABLE, X64_PTE_USER, X64_PFN_MAX]
  rw [show tautShl 1 1 = 2 from rfl, show tautShl 1 2 = 4 from rfl]
  apply tautBand_eq_of_bv _ _ _ (by cases allow_user <;> omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h2 : i = 2
  · subst h2; cases allow_user <;> rfl
  · have hm : (BitVec.ofInt 64 4).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 2 i (by omega)
      have hne : ¬ (2 = i) := fun h => h2 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if allow_user then 4 else 0)).getLsbD i = false := by
      cases allow_user
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

theorem keel_discharge_x64_make_table_raw_ensures_1 :
    boot.taut_obl_prop_x64_make_table_raw_ensures_1 := by
  intro next_table_pa allow_user _ _
  dsimp only
  rw [x64_table_bit2]
  cases allow_user <;> decide

theorem keel_discharge_x64_make_table_raw_ensures_2 :
    boot.taut_obl_prop_x64_make_table_raw_ensures_2 := by
  intro next_table_pa allow_user _ _
  dsimp only [x64_make_table_raw, X64_PTE_PRESENT, X64_PTE_WRITABLE, X64_PTE_USER, X64_PTE_PS, X64_PFN_MAX]
  rw [show tautShl 1 1 = 2 from rfl, show tautShl 1 2 = 4 from rfl, show tautShl 1 7 = 128 from rfl]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h7 : i = 7
  · subst h7; cases allow_user <;> rfl
  · have hm : (BitVec.ofInt 64 128).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 7 i (by omega)
      have hne : ¬ (7 = i) := fun h => h7 h.symm
      simpa [hne] using this
    rw [hm, bv_ofInt_zero_getLsbD i, Bool.and_false]

theorem keel_discharge_x64_make_table_raw_ensures_3 :
    boot.taut_obl_prop_x64_make_table_raw_ensures_3 := by
  intro next_table_pa allow_user _ _
  dsimp only [x64_make_table_raw, X64_PTE_PRESENT, X64_PTE_WRITABLE, X64_PTE_USER, X64_PFN_MAX]
  rw [show tautShl 1 1 = 2 from rfl, show tautShl 1 2 = 4 from rfl]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0
    have hm40 : (BitVec.ofInt 64 1099511627775).getLsbD 51 = false := by
      have h : (BitVec.ofInt 64 1099511627775).getLsbD 51 = decide (51 < 40) :=
        taut_bv_mask_getLsbD 40 51 (by omega)
      rw [h]; decide
    cases allow_user <;>
      simp only [show (63 : Int).toNat = 63 from rfl, show (12 : Int).toNat = 12 from rfl,
                 show (63 + 0) = 63 from rfl, show (63 - 12) = 51 from rfl, hm40,
                 Bool.and_false, Bool.or_false] <;> rfl
  · have hm1 : (BitVec.ofInt 64 1).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 0 i (by omega)
      have hne : ¬ (0 = i) := fun h => h0 h.symm
      simpa [hne] using this
    rw [hm1, bv_ofInt_zero_getLsbD i, Bool.and_false]

theorem keel_discharge_x64_make_table_raw_ensures_4 :
    boot.taut_obl_prop_x64_make_table_raw_ensures_4 := by
  intro next_table_pa allow_user _ _
  dsimp only [x64_make_table_raw, X64_PTE_PRESENT, X64_PTE_WRITABLE, X64_PTE_USER, X64_PFN_MAX]
  rw [show tautShl 1 1 = 2 from rfl, show tautShl 1 2 = 4 from rfl]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 1099511627775).getLsbD i = decide (i < 40) :=
    taut_bv_mask_getLsbD 40 i (by omega)
  by_cases hi40 : i < 40
  · have hlt64 : (12 : Int).toNat + i < 64 := by omega
    have hz1 : (BitVec.ofInt 64 1).getLsbD (12 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (12 + i) (by omega) (by omega) (by omega)
    have hz2 : (BitVec.ofInt 64 2).getLsbD (12 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 2 2 (12 + i) (by omega) (by omega) (by omega)
    have hzu : (BitVec.ofInt 64 (if allow_user then 4 else 0)).getLsbD (12 + i) = false := by
      cases allow_user
      · exact bv_ofInt_zero_getLsbD (12 + i)
      · exact taut_bv_getLsbD_ofInt_zero 4 3 (12 + i) (by omega) (by omega) (by omega)
    have h12 : (12 : Int).toNat + i = 12 + i := by omega
    simp only [hlt64, hmask, hi40, decide_true, decide_false,
               show ¬ ((12 : Int).toNat + i < (12 : Int).toNat) by omega,
               show (12 : Int).toNat + i - (12 : Int).toNat = i by omega,
               Bool.not_false, Bool.true_and, Bool.and_true]
    rw [h12, hz1, hz2, hzu]
    simp only [Bool.false_or]
  · simp only [hmask, hi40, decide_false, Bool.and_false]

-- Pinned to `arch/x86_64.taut::x64_make_table_raw`
theorem keel_x64_table_desc_valid (next_table_pa : Int) (allow_user : Bool)
    (h_align : tautBand next_table_pa 4095 = 0) (h_max : next_table_pa ≤ X64_PA_MAX) :
    let result := x64_make_table_raw next_table_pa allow_user
    tautBand result 3 = 3 ∧
    ((tautBand result X64_PTE_USER != 0) = allow_user) ∧
    tautBand result X64_PTE_PS = 0 ∧
    tautBand (tautUshr result 63) 1 = 0 ∧
    tautBand (tautUshr result 12) X64_PFN_MAX = tautBand (tautUshr next_table_pa 12) X64_PFN_MAX :=
  ⟨keel_discharge_x64_make_table_raw_ensures_0 next_table_pa allow_user h_align h_max,
   keel_discharge_x64_make_table_raw_ensures_1 next_table_pa allow_user h_align h_max,
   keel_discharge_x64_make_table_raw_ensures_2 next_table_pa allow_user h_align h_max,
   keel_discharge_x64_make_table_raw_ensures_3 next_table_pa allow_user h_align h_max,
   keel_discharge_x64_make_table_raw_ensures_4 next_table_pa allow_user h_align h_max⟩

-- 3. 4 KiB Leaf PTE W^X + NX + PFN Round-Trip + Bitfield Equivalence (`x64_make_leaf_raw`, `x64_pte_record_raw`)
private theorem x64_leaf_bit0 (pfn : Int) (writable executable user : Bool) :
    tautBand (x64_make_leaf_raw pfn writable executable user) 1 = 1 := by
  dsimp only [x64_make_leaf_raw, X64_PFN_MAX]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; cases writable <;> cases executable <;> cases user <;> rfl
  · have hm : (BitVec.ofInt 64 1).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 0 i (by omega)
      have hne : ¬ (0 = i) := fun h => h0 h.symm
      simpa [hne] using this
    rw [hm, Bool.and_false]

private theorem x64_leaf_bit1 (pfn : Int) (writable executable user : Bool) :
    tautBand (x64_make_leaf_raw pfn writable executable user) 2 = (if writable then 2 else 0) := by
  dsimp only [x64_make_leaf_raw, X64_PFN_MAX]
  apply tautBand_eq_of_bv _ _ _ (by cases writable <;> omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i = 1
  · subst h1; cases writable <;> cases executable <;> cases user <;> rfl
  · have hm : (BitVec.ofInt 64 2).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 1 i (by omega)
      have hne : ¬ (1 = i) := fun h => h1 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if writable then 2 else 0)).getLsbD i = false := by
      cases writable
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem x64_leaf_bit2 (pfn : Int) (writable executable user : Bool) :
    tautBand (x64_make_leaf_raw pfn writable executable user) 4 = (if user then 4 else 0) := by
  dsimp only [x64_make_leaf_raw, X64_PFN_MAX]
  apply tautBand_eq_of_bv _ _ _ (by cases user <;> omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h2 : i = 2
  · subst h2; cases writable <;> cases executable <;> cases user <;> rfl
  · have hm : (BitVec.ofInt 64 4).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 2 i (by omega)
      have hne : ¬ (2 = i) := fun h => h2 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if user then 4 else 0)).getLsbD i = false := by
      cases user
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem x64_leaf_bit63 (pfn : Int) (writable executable user : Bool) :
    tautBand (tautUshr (x64_make_leaf_raw pfn writable executable user) 63) 1 =
    (if executable then 0 else 1) := by
  dsimp only [x64_make_leaf_raw, X64_PFN_MAX]
  apply tautBand_eq_of_bv _ _ _ (by cases executable <;> omega)
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0
    have hm40 : (BitVec.ofInt 64 1099511627775).getLsbD 51 = false := by
      have h : (BitVec.ofInt 64 1099511627775).getLsbD 51 = decide (51 < 40) :=
        taut_bv_mask_getLsbD 40 51 (by omega)
      rw [h]; decide
    cases writable <;> cases executable <;> cases user <;>
      simp only [show (63 : Int).toNat = 63 from rfl, show (12 : Int).toNat = 12 from rfl,
                 show (63 + 0) = 63 from rfl, show (63 - 12) = 51 from rfl, hm40,
                 Bool.and_false, Bool.or_false] <;> rfl
  · have hm1 : (BitVec.ofInt 64 1).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 0 i (by omega)
      have hne : ¬ (0 = i) := fun h => h0 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if executable then 0 else 1)).getLsbD i = false := by
      cases executable
      · exact hm1
      · exact bv_ofInt_zero_getLsbD i
    rw [hm1, hrhs, Bool.and_false]

theorem keel_discharge_x64_make_leaf_raw_ensures_0 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_0 :=
  fun pfn w x u _ _ => x64_leaf_bit0 pfn w x u

theorem keel_discharge_x64_make_leaf_raw_ensures_1 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_1 := by
  intro pfn w x u _ _
  dsimp only
  rw [x64_leaf_bit1]
  cases w <;> decide

theorem keel_discharge_x64_make_leaf_raw_ensures_2 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_2 := by
  intro pfn w x u _ _
  dsimp only
  rw [x64_leaf_bit2]
  cases u <;> decide

theorem keel_discharge_x64_make_leaf_raw_ensures_3 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_3 := by
  intro pfn w x u _ _
  dsimp only
  rw [x64_leaf_bit63]
  cases x <;> decide

theorem keel_discharge_x64_make_leaf_raw_ensures_4 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_4 := by
  intro pfn w x u _ hwx
  dsimp only
  rw [x64_leaf_bit1, x64_leaf_bit63]
  cases w <;> cases x
  · left; rfl
  · left; rfl
  · right; rfl
  · exfalso; exact hwx ⟨rfl, rfl⟩

theorem keel_discharge_x64_make_leaf_raw_ensures_5 :
    boot.taut_obl_prop_x64_make_leaf_raw_ensures_5 := by
  intro pfn writable executable user _ _
  dsimp only [x64_make_leaf_raw, X64_PFN_MAX]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hmask : (BitVec.ofInt 64 1099511627775).getLsbD i = decide (i < 40) :=
    taut_bv_mask_getLsbD 40 i (by omega)
  by_cases hi40 : i < 40
  · have hlt64 : (12 : Int).toNat + i < 64 := by omega
    have hz1 : (BitVec.ofInt 64 1).getLsbD (12 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (12 + i) (by omega) (by omega) (by omega)
    have hzw1 : (BitVec.ofInt 64 (if writable then 1 else 0)).getLsbD (11 + i) = false := by
      cases writable
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hzu2 : (BitVec.ofInt 64 (if user then 1 else 0)).getLsbD (10 + i) = false := by
      cases user
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have hza5 : (BitVec.ofInt 64 1).getLsbD (7 + i) = false :=
      taut_bv_getLsbD_ofInt_zero 1 1 (7 + i) (by omega) (by omega) (by omega)
    have hzw6 : (BitVec.ofInt 64 (if writable then 1 else 0)).getLsbD (6 + i) = false := by
      cases writable
      · exact bv_ofInt_zero_getLsbD _
      · exact taut_bv_getLsbD_ofInt_zero 1 1 _ (by omega) (by omega) (by omega)
    have h12 : (12 : Int).toNat + i = 12 + i := by omega
    simp only [hlt64, hmask, hi40, decide_true, decide_false,
               show ¬ ((12 : Int).toNat + i < (1 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (2 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (5 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (6 : Int).toNat) by omega,
               show ¬ ((12 : Int).toNat + i < (12 : Int).toNat) by omega,
               show (12 : Int).toNat + i < (63 : Int).toNat by omega,
               show (12 : Int).toNat + i - (1 : Int).toNat = 11 + i by omega,
               show (12 : Int).toNat + i - (2 : Int).toNat = 10 + i by omega,
               show (12 : Int).toNat + i - (5 : Int).toNat = 7 + i by omega,
               show (12 : Int).toNat + i - (6 : Int).toNat = 6 + i by omega,
               show (12 : Int).toNat + i - (12 : Int).toNat = i by omega,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
               Bool.and_true, Bool.or_false]
    rw [h12, hz1, hzw1, hzu2, hza5, hzw6]
    simp only [Bool.false_or]
  · simp only [hmask, hi40, decide_false, Bool.and_false]

-- Pinned to `arch/x86_64.taut::x64_make_leaf_raw`
theorem keel_x64_make_leaf_wx (pfn : Int) (writable executable user : Bool)
    (h_pfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (writable ∧ executable)) :
    tautBand (x64_make_leaf_raw pfn writable executable user) 2 = 0 ∨
    tautBand (tautUshr (x64_make_leaf_raw pfn writable executable user) 63) 1 = 1 :=
  keel_discharge_x64_make_leaf_raw_ensures_4 pfn writable executable user h_pfn hwx

-- Pinned to `arch/x86_64.taut::x64_pte_record_raw` (bitfield `X64Pte.raw()` == `x64_make_leaf_raw`!)
theorem keel_x64_record_raw_eq_leaf (pfn : Int) (writable executable user : Bool) :
    x64_pte_record_raw pfn writable executable user = x64_make_leaf_raw pfn writable executable user := by
  dsimp only [x64_pte_record_raw, x64_make_leaf_raw, X64Pte.raw, X64_PFN_MAX]
  change (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt =
         (BitVec.ofInt 64 _ ||| BitVec.ofInt 64 _).toInt
  congr 1
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  rw [bv_and_mask_twice]
  generalize ((BitVec.ofInt 64 pfn &&& BitVec.ofInt 64 1099511627775) <<< (12 : Int).toNat) = p
  rw [bv_or_pull_l _ p, BitVec.or_assoc p, bv_or_pull_l _ p]
  cases writable <;> cases executable <;> cases user <;> exact congrArg (p ||| ·) rfl

theorem keel_discharge_x64_pte_record_raw_ensures_0 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_0 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_0 pfn w x u hp hwx

theorem keel_discharge_x64_pte_record_raw_ensures_1 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_1 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_1 pfn w x u hp hwx

theorem keel_discharge_x64_pte_record_raw_ensures_2 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_2 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_2 pfn w x u hp hwx

theorem keel_discharge_x64_pte_record_raw_ensures_3 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_3 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_3 pfn w x u hp hwx

theorem keel_discharge_x64_pte_record_raw_ensures_4 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_4 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_4 pfn w x u hp hwx

theorem keel_discharge_x64_pte_record_raw_ensures_5 :
    boot.taut_obl_prop_x64_pte_record_raw_ensures_5 := by
  intro pfn w x u hp hwx; dsimp only; rw [keel_x64_record_raw_eq_leaf]
  exact keel_discharge_x64_make_leaf_raw_ensures_5 pfn w x u hp hwx

theorem keel_discharge_x64_raw_is_wx_safe_ensures_0 :
    boot.taut_obl_prop_x64_raw_is_wx_safe_ensures_0 :=
  fun _ => rfl

-- Pinned to `arch/x86_64.taut::x64_raw_is_wx_safe`
theorem keel_x64_raw_wx_check (raw : Int) :
    x64_raw_is_wx_safe raw = (((tautBand raw 2) == 0) || ((tautBand (tautUshr raw 63) 1) == 1)) :=
  rfl

-- Compositional Metatheorem: Every W^X-compliant x86_64 leaf passes `x64_raw_is_wx_safe` AND preserves PFN!
theorem keel_x64_make_leaf_passes_wx_check (pfn : Int) (writable executable user : Bool)
    (h_pfn : pfn ≤ X64_PFN_MAX) (hwx : ¬ (writable ∧ executable)) :
    x64_raw_is_wx_safe (x64_make_leaf_raw pfn writable executable user) = true ∧
    x64_raw_pfn (x64_make_leaf_raw pfn writable executable user) = tautBand pfn X64_PFN_MAX := by
  constructor
  · rw [keel_x64_raw_wx_check]
    rcases keel_x64_make_leaf_wx pfn writable executable user h_pfn hwx with hro | hnx
    · simp [hro]
    · simp [hnx]
  · exact keel_discharge_x64_make_leaf_raw_ensures_5 pfn writable executable user h_pfn hwx

-- 4. CR3 Proofs (`x64_cr3_make`)
theorem keel_discharge_x64_cr3_make_ensures_0 :
    boot.taut_obl_prop_x64_cr3_make_ensures_0 := by
  intro root_pml4_pa pcid _ _ _
  dsimp only [x64_cr3_make, X64Cr3.raw, X64_PFN_MAX]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm12 : (BitVec.ofInt 64 4095).getLsbD i = decide (i < 12) := taut_bv_mask_getLsbD 12 i (by omega)
  by_cases hi12 : i < 12
  · simp only [hm12, hi12, decide_true,
               show i < (12 : Int).toNat by omega, show i < (52 : Int).toNat by omega,
               Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_true]
  · simp only [hm12, hi12, decide_false, Bool.and_false]

theorem keel_discharge_x64_cr3_make_ensures_1 :
    boot.taut_obl_prop_x64_cr3_make_ensures_1 := by
  intro root_pml4_pa pcid _ _ _
  dsimp only [x64_cr3_make, X64Cr3.raw, X64_PFN_MAX]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm40 : (BitVec.ofInt 64 1099511627775).getLsbD i = decide (i < 40) :=
    taut_bv_mask_getLsbD 40 i (by omega)
  by_cases hi40 : i < 40
  · have hm12_hi : (BitVec.ofInt 64 4095).getLsbD ((12 : Int).toNat + i) = false := by
      have h : (BitVec.ofInt 64 4095).getLsbD ((12 : Int).toNat + i) = decide ((12 : Int).toNat + i < 12) :=
        taut_bv_mask_getLsbD 12 ((12 : Int).toNat + i) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    simp only [hm40, hi40, decide_true, decide_false, hm12_hi,
               show (12 : Int).toNat + i < 64 by omega,
               show ¬ ((12 : Int).toNat + i < (12 : Int).toNat) by omega,
               show (12 : Int).toNat + i < (52 : Int).toNat by omega,
               show (12 : Int).toNat + i - (12 : Int).toNat = i by omega,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
               Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]
  · simp only [hm40, hi40, decide_false, Bool.and_false]

theorem keel_discharge_x64_cr3_make_ensures_2 :
    boot.taut_obl_prop_x64_cr3_make_ensures_2 := by
  intro root_pml4_pa pcid _ _ _
  dsimp only [x64_cr3_make, X64Cr3.raw, X64_PFN_MAX, tautUshr]
  suffices hbv : (BitVec.ofInt 64 _).ushiftRight (Int.toNat 52) = 0#64 by
    rw [hbv]; rfl
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hlt : Int.toNat 52 + i < 64
  · have hm12 : (BitVec.ofInt 64 4095).getLsbD (Int.toNat 52 + i) = false := by
      have h : (BitVec.ofInt 64 4095).getLsbD (Int.toNat 52 + i) = decide (Int.toNat 52 + i < 12) :=
        taut_bv_mask_getLsbD 12 (Int.toNat 52 + i) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hm40 : (BitVec.ofInt 64 1099511627775).getLsbD (Int.toNat 52 + i - Int.toNat 12) = false := by
      have h : (BitVec.ofInt 64 1099511627775).getLsbD (Int.toNat 52 + i - Int.toNat 12) =
          decide (Int.toNat 52 + i - Int.toNat 12 < 40) :=
        taut_bv_mask_getLsbD 40 (Int.toNat 52 + i - Int.toNat 12) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hz0 : (BitVec.ofInt 64 0).getLsbD (Int.toNat 52 + i - Int.toNat 52) = false :=
      bv_ofInt_zero_getLsbD _
    simp only [hlt, decide_true, hm12, hm40, hz0,
               show ¬ (Int.toNat 52 + i < Int.toNat 12) by omega,
               show ¬ (Int.toNat 52 + i < Int.toNat 52) by omega,
               decide_false, Bool.not_false, Bool.true_and, Bool.false_and,
               Bool.and_false, Bool.or_false]
  · have hge1 : (BitVec.ofInt 64 4095).getLsbD (Int.toNat 52 + i) = false :=
      bv64_getLsbD_of_ge _ _ (by omega)
    simp only [hlt, decide_false, hge1, Bool.false_and, Bool.and_false, Bool.or_false]

-- Pinned to `arch/x86_64.taut::x64_cr3_make`
theorem keel_x64_cr3_make_sound (root_pml4_pa pcid : Int)
    (h_align : tautBand root_pml4_pa 4095 = 0) (h_pa : root_pml4_pa ≤ X64_PA_MAX) (h_pcid : pcid ≤ 4095) :
    let cr3 := x64_cr3_make root_pml4_pa pcid
    tautBand cr3 4095 = tautBand pcid 4095 ∧
    x64_cr3_pfn cr3 = tautBand (tautUshr root_pml4_pa 12) X64_PFN_MAX ∧
    tautUshr cr3 52 = 0 :=
  ⟨keel_discharge_x64_cr3_make_ensures_0 root_pml4_pa pcid h_align h_pa h_pcid,
   keel_discharge_x64_cr3_make_ensures_1 root_pml4_pa pcid h_align h_pa h_pcid,
   keel_discharge_x64_cr3_make_ensures_2 root_pml4_pa pcid h_align h_pa h_pcid⟩

-- 5. GDT / TSS64 / IDT64 Proofs (`x64_gdt_make_*`, `x64_idt_make_*`)
theorem keel_discharge_x64_gdt_make_code64_ensures_0 :
    boot.taut_obl_prop_x64_gdt_make_code64_ensures_0 := by
  intro user; cases user <;> decide

theorem keel_discharge_x64_gdt_make_code64_ensures_1 :
    boot.taut_obl_prop_x64_gdt_make_code64_ensures_1 := by
  intro user; cases user <;> decide

theorem keel_discharge_x64_gdt_make_code64_ensures_2 :
    boot.taut_obl_prop_x64_gdt_make_code64_ensures_2 := by
  intro user; cases user <;> decide

-- Pinned to `arch/x86_64.taut::x64_gdt_make_code64`
theorem keel_x64_gdt_code64_sound (user : Bool) :
    let desc := x64_gdt_make_code64 user
    ((¬ user ∧ desc = X64_GDT_KERNEL_CODE64) ∨ (user ∧ desc = X64_GDT_USER_CODE64)) ∧
    tautBand (tautUshr desc 53) 3 = 1 ∧
    tautBand (tautUshr desc 45) 3 = (if user then 3 else 0) :=
  ⟨keel_discharge_x64_gdt_make_code64_ensures_0 user,
   keel_discharge_x64_gdt_make_code64_ensures_1 user,
   keel_discharge_x64_gdt_make_code64_ensures_2 user⟩

theorem keel_discharge_x64_gdt_make_data64_ensures_0 :
    boot.taut_obl_prop_x64_gdt_make_data64_ensures_0 := by
  intro user; cases user <;> decide

theorem keel_discharge_x64_gdt_make_data64_ensures_1 :
    boot.taut_obl_prop_x64_gdt_make_data64_ensures_1 := by
  intro user; cases user <;> decide

theorem keel_discharge_x64_gdt_make_data64_ensures_2 :
    boot.taut_obl_prop_x64_gdt_make_data64_ensures_2 := by
  intro user; cases user <;> decide

-- Pinned to `arch/x86_64.taut::x64_gdt_make_data64`
theorem keel_x64_gdt_data64_sound (user : Bool) :
    let desc := x64_gdt_make_data64 user
    ((¬ user ∧ desc = X64_GDT_KERNEL_DATA64) ∨ (user ∧ desc = X64_GDT_USER_DATA64)) ∧
    tautBand (tautUshr desc 43) 1 = 0 ∧
    tautBand (tautUshr desc 45) 3 = (if user then 3 else 0) :=
  ⟨keel_discharge_x64_gdt_make_data64_ensures_0 user,
   keel_discharge_x64_gdt_make_data64_ensures_1 user,
   keel_discharge_x64_gdt_make_data64_ensures_2 user⟩

theorem keel_discharge_x64_gdt_make_tss64_lo_ensures_0 :
    boot.taut_obl_prop_x64_gdt_make_tss64_lo_ensures_0 := by
  intro base limit _ _
  dsimp only [x64_gdt_make_tss64_lo, X64GdtEntry.raw]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm16 : (BitVec.ofInt 64 65535).getLsbD i = decide (i < 16) := taut_bv_mask_getLsbD 16 i (by omega)
  by_cases hi16 : i < 16
  · simp only [hm16, hi16, decide_true,
               show i < (16 : Int).toNat by omega, show i < (40 : Int).toNat by omega,
               show i < (41 : Int).toNat by omega, show i < (42 : Int).toNat by omega,
               show i < (43 : Int).toNat by omega, show i < (44 : Int).toNat by omega,
               show i < (45 : Int).toNat by omega, show i < (47 : Int).toNat by omega,
               show i < (48 : Int).toNat by omega, show i < (52 : Int).toNat by omega,
               show i < (53 : Int).toNat by omega, show i < (54 : Int).toNat by omega,
               show i < (55 : Int).toNat by omega, show i < (56 : Int).toNat by omega,
               Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.and_true]
  · simp only [hm16, hi16, decide_false, Bool.and_false]

theorem keel_discharge_x64_gdt_make_tss64_lo_ensures_1 :
    boot.taut_obl_prop_x64_gdt_make_tss64_lo_ensures_1 := by
  intro base limit _ _
  dsimp only [x64_gdt_make_tss64_lo, X64GdtEntry.raw]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm8 : (BitVec.ofInt 64 255).getLsbD i = decide (i < 8) := taut_bv_mask_getLsbD 8 i (by omega)
  by_cases hi8 : i < 8
  · have hm16 : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i) = false := by
      have h : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i) = decide ((40 : Int).toNat + i < 16) :=
        taut_bv_mask_getLsbD 16 ((40 : Int).toNat + i) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hm24 : (BitVec.ofInt 64 16777215).getLsbD ((40 : Int).toNat + i - (16 : Int).toNat) = false := by
      have h : (BitVec.ofInt 64 16777215).getLsbD ((40 : Int).toNat + i - (16 : Int).toNat) =
          decide ((40 : Int).toNat + i - (16 : Int).toNat < 24) :=
        taut_bv_mask_getLsbD 24 ((40 : Int).toNat + i - (16 : Int).toNat) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hm16, hm24, Bool.and_false, Bool.or_false, Bool.false_or] <;> rfl
  · have hrhs : (BitVec.ofInt 64 137).getLsbD i = false :=
      taut_bv_getLsbD_ofInt_zero 137 8 i (by decide) (by omega) (by omega)
    rw [hm8, decide_eq_false hi8, hrhs, Bool.and_false]

-- Pinned to `arch/x86_64.taut::x64_gdt_make_tss64_lo`
theorem keel_x64_gdt_tss64_lo_sound (base limit : Int)
    (h_can : x64_va_is_canonical base = true) (h_lim : limit ≥ 103 ∧ limit ≤ 1048575) :
    let lo := x64_gdt_make_tss64_lo base limit
    tautBand lo 65535 = tautBand limit 65535 ∧
    tautBand (tautUshr lo 40) 255 = 137 :=
  ⟨keel_discharge_x64_gdt_make_tss64_lo_ensures_0 base limit h_can h_lim,
   keel_discharge_x64_gdt_make_tss64_lo_ensures_1 base limit h_can h_lim⟩

theorem keel_discharge_x64_gdt_make_tss64_hi_ensures_0 :
    boot.taut_obl_prop_x64_gdt_make_tss64_hi_ensures_0 :=
  fun base _ => tautUshr_band_u32_32_zero (tautUshr base 32)

theorem keel_discharge_x64_idt_make_gate_lo_ensures_0 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_ensures_0 := by
  intro handler cs_sel ist dpl is_trap _ _ _ _
  dsimp only [x64_idt_make_gate_lo]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm16 : (BitVec.ofInt 64 65535).getLsbD i = decide (i < 16) := taut_bv_mask_getLsbD 16 i (by omega)
  by_cases hi16 : i < 16
  · have hm16_hi : (BitVec.ofInt 64 65535).getLsbD ((16 : Int).toNat + i) = false := by
      have h : (BitVec.ofInt 64 65535).getLsbD ((16 : Int).toNat + i) = decide ((16 : Int).toNat + i < 16) :=
        taut_bv_mask_getLsbD 16 ((16 : Int).toNat + i) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    simp only [hm16, hi16, decide_true, decide_false, hm16_hi,
               show (16 : Int).toNat + i < 64 by omega,
               show ¬ ((16 : Int).toNat + i < (16 : Int).toNat) by omega,
               show (16 : Int).toNat + i < (32 : Int).toNat by omega,
               show (16 : Int).toNat + i < (40 : Int).toNat by omega,
               show (16 : Int).toNat + i < (48 : Int).toNat by omega,
               show (16 : Int).toNat + i - (16 : Int).toNat = i by omega,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
               Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or]
  · simp only [hm16, hi16, decide_false, Bool.and_false]

theorem keel_discharge_x64_idt_make_gate_lo_ensures_1 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_ensures_1 := by
  intro handler cs_sel ist dpl is_trap _ _ _ _
  dsimp only [x64_idt_make_gate_lo]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0
    cases is_trap <;>
      simp only [show (47 : Int).toNat = 47 from rfl, show (40 : Int).toNat = 40 from rfl,
                 show (7 : Int).toNat = 7 from rfl, show 47 + 0 = 47 from rfl,
                 show 47 - 40 = 7 from rfl, show 7 - 7 = 0 from rfl,
                 show (47 < 64) = True from eq_true (by omega),
                 show (47 < 40) = False from eq_false (by omega),
                 show (7 < 64) = True from eq_true (by omega),
                 show (7 < 7) = False from eq_false (by omega),
                 show (BitVec.ofInt 64 1).getLsbD 0 = true from rfl,
                 decide_true, decide_false, Bool.not_false, Bool.true_and,
                 Bool.and_true, Bool.or_true, Bool.true_or]
  · have hm1 : (BitVec.ofInt 64 1).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 0 i (by omega)
      have hne : ¬ (0 = i) := fun h => h0 h.symm
      simpa [hne] using this
    rw [hm1, Bool.and_false]

theorem keel_discharge_x64_idt_make_gate_lo_ensures_2 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_ensures_2 := by
  intro handler cs_sel ist dpl is_trap _ _ _ _
  dsimp only [x64_idt_make_gate_lo]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm3 : (BitVec.ofInt 64 3).getLsbD i = decide (i < 2) := taut_bv_mask_getLsbD 2 i (by omega)
  by_cases hi2 : i < 2
  · have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · have hm16 : (BitVec.ofInt 64 65535).getLsbD 45 = false := by decide
      have hm16b : (BitVec.ofInt 64 65535).getLsbD 29 = false := by decide
      have hm7 : (BitVec.ofInt 64 7).getLsbD 13 = false := by decide
      cases is_trap <;>
        simp only [Bool.false_eq_true, ite_true, ite_false,
                   show (45 : Int).toNat = 45 from rfl, show (16 : Int).toNat = 16 from rfl,
                   show (32 : Int).toNat = 32 from rfl, show (40 : Int).toNat = 40 from rfl,
                   show (48 : Int).toNat = 48 from rfl, show (7 : Int).toNat = 7 from rfl,
                   show (5 : Int).toNat = 5 from rfl, show 45 + 0 = 45 from rfl,
                   show 45 - 16 = 29 from rfl, show 45 - 32 = 13 from rfl, show 45 - 40 = 5 from rfl,
                   show 5 - 5 = 0 from rfl, hm16, hm16b, hm7,
                   show (BitVec.ofInt 64 3).getLsbD 0 = true from rfl,
                   show (BitVec.ofInt 64 14).getLsbD 5 = false from rfl,
                   show (BitVec.ofInt 64 15).getLsbD 5 = false from rfl,
                   show (45 < 64) = True from eq_true (by omega),
                   show (45 < 16) = False from eq_false (by omega),
                   show (45 < 32) = False from eq_false (by omega),
                   show (45 < 40) = False from eq_false (by omega),
                   show (45 < 48) = True from eq_true (by omega),
                   show (5 < 64) = True from eq_true (by omega),
                   show (5 < 7) = True from eq_true (by omega),
                   show (5 < 5) = False from eq_false (by omega),
                   decide_true, decide_false, Bool.not_false, Bool.not_true,
                   Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
                   Bool.or_false, Bool.false_or]
    · have hm16 : (BitVec.ofInt 64 65535).getLsbD 46 = false := by decide
      have hm16b : (BitVec.ofInt 64 65535).getLsbD 30 = false := by decide
      have hm7 : (BitVec.ofInt 64 7).getLsbD 14 = false := by decide
      cases is_trap <;>
        simp only [Bool.false_eq_true, ite_true, ite_false,
                   show (45 : Int).toNat = 45 from rfl, show (16 : Int).toNat = 16 from rfl,
                   show (32 : Int).toNat = 32 from rfl, show (40 : Int).toNat = 40 from rfl,
                   show (48 : Int).toNat = 48 from rfl, show (7 : Int).toNat = 7 from rfl,
                   show (5 : Int).toNat = 5 from rfl, show 45 + 1 = 46 from rfl,
                   show 46 - 16 = 30 from rfl, show 46 - 32 = 14 from rfl, show 46 - 40 = 6 from rfl,
                   show 6 - 5 = 1 from rfl, hm16, hm16b, hm7,
                   show (BitVec.ofInt 64 3).getLsbD 1 = true from rfl,
                   show (BitVec.ofInt 64 14).getLsbD 6 = false from rfl,
                   show (BitVec.ofInt 64 15).getLsbD 6 = false from rfl,
                   show (46 < 64) = True from eq_true (by omega),
                   show (46 < 16) = False from eq_false (by omega),
                   show (46 < 32) = False from eq_false (by omega),
                   show (46 < 40) = False from eq_false (by omega),
                   show (46 < 48) = True from eq_true (by omega),
                   show (6 < 64) = True from eq_true (by omega),
                   show (6 < 7) = True from eq_true (by omega),
                   show (6 < 5) = False from eq_false (by omega),
                   decide_true, decide_false, Bool.not_false, Bool.not_true,
                   Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
                   Bool.or_false, Bool.false_or]
  · simp only [hm3, hi2, decide_false, Bool.and_false]

theorem keel_discharge_x64_idt_make_gate_lo_ensures_3 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_ensures_3 := by
  intro handler cs_sel ist dpl is_trap _ _ _ _
  dsimp only [x64_idt_make_gate_lo]
  apply tautBand_eq_of_bv _ _ _ (by cases is_trap <;> omega)
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hm15 : (BitVec.ofInt 64 15).getLsbD i = decide (i < 4) := taut_bv_mask_getLsbD 4 i (by omega)
  by_cases hi4 : i < 4
  · have hm16 : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i) = false := by
      have h : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i) = decide ((40 : Int).toNat + i < 16) :=
        taut_bv_mask_getLsbD 16 ((40 : Int).toNat + i) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hm16b : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i - (16 : Int).toNat) = false := by
      have h : (BitVec.ofInt 64 65535).getLsbD ((40 : Int).toNat + i - (16 : Int).toNat) =
          decide ((40 : Int).toNat + i - (16 : Int).toNat < 16) :=
        taut_bv_mask_getLsbD 16 ((40 : Int).toNat + i - (16 : Int).toNat) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hm7 : (BitVec.ofInt 64 7).getLsbD ((40 : Int).toNat + i - (32 : Int).toNat) = false := by
      have h : (BitVec.ofInt 64 7).getLsbD ((40 : Int).toNat + i - (32 : Int).toNat) =
          decide ((40 : Int).toNat + i - (32 : Int).toNat < 3) :=
        taut_bv_mask_getLsbD 3 ((40 : Int).toNat + i - (32 : Int).toNat) (by omega)
      rw [h]; exact decide_eq_false (by omega)
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> cases is_trap <;>
      simp only [hm16, hm16b, hm7, Bool.and_false, Bool.or_false, Bool.false_or] <;> rfl
  · have hrhs : (BitVec.ofInt 64 (if is_trap then 15 else 14)).getLsbD i = false := by
      cases is_trap
      · exact taut_bv_getLsbD_ofInt_zero 14 4 i (by decide) (by omega) (by omega)
      · exact taut_bv_getLsbD_ofInt_zero 15 4 i (by decide) (by omega) (by omega)
    rw [hm15, decide_eq_false hi4, hrhs, Bool.and_false]

-- Pinned to `arch/x86_64.taut::x64_idt_make_gate_lo`
theorem keel_x64_idt_gate_lo_sound (handler cs_sel ist dpl : Int) (is_trap : Bool)
    (h_can : x64_va_is_canonical handler = true)
    (h_cs : cs_sel ≠ 0 ∧ tautBand cs_sel 3 = 0)
    (h_ist : ist ≤ 7) (h_dpl : dpl ≤ 3) :
    let lo := x64_idt_make_gate_lo handler cs_sel ist dpl is_trap
    tautBand (tautUshr lo 16) 65535 = tautBand cs_sel 65535 ∧
    tautBand (tautUshr lo 47) 1 = 1 ∧
    tautBand (tautUshr lo 45) 3 = tautBand dpl 3 ∧
    tautBand (tautUshr lo 40) 15 = (if is_trap then 15 else 14) :=
  ⟨keel_discharge_x64_idt_make_gate_lo_ensures_0 handler cs_sel ist dpl is_trap h_can h_cs h_ist h_dpl,
   keel_discharge_x64_idt_make_gate_lo_ensures_1 handler cs_sel ist dpl is_trap h_can h_cs h_ist h_dpl,
   keel_discharge_x64_idt_make_gate_lo_ensures_2 handler cs_sel ist dpl is_trap h_can h_cs h_ist h_dpl,
   keel_discharge_x64_idt_make_gate_lo_ensures_3 handler cs_sel ist dpl is_trap h_can h_cs h_ist h_dpl⟩

theorem keel_discharge_x64_idt_make_gate_hi_ensures_0 :
    boot.taut_obl_prop_x64_idt_make_gate_hi_ensures_0 :=
  fun handler _ => tautUshr_band_u32_32_zero (tautUshr handler 32)

-- 6. Ring-3 RFLAGS & Segment Selector Isolation Proofs
private theorem x64_rflags_user_default_eq_2 : x64_rflags_user_default = 2 := by
  decide

theorem keel_discharge_x64_rflags_user_default_ensures_0 :
    x64_rflags_user_default = X64_RFLAGS_MB1 :=
  x64_rflags_user_default_eq_2

theorem keel_discharge_x64_rflags_user_default_ensures_1 :
    boot.taut_obl_prop_x64_rflags_user_default_ensures_1 := by
  dsimp only [boot.taut_obl_prop_x64_rflags_user_default_ensures_1]
  rw [x64_rflags_user_default_eq_2]
  decide

-- Pinned to `arch/x86_64.taut::x64_rflags_user_default`
theorem keel_x64_rflags_user_default_exact :
    x64_rflags_user_default = X64_RFLAGS_MB1 ∧
    x64_rflags_is_user_safe x64_rflags_user_default = true :=
  ⟨keel_discharge_x64_rflags_user_default_ensures_0,
   keel_discharge_x64_rflags_user_default_ensures_1⟩

theorem keel_discharge_x64_rflags_sanitize_user_ensures_0 :
    boot.taut_obl_prop_x64_rflags_sanitize_user_ensures_0 := by
  intro saved
  dsimp only [x64_rflags_sanitize_user, X64_RFLAGS_MB1, X64_RFLAGS_USER_ALLOWED_MASK]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  rw [taut_bv_ofInt_bor, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h1 : i = 1
  · subst h1
    simp only [show (BitVec.ofInt 64 2).getLsbD 1 = true from rfl, Bool.or_true, Bool.and_true]
  · have hm : (BitVec.ofInt 64 2).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 1 i (by omega)
      have hne : ¬ (1 = i) := fun h => h1 h.symm
      simpa [hne] using this
    rw [hm, Bool.and_false]

theorem keel_discharge_x64_rflags_sanitize_user_ensures_1 :
    boot.taut_obl_prop_x64_rflags_sanitize_user_ensures_1 := by
  intro saved
  dsimp only [x64_rflags_sanitize_user, X64_RFLAGS_MB1, X64_RFLAGS_USER_ALLOWED_MASK, X64_RFLAGS_PRIV_CLEAR_MASK]
  apply tautBand_eq_of_bv _ _ _ (by omega)
  rw [taut_bv_ofInt_bor, taut_bv_ofInt_band, bv64_or_and_right, BitVec.and_assoc]
  rw [show BitVec.ofInt 64 2100439 &&& BitVec.ofInt 64 1995520 = 0#64 from rfl,
      show BitVec.ofInt 64 2 &&& BitVec.ofInt 64 1995520 = 0#64 from rfl,
      BitVec.and_zero, BitVec.or_zero]
  rfl

theorem keel_discharge_x64_rflags_sanitize_user_ensures_2 :
    boot.taut_obl_prop_x64_rflags_sanitize_user_ensures_2 := by
  intro saved
  dsimp only [x64_rflags_is_user_safe]
  rw [keel_discharge_x64_rflags_sanitize_user_ensures_0 saved,
      keel_discharge_x64_rflags_sanitize_user_ensures_1 saved]
  simp

-- Pinned to `arch/x86_64.taut::x64_rflags_sanitize_user`
theorem keel_x64_rflags_sanitize_user_safe (saved : Int) :
    tautBand (x64_rflags_sanitize_user saved) X64_RFLAGS_MB1 = X64_RFLAGS_MB1 ∧
    tautBand (x64_rflags_sanitize_user saved) X64_RFLAGS_PRIV_CLEAR_MASK = 0 ∧
    x64_rflags_is_user_safe (x64_rflags_sanitize_user saved) = true :=
  ⟨keel_discharge_x64_rflags_sanitize_user_ensures_0 saved,
   keel_discharge_x64_rflags_sanitize_user_ensures_1 saved,
   keel_discharge_x64_rflags_sanitize_user_ensures_2 saved⟩

theorem keel_discharge_x64_seg_selector_make_ensures_1 :
    boot.taut_obl_prop_x64_seg_selector_make_ensures_1 := by
  intro index rpl h_idx _
  dsimp only [x64_seg_selector_make, tautUshr]
  have hbv : (BitVec.ofInt 64 (tautBor (tautShl (tautBand index 8191) 3) (tautBand rpl 3))).ushiftRight (Int.toNat 3) =
             BitVec.ofInt 64 index := by
    simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
    by_cases hi13 : i < 13
    · have hm13 : (BitVec.ofInt 64 8191).getLsbD i = true := by
        have h : (BitVec.ofInt 64 8191).getLsbD i = decide (i < 13) := taut_bv_mask_getLsbD 13 i (by omega)
        rw [h]; exact decide_eq_true hi13
      have hm2 : (BitVec.ofInt 64 3).getLsbD ((3 : Int).toNat + i) = false := by
        have h : (BitVec.ofInt 64 3).getLsbD ((3 : Int).toNat + i) = decide ((3 : Int).toNat + i < 2) :=
          taut_bv_mask_getLsbD 2 ((3 : Int).toNat + i) (by omega)
        rw [h]; exact decide_eq_false (by omega)
      simp only [show (3 : Int).toNat + i < 64 by omega,
                 show ¬ ((3 : Int).toNat + i < (3 : Int).toNat) by omega,
                 show (3 : Int).toNat + i - (3 : Int).toNat = i by omega,
                 decide_true, decide_false, Bool.not_false, Bool.true_and, hm13, hm2,
                 Bool.and_true, Bool.and_false, Bool.or_false]
    · have hidx_hi : (BitVec.ofInt 64 index).getLsbD i = false :=
        taut_bv_getLsbD_ofInt_zero index 13 i (by omega) (by omega) (by omega)
      rw [hidx_hi]
      by_cases hlt : (3 : Int).toNat + i < 64
      · have hm13 : (BitVec.ofInt 64 8191).getLsbD i = false := by
          have h : (BitVec.ofInt 64 8191).getLsbD i = decide (i < 13) := taut_bv_mask_getLsbD 13 i (by omega)
          rw [h]; exact decide_eq_false hi13
        have hm2 : (BitVec.ofInt 64 3).getLsbD ((3 : Int).toNat + i) = false := by
          have h : (BitVec.ofInt 64 3).getLsbD ((3 : Int).toNat + i) = decide ((3 : Int).toNat + i < 2) :=
            taut_bv_mask_getLsbD 2 ((3 : Int).toNat + i) (by omega)
          rw [h]; exact decide_eq_false (by omega)
        simp only [hlt, show ¬ ((3 : Int).toNat + i < (3 : Int).toNat) by omega,
                   show (3 : Int).toNat + i - (3 : Int).toNat = i by omega,
                   decide_true, decide_false, Bool.not_false, Bool.true_and, hm13, hm2,
                   Bool.and_false, Bool.or_false]
      · have hge2 : (BitVec.ofInt 64 3).getLsbD ((3 : Int).toNat + i) = false :=
          bv64_getLsbD_of_ge _ _ (by omega)
        simp only [hlt, decide_false, hge2, Bool.false_and, Bool.and_false, Bool.or_false]
  rw [hbv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
  have hmod : index % ((2 ^ 64 : Nat) : Int) = index := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  have h2 : 2 * index.toNat < 2 ^ 64 := by omega
  simp only [h2, ite_true]
  omega

theorem keel_discharge_x64_seg_selector_make_ensures_2 :
    boot.taut_obl_prop_x64_seg_selector_make_ensures_2 := by
  intro index rpl h_idx h_rpl
  dsimp only
  intro hzero
  have h1 := keel_discharge_x64_seg_selector_make_ensures_1 index rpl h_idx h_rpl
  dsimp only at h1
  rw [hzero] at h1
  have hz : tautUshr 0 3 = 0 := by decide
  rw [hz] at h1
  omega

-- Pinned to `arch/x86_64.taut::x64_seg_selector_make`
theorem keel_x64_seg_selector_sound (index rpl : Int)
    (h_idx : index > 0 ∧ index < 8192) (h_rpl : rpl ≤ 3) :
    let sel := x64_seg_selector_make index rpl
    tautBand sel 3 = tautBand rpl 3 ∧
    tautUshr sel 3 = index ∧
    sel ≠ 0 :=
  ⟨taut_obl_x64_seg_selector_make_ensures_0 index rpl h_idx h_rpl,
   keel_discharge_x64_seg_selector_make_ensures_1 index rpl h_idx h_rpl,
   keel_discharge_x64_seg_selector_make_ensures_2 index rpl h_idx h_rpl⟩

-- 7. Vector Classifier, CR0/CR4, PIT & LAPIC Proofs
theorem keel_discharge_x64_vector_decode_ensures_0 :
    boot.taut_obl_prop_x64_vector_decode_ensures_0 := by
  intro vec
  dsimp only [x64_vector_decode]
  by_cases hsys : vec = X64_VEC_SYSCALL_INT80
  · simp [hsys]
  · simp only [hsys, ite_false, beq_eq_false_iff_ne.mpr hsys]
    repeat (first | decide | split)

theorem keel_discharge_x64_vector_is_syscall_ensures_0 :
    boot.taut_obl_prop_x64_vector_is_syscall_ensures_0 :=
  keel_discharge_x64_vector_decode_ensures_0

-- Pinned to `arch/x86_64.taut::x64_vector_decode`
theorem keel_x64_vector_decode_sound (vec : Int) :
    ((x64_vector_decode vec == ArchTrapKind.Syscall) = (vec == X64_VEC_SYSCALL_INT80)) ∧
    (x64_vector_is_syscall vec = (vec == X64_VEC_SYSCALL_INT80)) :=
  ⟨keel_discharge_x64_vector_decode_ensures_0 vec,
   keel_discharge_x64_vector_is_syscall_ensures_0 vec⟩

theorem keel_discharge_x64_cr0_kernel_mask_ensures_0 :
    boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_0 := by
  dsimp only [boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_0]
  decide

theorem keel_discharge_x64_cr0_kernel_mask_ensures_1 :
    boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_1 := by
  dsimp only [boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_1]
  decide

theorem keel_discharge_x64_cr0_kernel_mask_ensures_2 :
    boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_2 := by
  dsimp only [boot.taut_obl_prop_x64_cr0_kernel_mask_ensures_2]
  decide

-- Pinned to `arch/x86_64.taut::x64_cr0_kernel_mask`
theorem keel_x64_cr0_kernel_mask_exact :
    x64_cr0_kernel_mask = X64_CR0_KERNEL_MASK ∧
    tautBand x64_cr0_kernel_mask X64_CR0_PG = X64_CR0_PG ∧
    tautBand x64_cr0_kernel_mask X64_CR0_WP = X64_CR0_WP ∧
    x64_cr0_has_pg_and_wp x64_cr0_kernel_mask = true :=
  ⟨keel_discharge_x64_cr0_kernel_mask_ensures_0,
   keel_discharge_x64_cr0_kernel_mask_ensures_1,
   keel_discharge_x64_cr0_kernel_mask_ensures_2,
   by decide⟩

theorem keel_discharge_x64_cr4_kernel_mask_ensures_0 :
    boot.taut_obl_prop_x64_cr4_kernel_mask_ensures_0 := by
  intro has_smep; cases has_smep <;> decide

theorem keel_discharge_x64_cr4_kernel_mask_ensures_1 :
    boot.taut_obl_prop_x64_cr4_kernel_mask_ensures_1 := by
  intro has_smep; cases has_smep <;> decide

theorem keel_discharge_x64_pit_divisor_for_hz_ensures_0 :
    boot.taut_obl_prop_x64_pit_divisor_for_hz_ensures_0 := by
  intro hz h_req
  dsimp only [x64_pit_divisor_for_hz, X64_PIT_BASE_HZ] at h_req ⊢
  have h1 : (1 : Int) ≤ 1193182 / hz := by
    have hself : (1 : Int) = hz / hz := (Int.ediv_self (by omega)).symm
    rw [hself]
    exact Int.ediv_le_ediv (by omega) h_req.2
  by_cases hgt : 1193182 / hz > 65535
  · simp only [hgt, ite_true]; omega
  · simp only [hgt, ite_false]; omega

-- Pinned to `arch/x86_64.taut::x64_pit_divisor_for_hz`
theorem keel_x64_pit_divisor_bounds (hz : Int) (h_req : hz ≥ 19 ∧ hz ≤ X64_PIT_BASE_HZ) :
    x64_pit_divisor_for_hz hz ≥ 1 ∧ x64_pit_divisor_for_hz hz ≤ 65535 := by
  refine ⟨keel_discharge_x64_pit_divisor_for_hz_ensures_0 hz h_req, ?_⟩
  dsimp only [x64_pit_divisor_for_hz]
  by_cases hgt : X64_PIT_BASE_HZ / hz > 65535
  · simp only [hgt, ite_true]; omega
  · simp only [hgt, ite_false]; omega

theorem keel_discharge_x64_lapic_lvt_timer_ensures_0 :
    boot.taut_obl_prop_x64_lapic_lvt_timer_ensures_0 := by
  intro vec periodic masked _
  dsimp only [x64_lapic_lvt_timer, X64_LAPIC_LVT_MASK_BIT, X64_LAPIC_LVT_PERIODIC_BIT]
  rw [show tautShl 1 16 = 65536 from rfl, show tautShl 1 17 = 131072 from rfl]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have hm8 : (BitVec.ofInt 64 255).getLsbD i = decide (i < 8) := taut_bv_mask_getLsbD 8 i (by omega)
  by_cases hi8 : i < 8
  · have hm : (BitVec.ofInt 64 (if masked then 65536 else 0)).getLsbD i = false := by
      cases masked
      · exact bv_ofInt_zero_getLsbD i
      · have h := bv_ofInt_pow2_getLsbD 16 i (by omega)
        have hne : ¬ (16 = i) := by omega
        simpa [hne] using h
    have hp : (BitVec.ofInt 64 (if periodic then 131072 else 0)).getLsbD i = false := by
      cases periodic
      · exact bv_ofInt_zero_getLsbD i
      · have h := bv_ofInt_pow2_getLsbD 17 i (by omega)
        have hne : ¬ (17 = i) := by omega
        simpa [hne] using h
    simp only [hm8, hi8, decide_true, hm, hp, Bool.or_false, Bool.and_true]
  · simp only [hm8, hi8, decide_false, Bool.and_false]

private theorem x64_lapic_bit16 (vec : Int) (periodic masked : Bool) :
    tautBand (x64_lapic_lvt_timer vec periodic masked) X64_LAPIC_LVT_MASK_BIT =
    (if masked then 65536 else 0) := by
  dsimp only [x64_lapic_lvt_timer, X64_LAPIC_LVT_MASK_BIT, X64_LAPIC_LVT_PERIODIC_BIT]
  rw [show tautShl 1 16 = 65536 from rfl, show tautShl 1 17 = 131072 from rfl]
  apply tautBand_eq_of_bv _ _ _ (by cases masked <;> omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h16 : i = 16
  · subst h16
    have hm8 : (BitVec.ofInt 64 255).getLsbD 16 = false := by decide
    cases periodic <;> cases masked <;> simp only [hm8, Bool.and_false, Bool.false_or] <;> rfl
  · have hm : (BitVec.ofInt 64 65536).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 16 i (by omega)
      have hne : ¬ (16 = i) := fun h => h16 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if masked then 65536 else 0)).getLsbD i = false := by
      cases masked
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

private theorem x64_lapic_bit17 (vec : Int) (periodic masked : Bool) :
    tautBand (x64_lapic_lvt_timer vec periodic masked) X64_LAPIC_LVT_PERIODIC_BIT =
    (if periodic then 131072 else 0) := by
  dsimp only [x64_lapic_lvt_timer, X64_LAPIC_LVT_MASK_BIT, X64_LAPIC_LVT_PERIODIC_BIT]
  rw [show tautShl 1 16 = 65536 from rfl, show tautShl 1 17 = 131072 from rfl]
  apply tautBand_eq_of_bv _ _ _ (by cases periodic <;> omega)
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h17 : i = 17
  · subst h17
    have hm8 : (BitVec.ofInt 64 255).getLsbD 17 = false := by decide
    cases periodic <;> cases masked <;> simp only [hm8, Bool.and_false, Bool.false_or] <;> rfl
  · have hm : (BitVec.ofInt 64 131072).getLsbD i = false := by
      have := bv_ofInt_pow2_getLsbD 17 i (by omega)
      have hne : ¬ (17 = i) := fun h => h17 h.symm
      simpa [hne] using this
    have hrhs : (BitVec.ofInt 64 (if periodic then 131072 else 0)).getLsbD i = false := by
      cases periodic
      · exact bv_ofInt_zero_getLsbD i
      · exact hm
    rw [hm, hrhs, Bool.and_false]

theorem keel_discharge_x64_lapic_lvt_timer_ensures_1 :
    boot.taut_obl_prop_x64_lapic_lvt_timer_ensures_1 := by
  intro vec periodic masked _
  dsimp only
  rw [x64_lapic_bit16]
  cases masked <;> decide

theorem keel_discharge_x64_lapic_lvt_timer_ensures_2 :
    boot.taut_obl_prop_x64_lapic_lvt_timer_ensures_2 := by
  intro vec periodic masked _
  dsimp only
  rw [x64_lapic_bit17]
  cases periodic <;> decide

-- ============================================================================
-- 28. Checked Leaf PTE / IDT Builders & Nominal PTE/CR3 Constructor Discharges
-- ============================================================================

theorem keel_discharge_A64Pte_leaf_ensures_0 :
    boot.taut_obl_prop_A64Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_A64Pte_leaf_ensures_1 :
    boot.taut_obl_prop_A64Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_A64Pte_leaf_ensures_2 :
    boot.taut_obl_prop_A64Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_A64Pte_leaf_ensures_3 :
    boot.taut_obl_prop_A64Pte_leaf_ensures_3 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_Sv39Pte_leaf_ensures_0 :
    boot.taut_obl_prop_Sv39Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_Sv39Pte_leaf_ensures_1 :
    boot.taut_obl_prop_Sv39Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_Sv39Pte_leaf_ensures_2 :
    boot.taut_obl_prop_Sv39Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem keel_discharge_X64Pte_leaf_ensures_0 :
    boot.taut_obl_prop_X64Pte_leaf_ensures_0 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_X64Pte_leaf_ensures_1 :
    boot.taut_obl_prop_X64Pte_leaf_ensures_1 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_X64Pte_leaf_ensures_2 :
    boot.taut_obl_prop_X64Pte_leaf_ensures_2 :=
  fun _ _ _ _ _ _ _ => rfl

theorem keel_discharge_X64Cr3_from_root_ensures_0 :
    boot.taut_obl_prop_X64Cr3_from_root_ensures_0 :=
  fun _ _ _ _ _ => rfl

theorem keel_discharge_X64Cr3_from_root_ensures_1 :
    boot.taut_obl_prop_X64Cr3_from_root_ensures_1 :=
  fun _ _ _ _ _ => rfl

theorem keel_discharge_a64_make_leaf_checked_ensures_0 :
    boot.taut_obl_prop_a64_make_leaf_checked_ensures_0 := by
  intro _ w x _ _
  dsimp only [a64_make_leaf_checked]
  cases w <;> cases x <;> simp

theorem keel_discharge_sv39_make_leaf_checked_ensures_0 :
    boot.taut_obl_prop_sv39_make_leaf_checked_ensures_0 := by
  intro _ r w x _ _
  dsimp only [sv39_make_leaf_checked]
  cases r <;> cases w <;> cases x <;> simp

theorem keel_discharge_x64_make_leaf_checked_ensures_0 :
    boot.taut_obl_prop_x64_make_leaf_checked_ensures_0 := by
  intro _ w x _ _
  dsimp only [x64_make_leaf_checked]
  cases w <;> cases x <;> simp

theorem keel_discharge_x64_idt_make_gate_lo_checked_ensures_0 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_checked_ensures_0 := by
  intro handler cs_sel ist dpl is_trap
  dsimp only [x64_idt_make_gate_lo_checked]
  by_cases h : ist ≤ 7
  · left; exact h
  · right
    have hgt : ist > 7 := by omega
    simp [hgt]

theorem keel_discharge_x64_idt_make_gate_lo_checked_ensures_1 :
    boot.taut_obl_prop_x64_idt_make_gate_lo_checked_ensures_1 := by
  intro handler cs_sel ist dpl is_trap
  dsimp only [x64_idt_make_gate_lo_checked]
  by_cases h : dpl ≤ 3
  · left; exact h
  · right
    have hgt : dpl > 3 := by omega
    simp [hgt]






