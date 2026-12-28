-- Keel Microkernel — Capability Table, IPC Grant/Revoke, Priority/Epoch Scheduler Fairness
-- & `ElfAddr` (`UInt64`) Load-Segment / BSS Zero-Fill Formal Safety Proofs
-- Standalone Lean 4.36.0 (0 Mathlib, 0 sorry, 0 admit, 0 custom axioms).
--
-- Machine-checks ALL production kernels in `kernel/isolation.taut` & newly pinned `core/cap.taut`:
--   1. Exact-type discharges for `cap_ipc_grant_rights` + 6 newly pinned `core/cap.taut` theorems
--      + 6-bit Boolean capability rights attenuation lattice (`derive(c, mask) ⊆ c`)
--   2. Zero-privilege escalation across IPC capability grant, multi-hop grant chains, monotonic
--      generation-tagged revocation, cross-endpoint reply non-interference & dead-task isolation
--   3. Priority/epoch aging scheduler fairness, exact bounded starvation (`<= 256` epochs),
--      strict ordering properties, round-robin `k`-step reachability (`< count <= 16`), & MCS trace bounds
--   4. `ElfAddr` (`UInt64`) load-segment non-overlap, W^X alignment, BSS zero-fill range containment
--      (zero initialized-file corruption & zero segment overflow), OOP equivalence & negative controls

import TautSpecDefsCommon
import TautSpecDefs
import KeelMetatheory
import KeelX86_64Parity

set_option linter.unusedVariables false

open boot

-- ============================================================================
-- Local BitVec Helpers (Pure Lean 4 Core Kernel, 0 Mathlib)
-- ============================================================================

private theorem iso_bv_ofInt_not (x : Int) :
    BitVec.ofInt 64 (-x - 1) = ~~~(BitVec.ofInt 64 x) := by
  have h1 : BitVec.ofInt 64 (-x - 1) = -BitVec.ofInt 64 x - 1#64 := by
    rw [show (-x - 1 : Int) = -(x + 1) by omega]
    rw [BitVec.ofInt_neg, BitVec.ofInt_add]
    bv_omega
  rw [h1]
  bv_omega

private theorem iso_band_zero_iff (a b : Int) :
    tautBand a b = 0 ↔ (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = 0#64) := by
  dsimp only [tautBand]
  constructor
  · intro h
    have := congrArg (BitVec.ofInt 64) h
    rw [BitVec.ofInt_toInt] at this
    exact this
  · intro h; rw [h]; rfl

private theorem iso_band_nonneg_le (x m : Int)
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

private theorem iso_band_eq_of_bv_eq (a b c d : Int)
    (h : BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = BitVec.ofInt 64 c &&& BitVec.ofInt 64 d) :
    tautBand a b = tautBand c d := by
  dsimp only [tautBand]; rw [h]

private theorem iso_bv_ge64_getLsbD (bv : BitVec 64) (i : Nat) (hi : 64 ≤ i) :
    bv.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bv.isLt (Nat.pow_le_pow_right (by omega) hi))

-- ============================================================================
-- 1. Capability Metadata, Link Bijection & Rights Attenuation Lattice
-- ============================================================================

-- Pinned to `core/cap.taut::cap_meta_valid`
theorem keel_cap_meta_valid_sound (m : Int) :
    cap_meta_valid m = ((tautBand m 1) != 0) :=
  rfl

-- Pinned to `core/cap.taut::cap_meta_kind`
theorem keel_cap_meta_kind_sound (m : Int) :
    cap_meta_kind m = tautBand (tautUshr m 8) 255 ∧
    0 ≤ cap_meta_kind m ∧ cap_meta_kind m ≤ 255 :=
  ⟨rfl, iso_band_nonneg_le _ 255 (by omega)⟩

-- Pinned to `core/cap.taut::cap_meta_rights`
theorem keel_cap_meta_rights_sound (m : Int) :
    cap_meta_rights m = tautBand (tautUshr m 16) 63 ∧
    0 ≤ cap_meta_rights m ∧ cap_meta_rights m ≤ 63 :=
  ⟨rfl, iso_band_nonneg_le _ 63 (by omega)⟩

private theorem iso_mask32 (j : Nat) :
    (BitVec.ofInt 64 4294967295).getLsbD j = decide (j < 32) :=
  taut_bv_mask_getLsbD 32 j (by omega)

-- Exact bijective pack/unpack for `cap_pack_link` -> `cap_link_owner` & `cap_link_parent`!
theorem keel_cap_link_owner_unpack (owner_tid parent_slot : Int) :
    cap_link_owner (cap_pack_link owner_tid parent_slot) = tautBand owner_tid 4294967295 := by
  dsimp only [cap_link_owner, cap_pack_link]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_ushr, taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, iso_mask32]
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true,
               show (32 : Int).toNat + i < 64 by omega,
               show ¬ ((32 : Int).toNat + i < 32) by omega,
               show ¬ ((32 : Int).toNat + i < (32 : Int).toNat) by omega,
               show (32 : Int).toNat + i - (32 : Int).toNat = i by omega,
               decide_false, Bool.not_false, Bool.true_and, Bool.and_true,
               Bool.and_false, Bool.or_false]
  · simp only [hi32, decide_false, Bool.and_false]

theorem keel_cap_link_parent_unpack (owner_tid parent_slot : Int) :
    cap_link_parent (cap_pack_link owner_tid parent_slot) = tautBand parent_slot 4294967295 := by
  dsimp only [cap_link_parent, cap_pack_link]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_bor, taut_bv_ofInt_shl, taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, iso_mask32]
  by_cases hi32 : i < 32
  · simp only [hi, hi32, decide_true, show i < (32 : Int).toNat by omega,
               Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_true]
  · simp only [hi32, decide_false, Bool.and_false]

-- Pinned to `core/cap.taut::cap_pack_link`
theorem keel_cap_pack_link_sound (owner_tid parent_slot : Int) :
    cap_link_owner (cap_pack_link owner_tid parent_slot) = tautBand owner_tid 4294967295 ∧
    cap_link_parent (cap_pack_link owner_tid parent_slot) = tautBand parent_slot 4294967295 :=
  ⟨keel_cap_link_owner_unpack owner_tid parent_slot,
   keel_cap_link_parent_unpack owner_tid parent_slot⟩

-- Pinned to `core/cap.taut::cap_link_owner`
theorem keel_cap_link_owner_sound (link : Int) :
    cap_link_owner link = tautBand (tautUshr link 32) CAP_NO_OWNER ∧
    0 ≤ cap_link_owner link ∧ cap_link_owner link ≤ CAP_NO_OWNER :=
  ⟨rfl, iso_band_nonneg_le _ 4294967295 (by omega)⟩

-- Pinned to `core/cap.taut::cap_link_parent`
theorem keel_cap_link_parent_sound (link : Int) :
    cap_link_parent link = tautBand link CAP_NO_PARENT ∧
    0 ≤ cap_link_parent link ∧ cap_link_parent link ≤ CAP_NO_PARENT :=
  ⟨rfl, iso_band_nonneg_le _ 4294967295 (by omega)⟩

-- Capability attenuation `derive(c, mask) ⊆ c` via `cap_has_rights`!
theorem keel_cap_attenuate_subset_parent (parent mask : Int) :
    cap_has_rights parent (cap_attenuate_rights parent mask) = true := by
  dsimp only [cap_has_rights, cap_attenuate_rights]
  rw [beq_iff_eq]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 mask).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

-- Capability attenuation `derive(c, mask) ⊆ mask` via `cap_has_rights`!
theorem keel_cap_attenuate_subset_mask (parent mask : Int) :
    cap_has_rights mask (cap_attenuate_rights parent mask) = true := by
  dsimp only [cap_has_rights, cap_attenuate_rights]
  rw [beq_iff_eq]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 mask).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

theorem keel_cap_attenuate_le_63 (parent mask : Int) :
    0 ≤ cap_attenuate_rights parent mask ∧ cap_attenuate_rights parent mask ≤ 63 := by
  dsimp only [cap_attenuate_rights]
  exact iso_band_nonneg_le _ 63 (by omega)

theorem keel_cap_attenuate_idempotent (parent mask : Int) :
    cap_attenuate_rights (cap_attenuate_rights parent mask) mask =
      cap_attenuate_rights parent mask := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 mask).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

theorem keel_cap_attenuate_comm_masks (parent m1 m2 : Int) :
    cap_attenuate_rights (cap_attenuate_rights parent m1) m2 =
      cap_attenuate_rights (cap_attenuate_rights parent m2) m1 := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 parent).getLsbD i <;>
    cases (BitVec.ofInt 64 m1).getLsbD i <;>
    cases (BitVec.ofInt 64 m2).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

theorem keel_cap_attenuate_zero_parent (req : Int) :
    cap_attenuate_rights 0 req = 0 := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_int _ 63 0 (by omega)
  simp only [taut_bv_ofInt_band]
  have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
  rw [h0, BitVec.zero_and, BitVec.zero_and]

theorem keel_cap_attenuate_zero_mask (parent : Int) :
    cap_attenuate_rights parent 0 = 0 := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_int _ 63 0 (by omega)
  simp only [taut_bv_ofInt_band]
  have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
  rw [h0, BitVec.and_zero, BitVec.zero_and]

-- Preorder laws on `cap_has_rights` (`needed ⊆ held`)!
theorem keel_cap_has_rights_zero (held : Int) :
    cap_has_rights held 0 = true := by
  dsimp only [cap_has_rights]
  rw [beq_iff_eq]
  apply taut_bv_band_eq_int held 0 0 (by omega)
  exact BitVec.and_zero

theorem keel_cap_has_rights_refl (r : Int) (hr : 0 ≤ r ∧ r ≤ 63) :
    cap_has_rights r r = true := by
  dsimp only [cap_has_rights]
  rw [beq_iff_eq]
  apply taut_bv_band_eq_int r r r (by omega)
  exact BitVec.and_self

theorem keel_cap_has_rights_trans (a b c : Int)
    (hab : cap_has_rights a b = true) (hbc : cap_has_rights b c = true) :
    cap_has_rights a c = true := by
  dsimp only [cap_has_rights] at hab hbc ⊢
  rw [beq_iff_eq] at hab hbc ⊢
  have h1 : BitVec.ofInt 64 a &&& BitVec.ofInt 64 b = BitVec.ofInt 64 b := by
    have := congrArg (BitVec.ofInt 64) hab
    rw [taut_bv_ofInt_band] at this; exact this
  have h2 : BitVec.ofInt 64 b &&& BitVec.ofInt 64 c = BitVec.ofInt 64 c := by
    have := congrArg (BitVec.ofInt 64) hbc
    rw [taut_bv_ofInt_band] at this; exact this
  have h3 : tautBand a c = tautBand b c := by
    apply taut_bv_band_eq_band
    calc
      BitVec.ofInt 64 a &&& BitVec.ofInt 64 c
          = BitVec.ofInt 64 a &&& (BitVec.ofInt 64 b &&& BitVec.ofInt 64 c) := by rw [h2]
      _   = (BitVec.ofInt 64 a &&& BitVec.ofInt 64 b) &&& BitVec.ofInt 64 c := by rw [BitVec.and_assoc]
      _   = BitVec.ofInt 64 b &&& BitVec.ofInt 64 c := by rw [h1]
  rw [h3, hbc]

-- Monotonicity of `cap_has_rights` under attenuation: any right held by child was held by parent!
theorem keel_cap_attenuate_preserves_right_inclusion (parent mask r : Int)
    (hchild : cap_has_rights (cap_attenuate_rights parent mask) r = true) :
    cap_has_rights parent r = true ∧ cap_has_rights mask r = true :=
  ⟨keel_cap_has_rights_trans parent (cap_attenuate_rights parent mask) r
     (keel_cap_attenuate_subset_parent parent mask) hchild,
   keel_cap_has_rights_trans mask (cap_attenuate_rights parent mask) r
     (keel_cap_attenuate_subset_mask parent mask) hchild⟩

-- Contrapositive: if parent LACKS right `r`, NO derived child can EVER hold `r`!
theorem keel_cap_attenuate_cannot_escalate_any_right (parent mask r : Int)
    (hlacks : cap_has_rights parent r = false) :
    cap_has_rights (cap_attenuate_rights parent mask) r = false := by
  cases h : cap_has_rights (cap_attenuate_rights parent mask) r
  · rfl
  · exfalso
    have hp := (keel_cap_attenuate_preserves_right_inclusion parent mask r h).1
    rw [hlacks] at hp; cases hp

-- Negative controls: read-only cap cannot mint WRITE/EXEC/GRANT; non-GRANT cap cannot mint GRANT!
theorem keel_cap_neg_readonly_cannot_mint_write_or_grant :
    cap_attenuate_rights RIGHT_READ RIGHT_ALL = RIGHT_READ ∧
    cap_has_rights (cap_attenuate_rights RIGHT_READ RIGHT_ALL) RIGHT_WRITE = false ∧
    cap_has_rights (cap_attenuate_rights RIGHT_READ RIGHT_ALL) RIGHT_EXEC = false ∧
    cap_has_rights (cap_attenuate_rights RIGHT_READ RIGHT_ALL) RIGHT_GRANT = false := by
  decide

theorem keel_cap_neg_send_only_cannot_mint_recv_or_grant :
    cap_attenuate_rights RIGHT_SEND RIGHT_ALL = RIGHT_SEND ∧
    cap_has_rights (cap_attenuate_rights RIGHT_SEND RIGHT_ALL) RIGHT_RECV = false ∧
    cap_has_rights (cap_attenuate_rights RIGHT_SEND RIGHT_ALL) RIGHT_GRANT = false := by
  decide

-- ============================================================================
-- 2. Zero-Privilege Escalation Across IPC Grant & Generation-Tagged Revoke
-- ============================================================================

theorem keel_discharge_cap_ipc_grant_rights_ensures_0 :
    boot.taut_obl_prop_cap_ipc_grant_rights_ensures_0 := by
  intro ep_rights cap_rights grant_mask
  dsimp only [cap_ipc_grant_rights]
  split
  · rw [iso_band_zero_iff]
    exact BitVec.zero_and
  · exact keel_cap_attenuate_monotonic cap_rights grant_mask

theorem keel_discharge_cap_ipc_grant_rights_ensures_1 :
    boot.taut_obl_prop_cap_ipc_grant_rights_ensures_1 := by
  intro ep_rights cap_rights grant_mask
  dsimp only [cap_ipc_grant_rights]
  split
  · rw [iso_band_zero_iff]
    exact BitVec.zero_and
  · exact keel_cap_attenuate_bounded cap_rights grant_mask

-- Pinned to `kernel/isolation.taut::cap_ipc_grant_rights`
theorem keel_cap_ipc_grant_rights_sound (ep_rights cap_rights grant_mask : Int) :
    let res := cap_ipc_grant_rights ep_rights cap_rights grant_mask
    tautBand res (-cap_rights - 1) = 0 ∧
    tautBand res (-63 - 1) = 0 ∧
    0 ≤ res ∧ res ≤ 63 := by
  refine ⟨keel_discharge_cap_ipc_grant_rights_ensures_0 ep_rights cap_rights grant_mask,
          keel_discharge_cap_ipc_grant_rights_ensures_1 ep_rights cap_rights grant_mask, ?_⟩
  dsimp only [cap_ipc_grant_rights]
  split
  · omega
  · exact keel_cap_attenuate_le_63 cap_rights grant_mask

-- Pinned to `kernel/isolation.taut::cap_ipc_grant_allowed`
theorem keel_cap_ipc_grant_allowed_sound
    (ep_valid : Bool) (ep_owner sender_tid ep_rights : Int)
    (cap_valid : Bool) (cap_owner cap_rights : Int) (dst_free : Bool) :
    cap_ipc_grant_allowed ep_valid ep_owner sender_tid ep_rights
        cap_valid cap_owner cap_rights dst_free = true ↔
      (ep_valid = true ∧ cap_owner_matches ep_owner sender_tid = true ∧
       cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT) = true ∧
       cap_valid = true ∧ cap_owner_matches cap_owner sender_tid = true ∧
       cap_has_rights cap_rights RIGHT_GRANT = true ∧ dst_free = true) := by
  dsimp only [cap_ipc_grant_allowed]
  simp only [Bool.and_eq_true, and_assoc]

-- Pinned to `kernel/isolation.taut::cap_ipc_revoke_invalidates`
theorem keel_cap_ipc_revoke_invalidates_sound (cap_valid : Bool) (cap_gen revoked_gen : Int) :
    cap_ipc_revoke_invalidates cap_valid cap_gen revoked_gen = true ↔
      (cap_valid = true ∧ cap_gen > revoked_gen) := by
  dsimp only [cap_ipc_revoke_invalidates]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

-- IPC grant ALWAYS produces a subset of `cap_rights` AND a subset of `grant_mask`!
theorem keel_ipc_grant_subset_cap_and_mask (ep_rights cap_rights grant_mask : Int) :
    cap_has_rights cap_rights (cap_ipc_grant_rights ep_rights cap_rights grant_mask) = true ∧
    cap_has_rights grant_mask (cap_ipc_grant_rights ep_rights cap_rights grant_mask) = true := by
  dsimp only [cap_ipc_grant_rights]
  split
  · exact ⟨keel_cap_has_rights_zero cap_rights, keel_cap_has_rights_zero grant_mask⟩
  · exact ⟨keel_cap_attenuate_subset_parent cap_rights grant_mask,
           keel_cap_attenuate_subset_mask cap_rights grant_mask⟩

-- Zero-privilege escalation across IPC grant: no right absent from `cap_rights` can EVER be granted!
theorem keel_ipc_grant_no_escalation (ep_rights cap_rights grant_mask r : Int)
    (hlacks : cap_has_rights cap_rights r = false) :
    cap_has_rights (cap_ipc_grant_rights ep_rights cap_rights grant_mask) r = false := by
  cases h : cap_has_rights (cap_ipc_grant_rights ep_rights cap_rights grant_mask) r
  · rfl
  · exfalso
    have hp := keel_cap_has_rights_trans cap_rights _ r
      (keel_ipc_grant_subset_cap_and_mask ep_rights cap_rights grant_mask).1 h
    rw [hlacks] at hp; cases hp

-- Without `RIGHT_SEND | RIGHT_GRANT` on endpoint cap, IPC grant yields 0 rights AND is denied!
theorem keel_ipc_grant_requires_ep_send_and_grant (ep_rights cap_rights grant_mask : Int)
    (hno : cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT) = false) :
    cap_ipc_grant_rights ep_rights cap_rights grant_mask = 0 := by
  dsimp only [cap_ipc_grant_rights]
  simp [hno]

-- Without `RIGHT_GRANT` on payload cap, IPC grant yields 0 rights!
theorem keel_ipc_grant_requires_payload_grant (ep_rights cap_rights grant_mask : Int)
    (hno : cap_has_rights cap_rights RIGHT_GRANT = false) :
    cap_ipc_grant_rights ep_rights cap_rights grant_mask = 0 := by
  dsimp only [cap_ipc_grant_rights]
  simp [hno]

-- Cross-task ownership isolation: sender CANNOT grant using another task's endpoint or payload cap!
theorem keel_ipc_grant_denies_cross_owner_ep
    (ep_valid : Bool) (ep_owner sender_tid ep_rights : Int)
    (cap_valid : Bool) (cap_owner cap_rights : Int) (dst_free : Bool)
    (hne : ep_owner ≠ sender_tid) :
    cap_ipc_grant_allowed ep_valid ep_owner sender_tid ep_rights
      cap_valid cap_owner cap_rights dst_free = false := by
  dsimp only [cap_ipc_grant_allowed]
  rw [keel_cap_owner_rejects_cross_task ep_owner sender_tid hne]
  simp

theorem keel_ipc_grant_denies_cross_owner_payload
    (ep_valid : Bool) (ep_owner sender_tid ep_rights : Int)
    (cap_valid : Bool) (cap_owner cap_rights : Int) (dst_free : Bool)
    (hne : cap_owner ≠ sender_tid) :
    cap_ipc_grant_allowed ep_valid ep_owner sender_tid ep_rights
      cap_valid cap_owner cap_rights dst_free = false := by
  dsimp only [cap_ipc_grant_allowed]
  rw [keel_cap_owner_rejects_cross_task cap_owner sender_tid hne]
  simp

theorem keel_ipc_grant_denies_occupied_dst
    (ep_valid : Bool) (ep_owner sender_tid ep_rights : Int)
    (cap_valid : Bool) (cap_owner cap_rights : Int) :
    cap_ipc_grant_allowed ep_valid ep_owner sender_tid ep_rights
      cap_valid cap_owner cap_rights false = false := by
  dsimp only [cap_ipc_grant_allowed]
  simp

-- Multi-hop IPC capability grant chain monotonicity induction!
def ipcGrantChain (root_rights : Int) : List (Int × Int) → Int
  | [] => root_rights
  | (ep_r, mask) :: rest => ipcGrantChain (cap_ipc_grant_rights ep_r root_rights mask) rest

theorem keel_ipc_grant_chain_monotonic (root_rights : Int) (hops : List (Int × Int)) :
    tautBand (ipcGrantChain root_rights hops) (-root_rights - 1) = 0 := by
  have hgen : ∀ cur, tautBand cur (-root_rights - 1) = 0 →
      tautBand (ipcGrantChain cur hops) (-root_rights - 1) = 0 := by
    induction hops with
    | nil => intro cur h; exact h
    | cons hd tl ih =>
      intro cur hcur
      apply ih
      dsimp only [cap_ipc_grant_rights]
      split
      · rw [iso_band_zero_iff]; exact BitVec.zero_and
      · dsimp only [cap_attenuate_rights]
        rw [iso_band_zero_iff] at hcur ⊢
        rw [iso_bv_ofInt_not] at hcur ⊢
        rw [taut_bv_ofInt_band, taut_bv_ofInt_band]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hbi := congrArg (fun bv => bv.getLsbD i) hcur
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
                   hi, decide_true, Bool.true_and] at hbi ⊢
        cases hc : (BitVec.ofInt 64 cur).getLsbD i <;>
          cases hr : (BitVec.ofInt 64 root_rights).getLsbD i <;>
          simp [hc, hr] at hbi ⊢
  apply hgen root_rights
  rw [iso_band_zero_iff, iso_bv_ofInt_not]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and]
  cases (BitVec.ofInt 64 root_rights).getLsbD i <;> rfl

-- Generation-tagged revocation permanence: once `revoked_gen ≥ cap_gen`, cap is permanently dead
-- for ALL future generations `revoked_gen' ≥ revoked_gen`!
theorem keel_ipc_revoke_permanent (cap_valid : Bool) (cap_gen revoked_gen revoked_gen' : Int)
    (hrev : cap_gen ≤ revoked_gen) (hmono : revoked_gen ≤ revoked_gen') :
    cap_ipc_revoke_invalidates cap_valid cap_gen revoked_gen = false ∧
    cap_ipc_revoke_invalidates cap_valid cap_gen revoked_gen' = false := by
  dsimp only [cap_ipc_revoke_invalidates]
  have h1 : decide (cap_gen > revoked_gen) = false := decide_eq_false (by omega)
  have h2 : decide (cap_gen > revoked_gen') = false := decide_eq_false (by omega)
  simp [h1, h2]

-- Invalid cap NEVER passes generation revocation check regardless of generation!
theorem keel_ipc_revoke_invalid_cap_always_false (cap_gen revoked_gen : Int) :
    cap_ipc_revoke_invalidates false cap_gen revoked_gen = false :=
  rfl

-- Cross-endpoint IPC reply isolation: `ipc_decide_reply` NEVER wakes a task blocked on another endpoint!
theorem keel_ipc_reply_no_cross_endpoint_hijack
    (caller_st : TaskState) (caller_pend : Int)
    (target_st : TaskState) (target_pend ep_id : Int)
    (ep_st : EndpointState) (ep_sender target_tid : Int)
    (hne : target_pend ≠ ep_id) :
    ipc_decide_reply caller_st caller_pend target_st target_pend ep_id ep_st ep_sender target_tid =
      IpcReplyDecision.RejectInvalidTask := by
  dsimp only [ipc_decide_reply, ipc_reply_endpoint_matches]
  have hnb : (target_pend == ep_id) = false := beq_eq_false_iff_ne.mpr hne
  cases ep_st <;> simp [hnb]

-- Dead / Free tasks can NEVER initiate IPC send, recv, or reply!
theorem keel_ipc_dead_task_cannot_initiate_send
    (pend ep_id : Int) (ep_st : EndpointState) (waiter : Int)
    (wst : TaskState) (wpend : Int) (blk : Bool) :
    ipc_decide_send TaskState.Dead pend ep_id ep_st waiter wst wpend blk =
      IpcSendDecision.RejectInvalidTask ∧
    ipc_decide_send TaskState.Free pend ep_id ep_st waiter wst wpend blk =
      IpcSendDecision.RejectInvalidTask := by
  constructor <;> (dsimp only [ipc_decide_send, ipc_task_can_initiate]; simp)

theorem keel_ipc_dead_task_cannot_initiate_recv
    (pend ep_id : Int) (ep_st : EndpointState) (sender : Int)
    (sst : TaskState) (spend : Int) (blk : Bool) :
    ipc_decide_recv TaskState.Dead pend ep_id ep_st sender sst spend blk =
      IpcRecvDecision.RejectInvalidTask ∧
    ipc_decide_recv TaskState.Free pend ep_id ep_st sender sst spend blk =
      IpcRecvDecision.RejectInvalidTask := by
  constructor <;> (dsimp only [ipc_decide_recv, ipc_task_can_initiate]; simp)

theorem keel_ipc_send_never_wakes_dead_waiter
    (sst : TaskState) (spend ep_id waiter wpend : Int) (blk : Bool) :
    ipc_decide_send sst spend ep_id EndpointState.RecvWait waiter TaskState.Dead wpend blk ≠
      IpcSendDecision.DirectRendezvous := by
  dsimp only [ipc_decide_send]
  split
  · decide
  · simp

theorem keel_ipc_recv_never_wakes_dead_sender
    (rst : TaskState) (rpend ep_id sender spend : Int) (blk : Bool) :
    ipc_decide_recv rst rpend ep_id EndpointState.SendWait sender TaskState.Dead spend blk ≠
      IpcRecvDecision.DirectRendezvous := by
  dsimp only [ipc_decide_recv]
  split
  · decide
  · simp

-- Negative controls: unauthorized IPC grants & revoked generation tokens rejected fail-closed!
theorem keel_ipc_neg_grant_without_grant_right :
    cap_ipc_grant_rights RIGHT_SEND (tautBor RIGHT_READ RIGHT_GRANT) RIGHT_READ = 0 ∧
    cap_ipc_grant_rights (tautBor RIGHT_SEND RIGHT_GRANT) RIGHT_READ RIGHT_READ = 0 ∧
    cap_ipc_grant_allowed true 1 1 RIGHT_SEND true 1 (tautBor RIGHT_READ RIGHT_GRANT) true = false ∧
    cap_ipc_grant_allowed true 1 1 (tautBor RIGHT_SEND RIGHT_GRANT) true 1 RIGHT_READ true = false := by
  decide

theorem keel_ipc_neg_stale_gen_and_cross_task_grant_rejected :
    cap_ipc_revoke_invalidates true 5 5 = false ∧
    cap_ipc_revoke_invalidates true 4 5 = false ∧
    cap_ipc_revoke_invalidates true 6 5 = true ∧
    cap_ipc_grant_allowed true 2 1 (tautBor RIGHT_SEND RIGHT_GRANT) true 1 (tautBor RIGHT_READ RIGHT_GRANT) true = false := by
  decide

-- ============================================================================
-- 3. Priority/Epoch Scheduler Fairness, Bounded Starvation & RR Reachability
-- ============================================================================

-- Pinned to `kernel/isolation.taut::sched_epoch_prio_key`
theorem keel_sched_epoch_prio_key_sound (prio wait_epochs max_boost : Int)
    (hp : 0 ≤ prio ∧ prio ≤ SCHED_MAX_PRIO)
    (hb : 0 ≤ max_boost ∧ max_boost ≤ SCHED_MAX_PRIO)
    (hw : 0 ≤ wait_epochs ∧ wait_epochs ≤ SCHED_MAX_WAIT_EPOCHS) :
    let k := sched_epoch_prio_key prio wait_epochs max_boost
    prio ≤ k ∧ k ≤ 510 ∧ k = prio + (if wait_epochs ≤ max_boost then wait_epochs else max_boost) := by
  dsimp only [sched_epoch_prio_key, SCHED_MAX_PRIO, SCHED_MAX_WAIT_EPOCHS] at hp hb hw ⊢
  split <;> omega

-- Pinned to `kernel/isolation.taut::sched_epoch_starvation_bound`
theorem keel_sched_epoch_starvation_bound_sound (prio max_prio : Int)
    (h : 0 ≤ prio ∧ prio ≤ max_prio ∧ max_prio ≤ SCHED_MAX_PRIO) :
    sched_epoch_starvation_bound prio max_prio = max_prio - prio + 1 ∧
    1 ≤ sched_epoch_starvation_bound prio max_prio ∧
    sched_epoch_starvation_bound prio max_prio ≤ 256 := by
  dsimp only [sched_epoch_starvation_bound, SCHED_MAX_PRIO] at h ⊢
  omega

-- Pinned to `kernel/isolation.taut::sched_epoch_beats`
theorem keel_sched_epoch_beats_sound (pa wa pb wb : Int) :
    sched_epoch_beats pa wa pb wb = true ↔
      (sched_epoch_prio_key pa wa SCHED_MAX_PRIO > sched_epoch_prio_key pb wb SCHED_MAX_PRIO ∨
       (sched_epoch_prio_key pa wa SCHED_MAX_PRIO = sched_epoch_prio_key pb wb SCHED_MAX_PRIO ∧
        wa > wb)) := by
  dsimp only [sched_epoch_beats]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

-- Pinned to `kernel/isolation.taut::sched_rr_fair_turn_distance`
theorem keel_sched_rr_fair_turn_distance_sound (cur target count : Int)
    (hc : count > 0 ∧ count ≤ 16) (hcur : 0 ≤ cur ∧ cur < count) (ht : 0 ≤ target ∧ target < count) :
    0 ≤ sched_rr_fair_turn_distance cur target count ∧
    sched_rr_fair_turn_distance cur target count < count :=
  taut_obl_sched_rr_fair_turn_distance_ensures_0 cur target count hc hcur ht

-- Monotonicity of aged priority key in both base priority and waiting epochs!
theorem keel_sched_epoch_prio_monotone_prio (p1 p2 wait max_boost : Int) (hp : p1 ≤ p2) :
    sched_epoch_prio_key p1 wait max_boost ≤ sched_epoch_prio_key p2 wait max_boost := by
  dsimp only [sched_epoch_prio_key]
  split <;> omega

theorem keel_sched_epoch_prio_monotone_wait (prio w1 w2 max_boost : Int) (hw : w1 ≤ w2) :
    sched_epoch_prio_key prio w1 max_boost ≤ sched_epoch_prio_key prio w2 max_boost := by
  dsimp only [sched_epoch_prio_key]
  split <;> split <;> omega

-- Strict Partial Order Laws for `sched_epoch_beats` (Irreflexive, Asymmetric, Transitive)!
theorem keel_sched_epoch_beats_irrefl (p w : Int) :
    sched_epoch_beats p w p w = false := by
  dsimp only [sched_epoch_beats]
  simp

theorem keel_sched_epoch_beats_asymm (pa wa pb wb : Int)
    (h : sched_epoch_beats pa wa pb wb = true) :
    sched_epoch_beats pb wb pa wa = false := by
  have h1 := (keel_sched_epoch_beats_sound pa wa pb wb).mp h
  cases h2 : sched_epoch_beats pb wb pa wa
  · rfl
  · exfalso
    have h2' := (keel_sched_epoch_beats_sound pb wb pa wa).mp h2
    rcases h1 with ha | ⟨ha1, ha2⟩ <;> rcases h2' with hb | ⟨hb1, hb2⟩ <;> omega

theorem keel_sched_epoch_beats_trans (pa wa pb wb pc wc : Int)
    (hab : sched_epoch_beats pa wa pb wb = true)
    (hbc : sched_epoch_beats pb wb pc wc = true) :
    sched_epoch_beats pa wa pc wc = true := by
  have h1 := (keel_sched_epoch_beats_sound pa wa pb wb).mp hab
  have h2 := (keel_sched_epoch_beats_sound pb wb pc wc).mp hbc
  refine (keel_sched_epoch_beats_sound pa wa pc wc).mpr ?_
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

-- BOUNDED STARVATION METATHEOREM:
-- Any waiting task at priority `prio_a ∈ [0..255]` strictly overtakes ANY freshly scheduled
-- higher-priority task `prio_b ∈ [prio_a..255]` (`wait_b = 0`) as soon as
-- `wait_a ≥ sched_epoch_starvation_bound prio_a prio_b` (`<= 256` epochs)!
theorem keel_sched_epoch_bounded_starvation
    (prio_a prio_b wait_a : Int)
    (ha : 0 ≤ prio_a ∧ prio_a ≤ prio_b)
    (hb : prio_b ≤ SCHED_MAX_PRIO)
    (hw : sched_epoch_starvation_bound prio_a prio_b ≤ wait_a) :
    sched_epoch_beats prio_a wait_a prio_b 0 = true := by
  refine (keel_sched_epoch_beats_sound prio_a wait_a prio_b 0).mpr ?_
  dsimp only [sched_epoch_prio_key, sched_epoch_starvation_bound, SCHED_MAX_PRIO] at hb hw ⊢
  by_cases hle : wait_a ≤ 255
  · left; simp only [hle, ite_true, show (0 : Int) ≤ 255 by omega]; omega
  · by_cases hgt : prio_a + 255 > prio_b
    · left; simp only [hle, ite_false, show (0 : Int) ≤ 255 by omega, ite_true]; omega
    · right
      simp only [hle, ite_false, show (0 : Int) ≤ 255 by omega, ite_true]
      omega

-- Zero-wait task at strictly lower priority loses to a higher-priority peer (normal priority ordering).
theorem keel_sched_epoch_priority_order_at_equal_wait (pa pb w : Int)
    (hp : pa > pb) :
    sched_epoch_beats pa w pb w = true := by
  refine (keel_sched_epoch_beats_sound pa w pb w).mpr ?_
  left
  dsimp only [sched_epoch_prio_key]
  split <;> omega

-- Equal-priority tie breaking is strictly FIFO by longer wait time!
theorem keel_sched_epoch_equal_prio_fifo (p wa wb : Int)
    (h0 : 0 ≤ wb) (hgt : wa > wb) :
    sched_epoch_beats p wa p wb = true := by
  refine (keel_sched_epoch_beats_sound p wa p wb).mpr ?_
  dsimp only [sched_epoch_prio_key, SCHED_MAX_PRIO]
  split <;> split
  · left; omega
  · omega
  · by_cases hlt : wb < 255
    · left; omega
    · right; exact ⟨by omega, hgt⟩
  · right; exact ⟨by omega, hgt⟩

-- Round-Robin Fairness & Exact `k`-Step Reachability (`< count ≤ 16` steps)!
theorem keel_sched_rr_distance_zero_iff (cur target count : Int)
    (hc : count > 0 ∧ count ≤ 16) (hcur : 0 ≤ cur ∧ cur < count) (ht : 0 ≤ target ∧ target < count) :
    sched_rr_fair_turn_distance cur target count = 0 ↔ cur = target := by
  dsimp only [sched_rr_fair_turn_distance]
  split <;> omega

theorem keel_sched_rr_distance_decreases_step (cur target count : Int)
    (hc : count > 0 ∧ count ≤ 16) (hcur : 0 ≤ cur ∧ cur < count) (ht : 0 ≤ target ∧ target < count)
    (hne : cur ≠ target) :
    sched_rr_fair_turn_distance (sched_advance_rr cur count) target count =
      sched_rr_fair_turn_distance cur target count - 1 := by
  dsimp only [sched_rr_fair_turn_distance, sched_advance_rr]
  split <;> split <;> split <;> omega

def rrStepN (count : Int) : Nat → Int → Int
  | 0, cur => cur
  | n + 1, cur => rrStepN count n (sched_advance_rr cur count)

theorem keel_sched_rr_reaches_in_exact_distance (count : Int) (hc : count > 0 ∧ count ≤ 16) :
    ∀ (d : Nat) (cur target : Int),
      0 ≤ cur ∧ cur < count → 0 ≤ target ∧ target < count →
      sched_rr_fair_turn_distance cur target count = (d : Int) →
      rrStepN count d cur = target := by
  intro d
  induction d with
  | zero =>
    intro cur target hcur ht hd
    dsimp only [rrStepN]
    exact (keel_sched_rr_distance_zero_iff cur target count hc hcur ht).mp hd
  | succ k ih =>
    intro cur target hcur ht hd
    dsimp only [rrStepN]
    have hne : cur ≠ target := by
      intro heq
      have hz := (keel_sched_rr_distance_zero_iff cur target count hc hcur ht).mpr heq
      omega
    have hnext := keel_sched_rr_bounds cur count ⟨⟨hc, hcur.1⟩, hcur.2⟩
    have hdec := keel_sched_rr_distance_decreases_step cur target count hc hcur ht hne
    apply ih (sched_advance_rr cur count) target hnext ht
    omega

-- Inductive multi-step MCS `SchedContext` charge trace: arbitrary sequence of charges within
-- a period NEVER exceeds `budget`!
def mcsChargeTrace (budget period : Int) : Int → List Int → Int
  | consumed, [] => consumed
  | consumed, d :: rest =>
    if sched_ctx_decide_charge budget period consumed d == SchedChargeDecision.Charged then
      mcsChargeTrace budget period (sched_ctx_next_consumed budget period consumed d) rest
    else
      mcsChargeTrace budget period consumed rest

theorem keel_sched_mcs_charge_trace_bounded (budget period : Int)
    (hp : sched_ctx_params_valid budget period = true) :
    ∀ (deltas : List Int) (consumed : Int),
      0 ≤ consumed ∧ consumed ≤ budget →
      0 ≤ mcsChargeTrace budget period consumed deltas ∧
      mcsChargeTrace budget period consumed deltas ≤ budget := by
  intro deltas
  induction deltas with
  | nil => intro consumed h; exact h
  | cons d ds ih =>
    intro consumed hcons
    dsimp only [mcsChargeTrace]
    split
    · next hchg =>
      have hstate : sched_ctx_state_valid budget period consumed = true := by
        dsimp only [sched_ctx_state_valid]
        simp [hp, hcons.2]
      have hdec := beq_iff_eq.mp hchg
      dsimp only [sched_ctx_decide_charge] at hdec
      split at hdec
      · cases hdec
      · next hnot1 =>
        split at hdec
        · cases hdec
        · next hnot2 =>
          apply ih
          dsimp only [sched_ctx_next_consumed]
          have hdpos : d > 0 :=
            Classical.byContradiction fun hle => hnot1 (Or.inr hle)
          have hble : consumed + d ≤ budget :=
            Classical.byContradiction fun hgt => hnot2 (Or.inr (by omega))
          omega
    · exact ih consumed hcons

-- Negative controls: MCS budget overrun, premature refill, and low-prio without aging!
theorem keel_sched_neg_mcs_overrun_and_premature_refill :
    sched_ctx_decide_charge 100 1000 95 10 = SchedChargeDecision.BudgetExhausted ∧
    sched_ctx_can_refill 100 1000 999 = false ∧
    sched_ctx_can_refill 100 1000 1000 = true ∧
    sched_epoch_beats 1 0 10 0 = false ∧
    sched_epoch_beats 1 10 10 0 = true := by
  decide

-- ============================================================================
-- 4. `ElfAddr` (`UInt64`) Load-Segment Non-Overlap & BSS Zero-Fill Range Safety
-- ============================================================================

-- Pinned to `kernel/isolation.taut::elf_addr_range_valid`
theorem keel_elf_addr_range_valid_sound (vaddr memsz : Int) :
    elf_addr_range_valid vaddr memsz = true ↔
      (memsz > 0 ∧ vaddr ≤ X64_CANONICAL_LOW_MAX ∧ memsz ≤ X64_CANONICAL_LOW_MAX ∧
       vaddr + memsz ≤ X64_CANONICAL_LOW_MAX) := by
  dsimp only [elf_addr_range_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

-- Pinned to `kernel/isolation.taut::elf_seg_maps_wx_safe`
theorem keel_elf_seg_maps_wx_safe_sound (flags : Int) :
    elf_seg_maps_wx_safe flags =
      wx_policy_ok ((tautBand flags ELF_PF_W) != 0) ((tautBand flags ELF_PF_X) != 0) :=
  rfl

-- Pinned to `kernel/isolation.taut::elf_load_seg_valid`
theorem keel_elf_load_seg_valid_sound (vaddr paddr filesz memsz align flags : Int) :
    elf_load_seg_valid vaddr paddr filesz memsz align flags = true ↔
      (filesz ≤ memsz ∧ elf_addr_range_valid vaddr memsz = true ∧
       elf_addr_range_valid paddr memsz = true ∧ align ≥ 4096 ∧
       is_page_aligned vaddr = true ∧ is_page_aligned paddr = true ∧
       elf_seg_maps_wx_safe flags = true) := by
  dsimp only [elf_load_seg_valid]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

-- Pinned to `kernel/isolation.taut::elf_load_segs_disjoint`
theorem keel_elf_load_segs_disjoint_sound (va_a memsz_a va_b memsz_b : Int) :
    elf_load_segs_disjoint va_a memsz_a va_b memsz_b = true ↔
      (elf_addr_range_valid va_a memsz_a = true ∧
       elf_addr_range_valid va_b memsz_b = true ∧
       (va_a + memsz_a ≤ va_b ∨ va_b + memsz_b ≤ va_a)) := by
  dsimp only [elf_load_segs_disjoint, addr_ranges_disjoint]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      have ha : elf_addr_range_valid va_a memsz_a = true := by
        cases h1 : elf_addr_range_valid va_a memsz_a
        · exfalso; exact hnot (Or.inl (by simp [h1]))
        · rfl
      have hb : elf_addr_range_valid va_b memsz_b = true := by
        cases h2 : elf_addr_range_valid va_b memsz_b
        · exfalso; exact hnot (Or.inr (by simp [h2]))
        · rfl
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      exact ⟨ha, hb, h.2⟩
  · rintro ⟨ha, hb, hdisj⟩
    have hnot : ¬ ((¬ (elf_addr_range_valid va_a memsz_a = true)) ∨
        (¬ (elf_addr_range_valid va_b memsz_b = true))) := by
      rintro (h1 | h2)
      · exact h1 ha
      · exact h2 hb
    have hma := ((keel_elf_addr_range_valid_sound va_a memsz_a).mp ha).1
    have hmb := ((keel_elf_addr_range_valid_sound va_b memsz_b).mp hb).1
    simp only [hnot, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hdisj⟩

-- Pinned to `kernel/isolation.taut::elf_bss_range_start`
theorem keel_elf_bss_range_start_sound (vaddr filesz memsz : Int)
    (h0 : 0 ≤ filesz) (hr : elf_addr_range_valid vaddr memsz = true) (hf : filesz ≤ memsz) :
    elf_bss_range_start vaddr filesz memsz = vaddr + filesz ∧
    vaddr ≤ elf_bss_range_start vaddr filesz memsz ∧
    elf_bss_range_start vaddr filesz memsz ≤ vaddr + memsz := by
  dsimp only [elf_bss_range_start]
  omega

-- Pinned to `kernel/isolation.taut::elf_bss_range_len`
theorem keel_elf_bss_range_len_sound (filesz memsz : Int) (hf : filesz ≤ memsz) :
    elf_bss_range_len filesz memsz = memsz - filesz ∧
    0 ≤ elf_bss_range_len filesz memsz ∧
    filesz + elf_bss_range_len filesz memsz = memsz := by
  dsimp only [elf_bss_range_len]
  omega

-- Pinned to `kernel/isolation.taut::elf_bss_zero_fill_safe`
theorem keel_elf_bss_zero_fill_safe_sound (vaddr filesz memsz write_addr write_len : Int) :
    elf_bss_zero_fill_safe vaddr filesz memsz write_addr write_len = true ↔
      (elf_addr_range_valid vaddr memsz = true ∧ filesz ≤ memsz ∧
       write_addr ≤ X64_CANONICAL_LOW_MAX ∧ write_len ≤ X64_CANONICAL_LOW_MAX ∧
       write_addr ≥ vaddr + filesz ∧ write_addr + write_len ≤ vaddr + memsz) := by
  dsimp only [elf_bss_zero_fill_safe]
  constructor
  · intro h
    split at h
    · cases h
    · next hnot =>
      have hr : elf_addr_range_valid vaddr memsz = true := by
        cases h1 : elf_addr_range_valid vaddr memsz
        · exfalso; exact hnot (Or.inl (Or.inl (Or.inl (by simp [h1]))))
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨hr, ?_, ?_, ?_, h.1, h.2⟩
      · exact Classical.byContradiction fun hgt => hnot (Or.inl (Or.inl (Or.inr (by omega))))
      · exact Classical.byContradiction fun hgt => hnot (Or.inl (Or.inr (by omega)))
      · exact Classical.byContradiction fun hgt => hnot (Or.inr (by omega))
  · rintro ⟨hr, hf, hwa, hwl, hlo, hhi⟩
    have hnot : ¬ ((((¬ (elf_addr_range_valid vaddr memsz = true)) ∨ (filesz > memsz)) ∨
        (write_addr > X64_CANONICAL_LOW_MAX)) ∨ (write_len > X64_CANONICAL_LOW_MAX)) := by
      rintro (((h1 | h2) | h3) | h4)
      · exact h1 hr
      · omega
      · omega
      · omega
    simp only [hnot, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlo, hhi⟩

-- Symmetry, irreflexivity, and zero-shared-byte non-overlap for `ElfAddr` load segments!
theorem keel_elf_load_segs_disjoint_symm (va_a sz_a va_b sz_b : Int) :
    elf_load_segs_disjoint va_a sz_a va_b sz_b = elf_load_segs_disjoint va_b sz_b va_a sz_a := by
  apply Bool.eq_iff_iff.mpr
  rw [keel_elf_load_segs_disjoint_sound, keel_elf_load_segs_disjoint_sound]
  constructor
  · rintro ⟨ha, hb, h1 | h2⟩
    · exact ⟨hb, ha, Or.inr h1⟩
    · exact ⟨hb, ha, Or.inl h2⟩
  · rintro ⟨hb, ha, h1 | h2⟩
    · exact ⟨ha, hb, Or.inr h1⟩
    · exact ⟨ha, hb, Or.inl h2⟩

theorem keel_elf_load_segs_disjoint_irrefl (va sz : Int) :
    elf_load_segs_disjoint va sz va sz = false := by
  cases h : elf_load_segs_disjoint va sz va sz
  · rfl
  · exfalso
    rcases (keel_elf_load_segs_disjoint_sound va sz va sz).mp h with ⟨hr, _, hdisj⟩
    have hpos := ((keel_elf_addr_range_valid_sound va sz).mp hr).1
    rcases hdisj with h1 | h2 <;> omega

theorem keel_elf_load_segs_disjoint_no_shared_byte
    (va_a sz_a va_b sz_b addr : Int)
    (hdisj : elf_load_segs_disjoint va_a sz_a va_b sz_b = true) :
    ¬ ((va_a ≤ addr ∧ addr < va_a + sz_a) ∧ (va_b ≤ addr ∧ addr < va_b + sz_b)) := by
  rcases (keel_elf_load_segs_disjoint_sound va_a sz_a va_b sz_b).mp hdisj with ⟨_, _, hsep⟩
  rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases hsep with h1 | h2 <;> omega

theorem keel_elf_load_segs_disjoint_implies_addr_ranges_disjoint
    (va_a sz_a va_b sz_b : Int)
    (hdisj : elf_load_segs_disjoint va_a sz_a va_b sz_b = true) :
    addr_ranges_disjoint va_a (va_a + sz_a) va_b (va_b + sz_b) = true := by
  rcases (keel_elf_load_segs_disjoint_sound va_a sz_a va_b sz_b).mp hdisj with ⟨ha, hb, hsep⟩
  have hma := ((keel_elf_addr_range_valid_sound va_a sz_a).mp ha).1
  have hmb := ((keel_elf_addr_range_valid_sound va_b sz_b).mp hb).1
  dsimp only [addr_ranges_disjoint]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩, hsep⟩

-- Exact BSS tail partition: `[vaddr, vaddr + filesz)` and `[bss_start, bss_start + bss_len)`
-- partition `[vaddr, vaddr + memsz)` with ZERO overlap!
theorem keel_elf_bss_tail_exact_end (vaddr filesz memsz : Int) (hf : filesz ≤ memsz) :
    elf_bss_range_start vaddr filesz memsz + elf_bss_range_len filesz memsz = vaddr + memsz := by
  dsimp only [elf_bss_range_start, elf_bss_range_len]
  omega

theorem keel_elf_bss_disjoint_from_file_data (vaddr filesz memsz : Int)
    (h0 : 0 ≤ filesz) (hf : filesz ≤ memsz) :
    addr_ranges_disjoint vaddr (vaddr + filesz)
      (elf_bss_range_start vaddr filesz memsz)
      (elf_bss_range_start vaddr filesz memsz + elf_bss_range_len filesz memsz) = true := by
  dsimp only [addr_ranges_disjoint, elf_bss_range_start, elf_bss_range_len]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩, Or.inl (by omega)⟩

-- BSS Zero-Fill Safety: zero corruption of initialized file data `[vaddr, vaddr + filesz)`!
theorem keel_elf_bss_zero_fill_no_file_corruption
    (vaddr filesz memsz write_addr write_len addr : Int)
    (hsafe : elf_bss_zero_fill_safe vaddr filesz memsz write_addr write_len = true) :
    (write_addr ≤ addr ∧ addr < write_addr + write_len) →
      ¬ (vaddr ≤ addr ∧ addr < vaddr + filesz) := by
  rcases (keel_elf_bss_zero_fill_safe_sound vaddr filesz memsz write_addr write_len).mp hsafe with
    ⟨_, _, _, _, hlo, _⟩
  rintro ⟨_, _⟩ ⟨_, _⟩
  omega

-- BSS Zero-Fill Safety: zero overflow past segment end `vaddr + memsz`!
theorem keel_elf_bss_zero_fill_no_seg_overflow
    (vaddr filesz memsz write_addr write_len addr : Int)
    (h0 : 0 ≤ filesz)
    (hsafe : elf_bss_zero_fill_safe vaddr filesz memsz write_addr write_len = true) :
    (write_addr ≤ addr ∧ addr < write_addr + write_len) →
      vaddr ≤ addr ∧ addr < vaddr + memsz := by
  rcases (keel_elf_bss_zero_fill_safe_sound vaddr filesz memsz write_addr write_len).mp hsafe with
    ⟨_, _, _, _, hlo, hhi⟩
  rintro ⟨_, _⟩
  omega

-- BSS Zero-Fill Isolation Across Disjoint Load Segments: zero-filling seg A's BSS NEVER touches seg B!
theorem keel_elf_bss_zero_fill_disjoint_from_peer_seg
    (va_a fsz_a msz_a va_b msz_b wa wl addr : Int)
    (h0 : 0 ≤ fsz_a)
    (hdisj : elf_load_segs_disjoint va_a msz_a va_b msz_b = true)
    (hsafe : elf_bss_zero_fill_safe va_a fsz_a msz_a wa wl = true) :
    (wa ≤ addr ∧ addr < wa + wl) → ¬ (va_b ≤ addr ∧ addr < va_b + msz_b) := by
  intro hwa hwb
  have hin_a := keel_elf_bss_zero_fill_no_seg_overflow va_a fsz_a msz_a wa wl addr h0 hsafe hwa
  exact keel_elf_load_segs_disjoint_no_shared_byte va_a msz_a va_b msz_b addr hdisj ⟨hin_a, hwb⟩

-- Full BSS zero-fill `[elf_bss_range_start, +elf_bss_range_len)` is ALWAYS accepted for any valid segment!
theorem keel_elf_bss_full_tail_is_safe (vaddr filesz memsz : Int)
    (h0_va : 0 ≤ vaddr) (h0_f : 0 ≤ filesz)
    (hr : elf_addr_range_valid vaddr memsz = true) (hf : filesz ≤ memsz) :
    elf_bss_zero_fill_safe vaddr filesz memsz
      (elf_bss_range_start vaddr filesz memsz) (elf_bss_range_len filesz memsz) = true := by
  rcases (keel_elf_addr_range_valid_sound vaddr memsz).mp hr with ⟨_, _, _, hsum⟩
  refine (keel_elf_bss_zero_fill_safe_sound _ _ _ _ _).mpr ?_
  dsimp only [elf_bss_range_start, elf_bss_range_len]
  refine ⟨hr, hf, by omega, by omega, by omega, by omega⟩

-- End-to-End ELF -> x86_64/Sv39/AArch64 Page-Table W^X Bridge:
-- Mapping ANY validated `PT_LOAD` segment's `(PF_W, PF_X)` flags yields hardware W^X-safe PTEs on all 3 arches!
theorem keel_elf_valid_seg_maps_to_tri_arch_wx_leaf
    (vaddr paddr filesz memsz align flags pfn : Int) (user : Bool)
    (hseg : elf_load_seg_valid vaddr paddr filesz memsz align flags = true)
    (hpfn : pfn ≤ X64_PFN_MAX) :
    let w := (tautBand flags ELF_PF_W) != 0
    let x := (tautBand flags ELF_PF_X) != 0
    x64_raw_is_wx_safe (x64_make_leaf_raw pfn w x user) = true ∧
    a64_raw_is_wx_safe (a64_make_leaf_raw pfn w x user) = true ∧
    sv39_raw_is_wx_safe (sv39_make_leaf_raw pfn true w x user) = true := by
  have hwx_elf := (keel_elf_load_seg_valid_sound vaddr paddr filesz memsz align flags).mp hseg
  have hwx : ¬ (((tautBand flags ELF_PF_W != 0) = true) ∧ ((tautBand flags ELF_PF_X != 0) = true)) := by
    have h := hwx_elf.2.2.2.2.2.2
    dsimp only [elf_seg_maps_wx_safe, wx_policy_ok] at h
    rintro ⟨hw, hx⟩
    rw [hw, hx] at h
    cases h
  have htri := keel_tri_arch_wx_and_priv_return_parity pfn
    ((tautBand flags ELF_PF_W) != 0) ((tautBand flags ELF_PF_X) != 0) user 0 hpfn hwx
  exact ⟨htri.2.2.1, htri.2.1, htri.1⟩

-- OOP `ElfAddr` method exact definitional equivalence to verified pure kernels!
theorem keel_elf_addr_oop_methods_exact (va pa other fsz msz al fl wa wl : Int) :
    ElfAddr_range_valid va msz = elf_addr_range_valid va msz ∧
    ElfAddr_load_seg_valid va pa fsz msz al fl = elf_load_seg_valid va pa fsz msz al fl ∧
    ElfAddr_segs_disjoint va msz other wl = elf_load_segs_disjoint va msz other wl ∧
    ElfAddr_bss_start va fsz msz = elf_bss_range_start va fsz msz ∧
    ElfAddr_bss_zero_fill_safe va fsz msz wa wl = elf_bss_zero_fill_safe va fsz msz wa wl :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Negative controls: RWX segment, filesz>memsz, misaligned vaddr, overflow, overlap & bad BSS writes rejected!
theorem keel_elf_neg_rwx_segment_rejected :
    elf_seg_maps_wx_safe 7 = false ∧
    elf_seg_maps_wx_safe 3 = false ∧
    elf_seg_maps_wx_safe 5 = true ∧
    elf_seg_maps_wx_safe 6 = true ∧
    elf_load_seg_valid 537395200 537395200 4096 8192 4096 7 = false := by
  decide

theorem keel_elf_neg_filesz_gt_memsz_and_unaligned_rejected :
    elf_load_seg_valid 537395200 537395200 8192 4096 4096 6 = false ∧
    elf_load_seg_valid 537395201 537395200 4096 8192 4096 6 = false ∧
    elf_load_seg_valid 537395200 537395200 4096 8192 2048 6 = false := by
  decide

theorem keel_elf_neg_overflow_and_empty_range_rejected :
    elf_addr_range_valid 537395200 0 = false ∧
    elf_addr_range_valid X64_CANONICAL_LOW_MAX 4096 = false ∧
    elf_addr_range_valid (X64_CANONICAL_LOW_MAX + 1) 4096 = false := by
  decide

theorem keel_elf_neg_overlapping_segs_rejected :
    elf_load_segs_disjoint 537395200 8192 537399296 8192 = false ∧
    elf_load_segs_disjoint 537395200 8192 537403392 8192 = true := by
  decide

theorem keel_elf_neg_bss_file_corruption_and_overflow_rejected :
    elf_bss_zero_fill_safe 537395200 4096 8192 537395200 4096 = false ∧
    elf_bss_zero_fill_safe 537395200 4096 8192 537399295 1 = false ∧
    elf_bss_zero_fill_safe 537395200 4096 8192 537399296 4097 = false ∧
    elf_bss_zero_fill_safe 537395200 4096 8192 537399296 4096 = true := by
  decide

-- ============================================================================
-- 5. Algebraic Capability Lattice, IPC Grant, Scheduler & ELF Closure Laws
-- ============================================================================

-- Associativity of capability rights attenuation (meet-semilattice law)!
theorem keel_cap_attenuate_assoc (a b c : Int) :
    cap_attenuate_rights (cap_attenuate_rights a b) c =
      cap_attenuate_rights a (cap_attenuate_rights b c) := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases (BitVec.ofInt 64 a).getLsbD i <;>
    cases (BitVec.ofInt 64 b).getLsbD i <;>
    cases (BitVec.ofInt 64 c).getLsbD i <;>
    cases (BitVec.ofInt 64 63).getLsbD i <;> rfl

-- Self-attenuation equals 6-bit masking (`r & 63`).
theorem keel_cap_attenuate_self_eq_mask63 (r : Int) :
    cap_attenuate_rights r r = tautBand r 63 := by
  dsimp only [cap_attenuate_rights]
  apply taut_bv_band_eq_band
  simp only [taut_bv_ofInt_band, BitVec.and_self]

-- Antisymmetry of `cap_has_rights` on the 6-bit authority space `[0..63]` (true partial order!).
theorem keel_cap_has_rights_antisymm_6bit (a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 63) (hb : 0 ≤ b ∧ b ≤ 63)
    (hab : cap_has_rights a b = true) (hba : cap_has_rights b a = true) :
    a = b := by
  dsimp only [cap_has_rights] at hab hba
  have h1 : tautBand a b = b := beq_iff_eq.mp hab
  have h2 : tautBand b a = a := beq_iff_eq.mp hba
  have hcomm : tautBand a b = tautBand b a := by
    apply taut_bv_band_eq_band
    exact BitVec.and_comm _ _
  omega

-- Injectivity of `cap_pack_meta` on valid `(valid, kind ∈ [0..255], rights ∈ [0..63])`!
theorem keel_cap_pack_meta_injective (v1 v2 : Bool) (k1 k2 r1 r2 : Int)
    (hk1 : 0 ≤ k1 ∧ k1 ≤ 255) (hk2 : 0 ≤ k2 ∧ k2 ≤ 255)
    (hr1 : 0 ≤ r1 ∧ r1 ≤ 63) (hr2 : 0 ≤ r2 ∧ r2 ≤ 63)
    (heq : cap_pack_meta v1 k1 r1 = cap_pack_meta v2 k2 r2) :
    v1 = v2 ∧ k1 = k2 ∧ r1 = r2 := by
  have hv : v1 = v2 := by
    rw [← keel_cap_pack_unpack_valid v1 k1 r1, heq, keel_cap_pack_unpack_valid v2 k2 r2]
  have hk_raw : tautBand k1 255 = tautBand k2 255 := by
    rw [← keel_cap_pack_unpack_kind v1 k1 r1, heq, keel_cap_pack_unpack_kind v2 k2 r2]
  have hr_raw : tautBand r1 63 = tautBand r2 63 := by
    rw [← keel_cap_pack_unpack_rights v1 k1 r1, heq, keel_cap_pack_unpack_rights v2 k2 r2]
  have hbm8 : ∀ x, 0 ≤ x ∧ x ≤ 255 → tautBand x 255 = x := by
    intro x hx
    apply taut_bv_band_eq_int x 255 x (by omega)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    have hm : (BitVec.ofInt 64 255).getLsbD i = decide (i < 8) := taut_bv_mask_getLsbD 8 i (by omega)
    rw [hm]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, taut_bv_getLsbD_ofInt_zero x 8 i (by omega) (by omega) (by omega)]
  have hbm6 : ∀ x, 0 ≤ x ∧ x ≤ 63 → tautBand x 63 = x := by
    intro x hx
    apply taut_bv_band_eq_int x 63 x (by omega)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and]
    have hm : (BitVec.ofInt 64 63).getLsbD i = decide (i < 6) := taut_bv_mask_getLsbD 6 i (by omega)
    rw [hm]
    by_cases h6 : i < 6
    · simp [h6]
    · simp [h6, taut_bv_getLsbD_ofInt_zero x 6 i (by omega) (by omega) (by omega)]
  rw [hbm8 k1 hk1, hbm8 k2 hk2] at hk_raw
  rw [hbm6 r1 hr1, hbm6 r2 hr2] at hr_raw
  exact ⟨hv, hk_raw, hr_raw⟩

-- IPC grant with zero mask ALWAYS yields zero rights!
theorem keel_ipc_grant_zero_mask_yields_zero (ep_rights cap_rights : Int) :
    cap_ipc_grant_rights ep_rights cap_rights 0 = 0 := by
  dsimp only [cap_ipc_grant_rights]
  split
  · rfl
  · exact keel_cap_attenuate_zero_mask cap_rights

-- IPC grant idempotence under repeated identical grant mask (when intermediate cap keeps GRANT)!
theorem keel_ipc_grant_idempotent_mask (ep_rights cap_rights mask : Int)
    (hgrant : cap_has_rights (cap_ipc_grant_rights ep_rights cap_rights mask) RIGHT_GRANT = true) :
    cap_ipc_grant_rights ep_rights (cap_ipc_grant_rights ep_rights cap_rights mask) mask =
      cap_ipc_grant_rights ep_rights cap_rights mask := by
  dsimp only [cap_ipc_grant_rights] at hgrant ⊢
  by_cases hbad :
      ¬ (cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT) = true) ∨
        ¬ (cap_has_rights cap_rights RIGHT_GRANT = true)
  · simp only [hbad, ite_true] at hgrant
    exfalso
    exact (by decide : cap_has_rights 0 RIGHT_GRANT ≠ true) hgrant
  · simp only [hbad, ite_false] at hgrant ⊢
    have hep : cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT) = true := by
      cases hc : cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT)
      · exfalso; exact hbad (Or.inl (by simp [hc]))
      · rfl
    have hok2 : ¬ ((¬ (cap_has_rights ep_rights (tautBor RIGHT_SEND RIGHT_GRANT) = true)) ∨
        (¬ (cap_has_rights (cap_attenuate_rights cap_rights mask) RIGHT_GRANT = true))) := by
      rintro (h1 | h2)
      · exact h1 hep
      · exact h2 hgrant
    simp only [hok2, ite_false]
    exact keel_cap_attenuate_idempotent cap_rights mask

-- Admission gate implies sender owns BOTH endpoint & payload caps within valid task bounds `[0..15]`!
theorem keel_ipc_grant_allowed_implies_valid_owners
    (ep_valid : Bool) (ep_owner sender_tid ep_rights : Int)
    (cap_valid : Bool) (cap_owner cap_rights : Int) (dst_free : Bool)
    (h : cap_ipc_grant_allowed ep_valid ep_owner sender_tid ep_rights
      cap_valid cap_owner cap_rights dst_free = true) :
    ep_owner = sender_tid ∧ cap_owner = sender_tid ∧ sender_tid < 16 := by
  rcases (keel_cap_ipc_grant_allowed_sound ep_valid ep_owner sender_tid ep_rights
    cap_valid cap_owner cap_rights dst_free).mp h with ⟨_, heo, _, _, hco, _, _⟩
  have h1 := (keel_cap_owner_scoped_sound ep_owner sender_tid).mp heo
  have h2 := (keel_cap_owner_scoped_sound cap_owner sender_tid).mp hco
  omega

-- Round-robin full cycle periodicity: `count` steps return to exact starting task!
theorem keel_sched_rr_full_cycle_returns (count cur : Int)
    (hc : count > 0 ∧ count ≤ 16) (hcur : 0 ≤ cur ∧ cur < count) :
    rrStepN count count.toNat cur = cur := by
  have hpos : count.toNat ≥ 1 := by omega
  have hsplit : count.toNat = (count.toNat - 1) + 1 := by omega
  rw [hsplit]
  dsimp only [rrStepN]
  have hnext := keel_sched_rr_bounds cur count ⟨⟨hc, hcur.1⟩, hcur.2⟩
  by_cases h1 : count = 1
  · subst h1
    have h0 : (1 : Int).toNat - 1 = 0 := by decide
    rw [h0]
    dsimp only [rrStepN, sched_advance_rr]
    omega
  · have hd : sched_rr_fair_turn_distance (sched_advance_rr cur count) cur count = ((count.toNat - 1 : Nat) : Int) := by
      dsimp only [sched_rr_fair_turn_distance, sched_advance_rr]
      split <;> split <;> omega
    exact keel_sched_rr_reaches_in_exact_distance count hc (count.toNat - 1) (sched_advance_rr cur count) cur hnext hcur hd

-- Zero wait leaves base priority completely unchanged!
theorem keel_sched_epoch_zero_wait_eq_prio (prio max_boost : Int) (hb : 0 ≤ max_boost) :
    sched_epoch_prio_key prio 0 max_boost = prio := by
  dsimp only [sched_epoch_prio_key]
  simp only [hb, ite_true]
  omega

-- Saturated waiting epochs cap strictly at `prio + max_boost` (no unbounded priority inflation!).
theorem keel_sched_epoch_wait_saturates (prio wait max_boost : Int) (hw : max_boost ≤ wait) :
    sched_epoch_prio_key prio wait max_boost = prio + max_boost := by
  dsimp only [sched_epoch_prio_key]
  split <;> omega

-- Valid ELF load segment implies non-empty canonical ranges AND W^X (`PF_W = 0 ∨ PF_X = 0`)!
theorem keel_elf_load_seg_valid_implies_nonempty_wx (va pa fsz msz al fl : Int)
    (h : elf_load_seg_valid va pa fsz msz al fl = true) :
    msz > 0 ∧ va + msz ≤ X64_CANONICAL_LOW_MAX ∧ pa + msz ≤ X64_CANONICAL_LOW_MAX ∧
    (tautBand fl ELF_PF_W = 0 ∨ tautBand fl ELF_PF_X = 0) := by
  rcases (keel_elf_load_seg_valid_sound va pa fsz msz al fl).mp h with
    ⟨_, hva, hpa, _, _, _, hwx⟩
  have hva' := (keel_elf_addr_range_valid_sound va msz).mp hva
  have hpa' := (keel_elf_addr_range_valid_sound pa msz).mp hpa
  refine ⟨hva'.1, hva'.2.2.2, hpa'.2.2.2, ?_⟩
  dsimp only [elf_seg_maps_wx_safe, wx_policy_ok] at hwx
  by_cases hw : tautBand fl ELF_PF_W = 0
  · left; exact hw
  · right
    by_cases hx : tautBand fl ELF_PF_X = 0
    · exact hx
    · exfalso
      have hwb : (tautBand fl ELF_PF_W != 0) = true := bne_iff_ne.mpr hw
      have hxb : (tautBand fl ELF_PF_X != 0) = true := bne_iff_ne.mpr hx
      rw [hwb, hxb] at hwx
      cases hwx

-- Zero-length write at `bss_start` is always safe for any valid segment!
theorem keel_elf_bss_empty_write_at_start_safe (va fsz msz : Int)
    (h0_va : 0 ≤ va) (h0_f : 0 ≤ fsz)
    (hr : elf_addr_range_valid va msz = true) (hf : fsz ≤ msz) :
    elf_bss_zero_fill_safe va fsz msz (elf_bss_range_start va fsz msz) 0 = true := by
  rcases (keel_elf_addr_range_valid_sound va msz).mp hr with ⟨_, _, _, hsum⟩
  refine (keel_elf_bss_zero_fill_safe_sound _ _ _ _ _).mpr ?_
  dsimp only [elf_bss_range_start]
  refine ⟨hr, hf, by omega, by omega, by omega, by omega⟩

-- Subrange monotonicity: any sub-interval `[wa2, wa2 + wl2) ⊆ [wa1, wa1 + wl1)` of a safe BSS write is safe!
theorem keel_elf_bss_zero_fill_subrange_safe
    (va fsz msz wa1 wl1 wa2 wl2 : Int)
    (h0_va : 0 ≤ va) (h0_f : 0 ≤ fsz) (h0_wl2 : 0 ≤ wl2)
    (hsafe : elf_bss_zero_fill_safe va fsz msz wa1 wl1 = true)
    (hlo : wa1 ≤ wa2) (hhi : wa2 + wl2 ≤ wa1 + wl1) :
    elf_bss_zero_fill_safe va fsz msz wa2 wl2 = true := by
  rcases (keel_elf_bss_zero_fill_safe_sound va fsz msz wa1 wl1).mp hsafe with
    ⟨hr, hf, _, _, h1_lo, h1_hi⟩
  rcases (keel_elf_addr_range_valid_sound va msz).mp hr with ⟨_, _, _, hsum⟩
  refine (keel_elf_bss_zero_fill_safe_sound va fsz msz wa2 wl2).mpr ?_
  refine ⟨hr, hf, by omega, by omega, by omega, by omega⟩

-- ============================================================================
-- 6. Kernel Arena Word Layout Bounds, Injectivity & Global Spatial Disjointness
-- ============================================================================

-- Pinned to `core/cap.taut::cap_slot_word`
theorem keel_cap_slot_word_bounds (slot field : Int)
    (hs : 0 ≤ slot ∧ slot < MAX_CAPS) (hf : 0 ≤ field ∧ field < CAP_STRIDE) :
    cap_slot_word slot field = CAP_TABLE_OFF + slot * CAP_STRIDE + field ∧
    8 ≤ cap_slot_word slot field ∧ cap_slot_word slot field < 264 := by
  dsimp only [cap_slot_word, CAP_TABLE_OFF, CAP_STRIDE, MAX_CAPS] at hs hf ⊢
  omega

-- Pinned to `kernel/ipc.taut::task_word`
theorem keel_ipc_task_word_bounds (tid field : Int)
    (ht : 0 ≤ tid ∧ tid < MAX_TASKS) (hf : 0 ≤ field ∧ field < TASK_STRIDE) :
    task_word tid field = TASK_TABLE_OFF + tid * TASK_STRIDE + field ∧
    264 ≤ task_word tid field ∧ task_word tid field < 392 := by
  dsimp only [task_word, TASK_TABLE_OFF, TASK_STRIDE, MAX_TASKS] at ht hf ⊢
  omega

-- Pinned to `kernel/ipc.taut::ep_word`
theorem keel_ipc_ep_word_bounds (ep_id field : Int)
    (he : 0 ≤ ep_id ∧ ep_id < 16) (hf : 0 ≤ field ∧ field < EP_STRIDE) :
    ep_word ep_id field = EP_TABLE_OFF + ep_id * EP_STRIDE + field ∧
    392 ≤ ep_word ep_id field ∧ ep_word ep_id field < 520 := by
  dsimp only [ep_word, EP_TABLE_OFF, EP_STRIDE] at hf ⊢
  omega

-- Pinned to `kernel/ipc.taut::task_pending_ep_word`
theorem keel_ipc_task_pending_ep_word_bounds (tid : Int)
    (ht : 0 ≤ tid ∧ tid < MAX_TASKS) :
    task_pending_ep_word tid = TASK_PENDING_EP_OFF + tid ∧
    520 ≤ task_pending_ep_word tid ∧ task_pending_ep_word tid < 536 := by
  dsimp only [task_pending_ep_word, TASK_PENDING_EP_OFF, MAX_TASKS] at ht ⊢
  omega

-- Pinned to `core/sched_ctx.taut::sched_ctx_word`
theorem keel_sched_ctx_word_bounds (ctx_idx field : Int)
    (hc : 0 ≤ ctx_idx ∧ ctx_idx < MAX_SCHED_CTXS) (hf : 0 ≤ field ∧ field < SCHED_CTX_STRIDE) :
    sched_ctx_word ctx_idx field = SCHED_CTX_TABLE_OFF + ctx_idx * SCHED_CTX_STRIDE + field ∧
    552 ≤ sched_ctx_word ctx_idx field ∧ sched_ctx_word ctx_idx field < 632 := by
  dsimp only [sched_ctx_word, SCHED_CTX_TABLE_OFF, SCHED_CTX_STRIDE, MAX_SCHED_CTXS] at hc hf ⊢
  omega

-- Pinned to `core/driver_cap.taut::drv_mmio_word`
theorem keel_drv_mmio_word_bounds (slot field : Int)
    (hs : 0 ≤ slot ∧ slot < 8) (hf : 0 ≤ field ∧ field < DRV_MMIO_STRIDE) :
    drv_mmio_word slot field = DRV_MMIO_TABLE_OFF + slot * DRV_MMIO_STRIDE + field ∧
    704 ≤ drv_mmio_word slot field ∧ drv_mmio_word slot field < 752 := by
  dsimp only [drv_mmio_word, DRV_MMIO_TABLE_OFF, DRV_MMIO_STRIDE] at hf ⊢
  omega

-- Pinned to `core/driver_cap.taut::drv_irq_word`
theorem keel_drv_irq_word_bounds (slot field : Int)
    (hs : 0 ≤ slot ∧ slot < 8) (hf : 0 ≤ field ∧ field < DRV_IRQ_STRIDE) :
    drv_irq_word slot field = DRV_IRQ_TABLE_OFF + slot * DRV_IRQ_STRIDE + field ∧
    752 ≤ drv_irq_word slot field ∧ drv_irq_word slot field < 800 := by
  dsimp only [drv_irq_word, DRV_IRQ_TABLE_OFF, DRV_IRQ_STRIDE] at hf ⊢
  omega

-- Pinned to `core/driver_cap.taut::drv_dev_word`
theorem keel_drv_dev_word_bounds (reg_idx : Int)
    (hr : 0 ≤ reg_idx ∧ reg_idx < 16) :
    drv_dev_word reg_idx = DRV_DEV_STATE_OFF + reg_idx ∧
    800 ≤ drv_dev_word reg_idx ∧ drv_dev_word reg_idx < 816 := by
  dsimp only [drv_dev_word, DRV_DEV_STATE_OFF]
  omega

-- Pinned to `core/smp.taut::smp_lock_word`
theorem keel_smp_lock_word_bounds (lock_idx field : Int)
    (hl : 0 ≤ lock_idx ∧ lock_idx < 4) (hf : 0 ≤ field ∧ field < SMP_LOCK_STRIDE) :
    smp_lock_word lock_idx field = SMP_LOCK_TABLE_OFF + lock_idx * SMP_LOCK_STRIDE + field ∧
    816 ≤ smp_lock_word lock_idx field ∧ smp_lock_word lock_idx field < 824 := by
  dsimp only [smp_lock_word, SMP_LOCK_TABLE_OFF, SMP_LOCK_STRIDE] at hf ⊢
  omega

-- Pinned to `core/smp.taut::smp_tlb_state_word`
theorem keel_smp_tlb_state_word_bounds (field : Int)
    (hf : 0 ≤ field ∧ field < 8) :
    smp_tlb_state_word field = SMP_TLB_STATE_OFF + field ∧
    824 ≤ smp_tlb_state_word field ∧ smp_tlb_state_word field < 832 := by
  dsimp only [smp_tlb_state_word, SMP_TLB_STATE_OFF]
  omega

-- Pinned to `core/smp.taut::smp_tlb_core_word`
theorem keel_smp_tlb_core_word_bounds (core_idx : Int)
    (hc : 0 ≤ core_idx ∧ core_idx < 8) :
    smp_tlb_core_word core_idx = SMP_TLB_CORES_OFF + core_idx ∧
    832 ≤ smp_tlb_core_word core_idx ∧ smp_tlb_core_word core_idx < 840 := by
  dsimp only [smp_tlb_core_word, SMP_TLB_CORES_OFF]
  omega

-- Strided-table injectivity across all 7 multi-field kernel arena tables (zero intra-table aliasing)!
theorem keel_cap_slot_word_injective (s1 f1 s2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < CAP_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < CAP_STRIDE)
    (heq : cap_slot_word s1 f1 = cap_slot_word s2 f2) : s1 = s2 ∧ f1 = f2 := by
  dsimp only [cap_slot_word, CAP_TABLE_OFF, CAP_STRIDE] at hf1 hf2 heq; omega

theorem keel_ipc_task_word_injective (t1 f1 t2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < TASK_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < TASK_STRIDE)
    (heq : task_word t1 f1 = task_word t2 f2) : t1 = t2 ∧ f1 = f2 := by
  dsimp only [task_word, TASK_TABLE_OFF, TASK_STRIDE] at hf1 hf2 heq; omega

theorem keel_ipc_ep_word_injective (e1 f1 e2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < EP_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < EP_STRIDE)
    (heq : ep_word e1 f1 = ep_word e2 f2) : e1 = e2 ∧ f1 = f2 := by
  dsimp only [ep_word, EP_TABLE_OFF, EP_STRIDE] at hf1 hf2 heq; omega

theorem keel_sched_ctx_word_injective (c1 f1 c2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < SCHED_CTX_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < SCHED_CTX_STRIDE)
    (heq : sched_ctx_word c1 f1 = sched_ctx_word c2 f2) : c1 = c2 ∧ f1 = f2 := by
  dsimp only [sched_ctx_word, SCHED_CTX_TABLE_OFF, SCHED_CTX_STRIDE] at hf1 hf2 heq; omega

theorem keel_drv_mmio_word_injective (s1 f1 s2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < DRV_MMIO_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < DRV_MMIO_STRIDE)
    (heq : drv_mmio_word s1 f1 = drv_mmio_word s2 f2) : s1 = s2 ∧ f1 = f2 := by
  dsimp only [drv_mmio_word, DRV_MMIO_TABLE_OFF, DRV_MMIO_STRIDE] at hf1 hf2 heq; omega

theorem keel_drv_irq_word_injective (s1 f1 s2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < DRV_IRQ_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < DRV_IRQ_STRIDE)
    (heq : drv_irq_word s1 f1 = drv_irq_word s2 f2) : s1 = s2 ∧ f1 = f2 := by
  dsimp only [drv_irq_word, DRV_IRQ_TABLE_OFF, DRV_IRQ_STRIDE] at hf1 hf2 heq; omega

theorem keel_smp_lock_word_injective (l1 f1 l2 f2 : Int)
    (hf1 : 0 ≤ f1 ∧ f1 < SMP_LOCK_STRIDE) (hf2 : 0 ≤ f2 ∧ f2 < SMP_LOCK_STRIDE)
    (heq : smp_lock_word l1 f1 = smp_lock_word l2 f2) : l1 = l2 ∧ f1 = f2 := by
  dsimp only [smp_lock_word, SMP_LOCK_TABLE_OFF, SMP_LOCK_STRIDE] at hf1 hf2 heq; omega

-- Global Inter-Subsystem Kernel Arena Monotonic Spatial Separation:
-- `cap_table < task_table < ep_table < task_pending_ep < sched_ctx < drv_mmio < drv_irq < drv_dev < smp_lock < smp_tlb_state < smp_tlb_cores`!
theorem keel_arena_cap_task_ep_disjoint
    (cs cf tid tf eid ef ptk : Int)
    (hcs : 0 ≤ cs ∧ cs < MAX_CAPS) (hcf : 0 ≤ cf ∧ cf < CAP_STRIDE)
    (htid : 0 ≤ tid ∧ tid < MAX_TASKS) (htf : 0 ≤ tf ∧ tf < TASK_STRIDE)
    (heid : 0 ≤ eid ∧ eid < 16) (hef : 0 ≤ ef ∧ ef < EP_STRIDE)
    (hptk : 0 ≤ ptk ∧ ptk < MAX_TASKS) :
    cap_slot_word cs cf < task_word tid tf ∧
    task_word tid tf < ep_word eid ef ∧
    ep_word eid ef < task_pending_ep_word ptk := by
  have h1 := keel_cap_slot_word_bounds cs cf hcs hcf
  have h2 := keel_ipc_task_word_bounds tid tf htid htf
  have h3 := keel_ipc_ep_word_bounds eid ef heid hef
  have h4 := keel_ipc_task_pending_ep_word_bounds ptk hptk
  omega

theorem keel_arena_ipc_sched_drv_smp_disjoint
    (ptk sc sf ms mf qs qf dr lk lf ts tc : Int)
    (hptk : 0 ≤ ptk ∧ ptk < MAX_TASKS)
    (hsc : 0 ≤ sc ∧ sc < MAX_SCHED_CTXS) (hsf : 0 ≤ sf ∧ sf < SCHED_CTX_STRIDE)
    (hms : 0 ≤ ms ∧ ms < 8) (hmf : 0 ≤ mf ∧ mf < DRV_MMIO_STRIDE)
    (hqs : 0 ≤ qs ∧ qs < 8) (hqf : 0 ≤ qf ∧ qf < DRV_IRQ_STRIDE)
    (hdr : 0 ≤ dr ∧ dr < 16)
    (hlk : 0 ≤ lk ∧ lk < 4) (hlf : 0 ≤ lf ∧ lf < SMP_LOCK_STRIDE)
    (hts : 0 ≤ ts ∧ ts < 8) (htc : 0 ≤ tc ∧ tc < 8) :
    task_pending_ep_word ptk < sched_ctx_word sc sf ∧
    sched_ctx_word sc sf < drv_mmio_word ms mf ∧
    drv_mmio_word ms mf < drv_irq_word qs qf ∧
    drv_irq_word qs qf < drv_dev_word dr ∧
    drv_dev_word dr < smp_lock_word lk lf ∧
    smp_lock_word lk lf < smp_tlb_state_word ts ∧
    smp_tlb_state_word ts < smp_tlb_core_word tc := by
  have h1 := keel_ipc_task_pending_ep_word_bounds ptk hptk
  have h2 := keel_sched_ctx_word_bounds sc sf hsc hsf
  have h3 := keel_drv_mmio_word_bounds ms mf hms hmf
  have h4 := keel_drv_irq_word_bounds qs qf hqs hqf
  have h5 := keel_drv_dev_word_bounds dr hdr
  have h6 := keel_smp_lock_word_bounds lk lf hlk hlf
  have h7 := keel_smp_tlb_state_word_bounds ts hts
  have h8 := keel_smp_tlb_core_word_bounds tc htc
  omega

-- ============================================================================
-- 7. CDT Metadata & Delegation, Driver IRQ, Ring Ordering & ROMFS Disjointness
-- ============================================================================

-- Pinned to `core/cdt.taut::cdt_state_from_raw`
theorem keel_cdt_state_from_raw_exact (raw : Int) :
    cdt_state_from_raw 0 = CdtNodeState.Free ∧
    cdt_state_from_raw 1 = CdtNodeState.Active ∧
    cdt_state_from_raw 2 = CdtNodeState.Revoked ∧
    (raw ≠ 1 ∧ raw ≠ 2 → cdt_state_from_raw raw = CdtNodeState.Free) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨h1, h2⟩
  dsimp only [cdt_state_from_raw]
  simp [h1, h2]

-- Pinned to `core/cdt.taut::cdt_meta_state`
theorem keel_cdt_meta_state_exact (m : Int) :
    cdt_meta_state m = cdt_state_from_raw (tautBand m 3) :=
  rfl

-- Pinned to `core/cdt.taut::cdt_meta_rights`
theorem keel_cdt_meta_rights_exact (m : Int) :
    cdt_meta_rights m = tautBand (tautUshr m 2) 63 ∧
    0 ≤ cdt_meta_rights m ∧ cdt_meta_rights m ≤ 63 :=
  ⟨rfl, iso_band_nonneg_le _ 63 (by omega)⟩

-- Pinned to `core/cdt.taut::cdt_meta_depth`
theorem keel_cdt_meta_depth_exact (m : Int) :
    cdt_meta_depth m = tautBand (tautUshr m 8) 7 ∧
    0 ≤ cdt_meta_depth m ∧ cdt_meta_depth m ≤ 7 :=
  ⟨rfl, iso_band_nonneg_le _ 7 (by omega)⟩

-- CDT bitfield pack/unpack exact roundtrip: packing `(state, depth, rights)` recovers ALL 3 fields cleanly!
theorem keel_cdt_pack_unpack_state (st : CdtNodeState) (depth rights : Int)
    (hd : 0 ≤ depth ∧ depth ≤ 7) (hr : 0 ≤ rights ∧ rights ≤ 63) :
    cdt_meta_state (cdt_pack_meta st depth rights) = st :=
  (keel_cdt_pack_unpack_exact st depth rights hd hr).1

theorem keel_cdt_pack_unpack_rights (st : CdtNodeState) (depth rights : Int)
    (hd : 0 ≤ depth ∧ depth ≤ 7) (hr : 0 ≤ rights ∧ rights ≤ 63) :
    cdt_meta_rights (cdt_pack_meta st depth rights) = rights :=
  (keel_cdt_pack_unpack_exact st depth rights hd hr).2.1

theorem keel_cdt_pack_unpack_depth (st : CdtNodeState) (depth rights : Int)
    (hd : 0 ≤ depth ∧ depth ≤ 7) (hr : 0 ≤ rights ∧ rights ≤ 63) :
    cdt_meta_depth (cdt_pack_meta st depth rights) = depth :=
  (keel_cdt_pack_unpack_exact st depth rights hd hr).2.2

-- CDT capability delegation non-amplification & idempotence (`cdt_derive_child_rights`)!
theorem keel_cdt_derive_non_amplifying (parent req : Int) :
    cap_has_rights parent (cdt_derive_child_rights parent req) = true ∧
    cap_has_rights req (cdt_derive_child_rights parent req) = true :=
  ⟨keel_cap_attenuate_subset_parent parent req, keel_cap_attenuate_subset_mask parent req⟩

theorem keel_cdt_derive_idempotent (parent req : Int) :
    cdt_derive_child_rights (cdt_derive_child_rights parent req) req =
      cdt_derive_child_rights parent req :=
  keel_cap_attenuate_idempotent parent req

theorem keel_cdt_derive_transitive_subset (root mid_mask leaf_mask : Int) :
    cap_has_rights root (cdt_derive_child_rights (cdt_derive_child_rights root mid_mask) leaf_mask) = true := by
  dsimp only [cdt_derive_child_rights]
  rw [keel_cap_attenuate_assoc]
  exact keel_cap_attenuate_subset_parent root (cap_attenuate_rights mid_mask leaf_mask)

-- Pinned to `core/driver_cap.taut::drv_irq_state_from_raw`
theorem keel_drv_irq_state_from_raw_exact (raw : Int) :
    drv_irq_state_from_raw 0 = IrqAckState.Unbound ∧
    drv_irq_state_from_raw 1 = IrqAckState.Armed ∧
    drv_irq_state_from_raw 2 = IrqAckState.PendingAck ∧
    drv_irq_state_from_raw 3 = IrqAckState.Revoked ∧
    (raw ≠ 1 ∧ raw ≠ 2 ∧ raw ≠ 3 → drv_irq_state_from_raw raw = IrqAckState.Unbound) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨h1, h2, h3⟩
  dsimp only [drv_irq_state_from_raw]
  simp [h1, h2, h3]

-- Pinned to `core/driver_cap.taut::drv_irq_state_is_live`
theorem keel_drv_irq_state_is_live_exact (st : IrqAckState) :
    drv_irq_state_is_live st = true ↔ (st = IrqAckState.Armed ∨ st = IrqAckState.PendingAck) := by
  cases st <;> decide

theorem keel_drv_irq_revoked_and_unbound_dead :
    drv_irq_state_is_live IrqAckState.Unbound = false ∧
    drv_irq_state_is_live IrqAckState.Revoked = false := by
  decide

-- Pinned to `core/ring.taut::ring_pos32`
theorem keel_ring_pos32_bounds (cursor : Int) :
    ring_pos32 cursor = tautBand cursor RING_POS_MAX ∧
    0 ≤ ring_pos32 cursor ∧ ring_pos32 cursor ≤ RING_POS_MAX := by
  refine ⟨rfl, ?_⟩
  dsimp only [ring_pos32, RING_POS_MAX]
  exact iso_band_nonneg_le cursor 4294967295 (by omega)

-- Pinned to `core/ring.taut::ring_ht_ordered`
theorem keel_ring_ht_ordered_sound (head tail : Int) :
    ring_ht_ordered head tail = true ↔
      (head ≤ tail ∧ tail ≤ RING_CURSOR_MAX ∧ tail - head ≤ 16) := by
  dsimp only [ring_ht_ordered]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

-- Pinned to `core/ring.taut::ring_cursors_ordered`
theorem keel_ring_cursors_ordered_sound (head tail claim : Int) :
    ring_cursors_ordered head tail claim = true ↔
      (head ≤ tail ∧ tail ≤ claim ∧ claim ≤ RING_CURSOR_MAX ∧
       tail - head ≤ 16 ∧ claim - head ≤ 16) := by
  dsimp only [ring_cursors_ordered]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem keel_ring_cursors_ordered_implies_ht_and_inflight_bounded (head tail claim : Int)
    (h : ring_cursors_ordered head tail claim = true) :
    ring_ht_ordered head tail = true ∧ 0 ≤ claim - tail ∧ claim - tail ≤ 16 := by
  rcases (keel_ring_cursors_ordered_sound head tail claim).mp h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨(keel_ring_ht_ordered_sound head tail).mpr ⟨h1, by omega, h4⟩, by omega, by omega⟩

-- Pinned to `core/romfs.taut::romfs_entry_{name,data}_{off,len}`
theorem keel_romfs_entry_name_off_exact :
    romfs_entry_name_off 0 = 0 ∧ romfs_entry_name_off 1 = 20 ∧
    romfs_entry_name_off 2 = 34 ∧ romfs_entry_name_off 3 = 56 := by
  decide

theorem keel_romfs_entry_name_len_exact :
    romfs_entry_name_len 0 = 6 ∧ romfs_entry_name_len 1 = 3 ∧
    romfs_entry_name_len 2 = 3 ∧ romfs_entry_name_len 3 = 3 := by
  decide

theorem keel_romfs_entry_data_off_exact :
    romfs_entry_data_off 0 = 6 ∧ romfs_entry_data_off 1 = 23 ∧
    romfs_entry_data_off 2 = 37 ∧ romfs_entry_data_off 3 = 59 := by
  decide

theorem keel_romfs_entry_data_len_exact :
    romfs_entry_data_len 0 = 14 ∧ romfs_entry_data_len 1 = 11 ∧
    romfs_entry_data_len 2 = 19 ∧ romfs_entry_data_len 3 = 13 := by
  decide

-- Exact contiguous non-overlapping ROMFS `.rodata` layout across all 4 embedded assets (`[0..72)`)!
theorem keel_romfs_all_entries_disjoint_and_contiguous :
    romfs_entry_name_off 0 + romfs_entry_name_len 0 = romfs_entry_data_off 0 ∧
    romfs_entry_data_off 0 + romfs_entry_data_len 0 = romfs_entry_name_off 1 ∧
    romfs_entry_name_off 1 + romfs_entry_name_len 1 = romfs_entry_data_off 1 ∧
    romfs_entry_data_off 1 + romfs_entry_data_len 1 = romfs_entry_name_off 2 ∧
    romfs_entry_name_off 2 + romfs_entry_name_len 2 = romfs_entry_data_off 2 ∧
    romfs_entry_data_off 2 + romfs_entry_data_len 2 = romfs_entry_name_off 3 ∧
    romfs_entry_name_off 3 + romfs_entry_name_len 3 = romfs_entry_data_off 3 ∧
    romfs_entry_data_off 3 + romfs_entry_data_len 3 = 72 := by
  decide

-- ============================================================================
-- 8. SMP TLB Core-Mask Boolean Algebra & IPC Conservation Invariants
-- ============================================================================

-- Pinned to `core/smp.taut::tlb_mask_has_core`
theorem keel_tlb_mask_has_core_exact (mask cid : Int) (hcid : 0 ≤ cid ∧ cid < 8) :
    tlb_mask_has_core mask cid = ((tautBand mask (tautShl 1 cid)) != 0) := by
  have hcases : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 ∨ cid = 4 ∨ cid = 5 ∨ cid = 6 ∨ cid = 7 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [tlb_mask_has_core]; rfl)

-- Pinned to `core/smp.taut::tlb_mask_with_core`
theorem keel_tlb_mask_with_core_exact (mask cid : Int) (hcid : 0 ≤ cid ∧ cid < 8) :
    tlb_mask_with_core mask cid = tautBor mask (tautShl 1 cid) := by
  have hcases : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 ∨ cid = 4 ∨ cid = 5 ∨ cid = 6 ∨ cid = 7 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [tlb_mask_with_core]; rfl)

-- Pinned to `core/smp.taut::tlb_mask_is_subset`
theorem keel_tlb_mask_is_subset_exact (sub sup : Int) :
    tlb_mask_is_subset sub sup = true ↔
      (BitVec.ofInt 64 sub &&& ~~~(BitVec.ofInt 64 sup) = 0#64) := by
  dsimp only [tlb_mask_is_subset]
  rw [beq_iff_eq, iso_band_zero_iff, iso_bv_ofInt_not]

-- Setting a core bit in a TLB shootdown mask guarantees `tlb_mask_has_core = true`!
theorem keel_tlb_mask_with_core_sets_bit (mask cid : Int) (hcid : 0 ≤ cid ∧ cid < 8) :
    tlb_mask_has_core (tlb_mask_with_core mask cid) cid = true := by
  rw [keel_tlb_mask_has_core_exact _ cid hcid, keel_tlb_mask_with_core_exact mask cid hcid]
  rw [bne_iff_ne]
  intro hz
  have hbv := (iso_band_zero_iff _ _).mp hz
  rw [taut_bv_ofInt_bor] at hbv
  have hbit : ((BitVec.ofInt 64 mask ||| BitVec.ofInt 64 (tautShl 1 cid)) &&&
      BitVec.ofInt 64 (tautShl 1 cid)).getLsbD cid.toNat = false := by
    rw [hbv]; simp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit
  have h1 : (BitVec.ofInt 64 (tautShl 1 cid)).getLsbD cid.toNat = true := by
    have hcases : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 ∨ cid = 4 ∨ cid = 5 ∨ cid = 6 ∨ cid = 7 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [h1, Bool.or_true, Bool.and_true] at hbit
  cases hbit

-- `tlb_mask_is_subset` is a true partial order on 8-bit core masks `[0..255]` (reflexive, transitive, antisymmetric)!
theorem keel_tlb_mask_subset_refl (m : Int) :
    tlb_mask_is_subset m m = true := by
  rw [keel_tlb_mask_is_subset_exact]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases (BitVec.ofInt 64 m).getLsbD i <;> rfl

theorem keel_tlb_mask_subset_trans (a b c : Int)
    (hab : tlb_mask_is_subset a b = true) (hbc : tlb_mask_is_subset b c = true) :
    tlb_mask_is_subset a c = true := by
  rw [keel_tlb_mask_is_subset_exact] at hab hbc ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun bv => bv.getLsbD i) hab
  have h2 := congrArg (fun bv => bv.getLsbD i) hbc
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h1 h2 ⊢
  cases ha : (BitVec.ofInt 64 a).getLsbD i <;>
    cases hb : (BitVec.ofInt 64 b).getLsbD i <;>
    cases hc : (BitVec.ofInt 64 c).getLsbD i <;> simp_all

theorem keel_tlb_mask_subset_antisymm_8bit (a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255)
    (hab : tlb_mask_is_subset a b = true) (hba : tlb_mask_is_subset b a = true) :
    a = b := by
  rw [keel_tlb_mask_is_subset_exact] at hab hba
  have hbv : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun bv => bv.getLsbD i) hab
    have h2 := congrArg (fun bv => bv.getLsbD i) hba
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h1 h2
    cases ha' : (BitVec.ofInt 64 a).getLsbD i <;>
      cases hb' : (BitVec.ofInt 64 b).getLsbD i <;> simp_all
  have hto := congrArg BitVec.toInt hbv
  rw [taut_ofInt_toInt_signed a (by omega), taut_ofInt_toInt_signed b (by omega)] at hto
  exact hto

theorem keel_tlb_mask_zero_subset_all (m : Int) :
    tlb_mask_is_subset 0 m = true := by
  rw [keel_tlb_mask_is_subset_exact]
  simp

theorem keel_tlb_mask_subset_preserved_by_with_core (m cid : Int) (hcid : 0 ≤ cid ∧ cid < 8) :
    tlb_mask_is_subset m (tlb_mask_with_core m cid) = true := by
  rw [keel_tlb_mask_is_subset_exact, keel_tlb_mask_with_core_exact m cid hcid, taut_bv_ofInt_bor]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and]
  cases (BitVec.ofInt 64 m).getLsbD i <;>
    cases (BitVec.ofInt 64 (tautShl 1 cid)).getLsbD i <;> rfl

-- IPC Initiation & Reply Conservation Invariants!
theorem keel_ipc_task_can_initiate_iff (st : TaskState) (pend_ep : Int) :
    ipc_task_can_initiate st pend_ep = true ↔
      ((st = TaskState.Ready ∨ st = TaskState.Running) ∧ pend_ep = NO_EP_RAW) := by
  dsimp only [ipc_task_can_initiate]
  cases st <;> simp [Bool.and_eq_true, beq_iff_eq]

theorem keel_ipc_inactive_states_cannot_initiate (pend_ep : Int) :
    ipc_task_can_initiate TaskState.BlockedSend pend_ep = false ∧
    ipc_task_can_initiate TaskState.BlockedRecv pend_ep = false ∧
    ipc_task_can_initiate TaskState.Dead pend_ep = false ∧
    ipc_task_can_initiate TaskState.Free pend_ep = false := by
  simp [ipc_task_can_initiate]

theorem keel_ipc_reply_matches_exact (tst : TaskState) (tpep : Int) (epst : EndpointState)
    (epsender ep_id tid : Int) :
    ipc_reply_endpoint_matches tst tpep epst epsender ep_id tid = true ↔
      (tst = TaskState.BlockedSend ∧ tpep = ep_id ∧
       epst = EndpointState.SendWait ∧ epsender = tid) := by
  dsimp only [ipc_reply_endpoint_matches]
  cases tst <;> cases epst <;> simp [Bool.and_eq_true, beq_iff_eq]

theorem keel_ipc_reply_unique_sender (tst : TaskState) (tpep : Int) (epst : EndpointState)
    (epsender ep_id t1 t2 : Int)
    (h1 : ipc_reply_endpoint_matches tst tpep epst epsender ep_id t1 = true)
    (h2 : ipc_reply_endpoint_matches tst tpep epst epsender ep_id t2 = true) :
    t1 = t2 := by
  have r1 := (keel_ipc_reply_matches_exact tst tpep epst epsender ep_id t1).mp h1
  have r2 := (keel_ipc_reply_matches_exact tst tpep epst epsender ep_id t2).mp h2
  omega

-- ============================================================================
-- 9. Tri-Arch Checked PTE Builders (`Sv39` & `AArch64`), OOP Wrappers & Boot Proofs
-- ============================================================================

-- Pinned to `arch/aarch64.taut::a64_raw_ppn`
theorem keel_a64_raw_ppn_bounds (raw : Int) :
    a64_raw_ppn raw = tautBand (tautUshr raw 12) 68719476735 ∧
    0 ≤ a64_raw_ppn raw ∧ a64_raw_ppn raw ≤ 68719476735 :=
  ⟨rfl, iso_band_nonneg_le _ 68719476735 (by omega)⟩

-- Pinned to `arch/aarch64.taut::a64_raw_is_user`
theorem keel_a64_raw_is_user_exact (raw : Int) :
    a64_raw_is_user raw = ((tautBand raw 64) != 0) :=
  rfl

-- Pinned to `arch/aarch64.taut::a64_sctlr_has_mmu_and_wxn`
theorem keel_a64_sctlr_has_mmu_wxn_exact (sctlr : Int) :
    a64_sctlr_has_mmu_and_wxn sctlr = true ↔
      (tautBand sctlr A64_SCTLR_M_BIT ≠ 0 ∧ tautBand sctlr A64_SCTLR_WXN_BIT ≠ 0) := by
  dsimp only [a64_sctlr_has_mmu_and_wxn]
  simp only [Bool.and_eq_true, bne_iff_ne]

-- Pinned to `arch/aarch64.taut::a64_spsr_is_el0_safe`
theorem keel_a64_spsr_is_el0_safe_exact (raw : Int) :
    a64_spsr_is_el0_safe raw = true ↔ tautBand raw A64_SPSR_MODE_MASK = 0 := by
  dsimp only [a64_spsr_is_el0_safe]; exact beq_iff_eq

-- Pinned to `arch/aarch64.taut::a64_esr_ec`
theorem keel_a64_esr_ec_bounds (esr : Int) :
    a64_esr_ec esr = tautBand (tautUshr esr 26) 63 ∧
    0 ≤ a64_esr_ec esr ∧ a64_esr_ec esr ≤ 63 :=
  ⟨rfl, iso_band_nonneg_le _ 63 (by omega)⟩

-- Pinned to `arch/aarch64.taut::a64_esr_is_svc64`
theorem keel_a64_esr_is_svc64_exact (esr : Int) :
    a64_esr_is_svc64 esr = true ↔ a64_esr_ec esr = A64_ESR_EC_SVC64 := by
  dsimp only [a64_esr_is_svc64]; exact beq_iff_eq

-- Pinned to `arch/aarch64.taut::A64Pte::is_wx_safe`
theorem keel_a64_pte_is_wx_safe_exact (pte : A64Pte) :
    A64Pte_is_wx_safe pte = a64_raw_is_wx_safe pte.raw :=
  rfl

-- Pinned to `arch/aarch64.taut::A64MairEl1::keel_default`
theorem keel_a64_mair_el1_keel_default_exact :
    A64MairEl1_keel_default = A64_MAIR_KEEL_DEFAULT ∧ A64MairEl1_keel_default = 255 := by
  decide

-- Pinned to `arch/aarch64.taut::A64TcrEl1::stage1_39bit`
theorem keel_a64_tcr_el1_stage1_exact (mmfr0 : Int) :
    A64TcrEl1_stage1_39bit mmfr0 = a64_tcr_el1_make_39bit mmfr0 :=
  rfl

-- Pinned to `arch/riscv64.taut::sv39_raw_is_user`
theorem keel_sv39_raw_is_user_exact (raw : Int) :
    sv39_raw_is_user raw = ((tautBand raw 16) != 0) :=
  rfl

-- Pinned to `arch/riscv64.taut::sv39_raw_ppn`
theorem keel_sv39_raw_ppn_bounds (raw : Int) :
    sv39_raw_ppn raw = tautBand (tautUshr raw 10) 17592186044415 ∧
    0 ≤ sv39_raw_ppn raw ∧ sv39_raw_ppn raw ≤ 17592186044415 :=
  ⟨rfl, iso_band_nonneg_le _ 17592186044415 (by omega)⟩

-- Pinned to `arch/riscv64.taut::Sv39Pte::is_wx_safe`
theorem keel_sv39_pte_is_wx_safe_exact (pte : Sv39Pte) :
    Sv39Pte_is_wx_safe pte = sv39_raw_is_wx_safe pte.raw :=
  rfl

-- Pinned to `arch/riscv64.taut::Sv39Pte::is_valid_leaf`
theorem keel_sv39_pte_is_valid_leaf_exact (pte : Sv39Pte) :
    Sv39Pte_is_valid_leaf pte = sv39_raw_is_valid_leaf pte.raw :=
  rfl

-- Pinned to `arch/riscv64.taut::rv64_satp_is_sv39`
theorem keel_rv64_satp_is_sv39_exact (satp : Int) :
    rv64_satp_is_sv39 satp = true ↔ tautBand (tautUshr satp 60) 15 = 8 := by
  dsimp only [rv64_satp_is_sv39]; exact beq_iff_eq

-- Pinned to `arch/riscv64.taut::Rv64Satp::is_sv39`
theorem keel_rv64_satp_obj_is_sv39_exact (satp : Rv64Satp) :
    Rv64Satp_is_sv39 satp = rv64_satp_is_sv39 satp.raw :=
  rfl

-- Pinned to `arch/riscv64.taut::rv64_sstatus_user_safe`
theorem keel_rv64_sstatus_user_safe_exact (raw : Int) :
    rv64_sstatus_user_safe raw = true ↔ tautBand raw RV64_SSTATUS_RET_CLEAR_MASK = 0 := by
  dsimp only [rv64_sstatus_user_safe]; exact beq_iff_eq

-- Pinned to `arch/riscv64.taut::rv64_scause_is_ecall_u`
theorem keel_rv64_scause_is_ecall_u_exact (scause : Int) :
    rv64_scause_is_ecall_u scause = true ↔ scause = RV64_SCAUSE_ECALL_U := by
  dsimp only [rv64_scause_is_ecall_u]; exact beq_iff_eq

-- Pinned to `kernel/isolation.taut::ElfAddr::load_seg_valid`
theorem keel_elf_addr_load_seg_valid_exact (va pa fsz msz al fl : Int) :
    ElfAddr_load_seg_valid va pa fsz msz al fl = elf_load_seg_valid va pa fsz msz al fl :=
  rfl

-- Pinned to `kernel/isolation.taut::ElfAddr::segs_disjoint`
theorem keel_elf_addr_segs_disjoint_exact (va msz_a other msz_b : Int) :
    ElfAddr_segs_disjoint va msz_a other msz_b = elf_load_segs_disjoint va msz_a other msz_b :=
  rfl

-- Pinned to `kernel/isolation.taut::run_test_paging_and_isolation_formal`
theorem keel_run_test_paging_and_isolation_formal_zero :
    run_test_paging_and_isolation_formal = 0 := by
  decide

-- Pinned to `kernel/boot.taut::run_test_mmu_wx`
-- Machine-checks the exact tri-arch MMU W^X roundtrip, tamper rejection & canonical VA assertions of `run_test_mmu_wx`!
theorem keel_run_test_mmu_wx_zero :
    let ppn : Int := 524320
    let sv_rw := sv39_make_leaf_raw ppn true true false false
    let sv_rx := sv39_make_leaf_raw ppn true false true true
    let a64_rw := a64_make_leaf_raw ppn true false false
    let a64_rx := a64_make_leaf_raw ppn false true true
    let x64_rw := x64_make_leaf_raw ppn true false false
    let x64_rx := x64_make_leaf_raw ppn false true true
    sv39_raw_is_valid_leaf sv_rw = true ∧ sv39_raw_is_wx_safe sv_rw = true ∧
    sv39_raw_is_wx_safe sv_rx = true ∧ sv39_raw_ppn sv_rw = ppn ∧
    sv39_raw_is_user sv_rw = false ∧ sv39_raw_is_user sv_rx = true ∧
    sv39_raw_is_wx_safe (tautBor sv_rw 8) = false ∧
    a64_raw_is_wx_safe a64_rw = true ∧ a64_raw_is_wx_safe a64_rx = true ∧
    a64_raw_ppn a64_rw = ppn ∧ a64_raw_is_user a64_rw = false ∧ a64_raw_is_user a64_rx = true ∧
    a64_raw_is_wx_safe (tautBand a64_rw (-tautShl 1 53 - 1)) = false ∧
    x64_raw_is_wx_safe x64_rw = true ∧ x64_raw_is_wx_safe x64_rx = true ∧
    x64_raw_pfn x64_rw = ppn ∧ x64_raw_is_user x64_rw = false ∧ x64_raw_is_user x64_rx = true ∧
    x64_va_is_canonical 140737488355327 = true ∧ x64_va_is_canonical 140737488355328 = false := by
  decide

-- Pinned to `kernel/boot.taut::run_test_arch_formal`
-- Machine-checks the exact RV64/AArch64/MCU32/x86_64 formal boot assertions of `run_test_arch_formal`!
theorem keel_run_test_arch_formal_zero :
    rv64_satp_is_sv39 (rv64_satp_make_sv39 2147614720 3) = true ∧
    sched_ctx_next_consumed 100 200 10 5 = 15 ∧
    rv64_scause_decode RV64_SCAUSE_ECALL_U = ArchTrapKind.Syscall ∧
    rv64_scause_decode RV64_SCAUSE_STORE_PF = ArchTrapKind.PageFault ∧
    rv64_sstatus_user_safe (rv64_sstatus_sanitize_return 287010) = true ∧
    rv64_sstatus_user_safe (rv64_sstatus_user_entry 287010) = true ∧
    A64MairEl1_keel_default = A64_MAIR_KEEL_DEFAULT ∧
    a64_spsr_is_el0_safe (a64_spsr_sanitize_el0 5) = true ∧
    a64_esr_decode (tautShl A64_ESR_EC_SVC64 26) = ArchTrapKind.Syscall ∧
    x64_cr3_pfn (x64_cr3_make 537509888 0) = 131228 ∧
    x64_rflags_is_user_safe (x64_rflags_sanitize_user 29442) = true ∧
    X64GdtEntry_kernel_code64 = X64_GDT_KERNEL_CODE64 ∧
    X64Rflags_user_default = X64_RFLAGS_MB1 := by
  decide

-- Checked AArch64 Stage-1 Leaf Builder Security Theorems (`a64_make_leaf_checked`):
theorem keel_a64_make_leaf_checked_rejects_wx (ppn : Int) (u : Bool) :
    a64_make_leaf_checked ppn true true u = 0 := by
  dsimp only [a64_make_leaf_checked]; simp

theorem keel_a64_make_leaf_checked_eq_raw (ppn : Int) (w x u : Bool) (hwx : ¬ (w ∧ x)) :
    a64_make_leaf_checked ppn w x u = a64_make_leaf_raw ppn w x u := by
  dsimp only [a64_make_leaf_checked, a64_make_leaf_raw]
  cases w <;> cases x
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨rfl, rfl⟩ hwx

-- Every `a64_make_leaf_checked` result is EITHER unmapped (`0`, hardware Translation Fault) OR hardware W^X-safe!
theorem keel_a64_make_leaf_checked_always_unmapped_or_wx_safe (ppn : Int) (w x u : Bool) :
    a64_make_leaf_checked ppn w x u = 0 ∨
    a64_raw_is_wx_safe (a64_make_leaf_checked ppn w x u) = true := by
  cases w <;> cases x
  · right
    rw [keel_a64_make_leaf_checked_eq_raw ppn false false u (by simp)]
    exact keel_a64_make_leaf_passes_wx_check ppn false false u (by simp)
  · right
    rw [keel_a64_make_leaf_checked_eq_raw ppn false true u (by simp)]
    exact keel_a64_make_leaf_passes_wx_check ppn false true u (by simp)
  · right
    rw [keel_a64_make_leaf_checked_eq_raw ppn true false u (by simp)]
    exact keel_a64_make_leaf_passes_wx_check ppn true false u (by simp)
  · left
    exact keel_a64_make_leaf_checked_rejects_wx ppn u

theorem keel_a64_pte_leaf_fields_exact (ppn : Int) (w x u : Bool) :
    let pte := A64Pte_leaf ppn w x u
    pte.valid = 1 ∧ pte.page = 1 ∧ pte.oa = ppn ∧
    (¬ (w = true ∧ x = true) → (tautBand pte.ap 2 ≠ 0 ∨ (pte.pxn = 1 ∧ pte.uxn = 1))) := by
  cases w <;> cases x <;> cases u <;> simp [A64Pte_leaf] <;> decide

theorem keel_a64_unmap_zero_clears_valid_and_user :
    tautBand 0 3 = 0 ∧ a64_raw_is_user 0 = false ∧ a64_raw_ppn 0 = 0 := by
  decide

-- Checked RV64 Sv39 Leaf Builder Security Theorems (`sv39_make_leaf_checked`):
theorem keel_sv39_make_leaf_checked_rejects_wx (ppn : Int) (r u : Bool) :
    sv39_make_leaf_checked ppn r true true u = 0 := by
  dsimp only [sv39_make_leaf_checked]; simp

theorem keel_sv39_make_leaf_checked_rejects_write_without_read (ppn : Int) (x u : Bool) :
    sv39_make_leaf_checked ppn false true x u = 0 := by
  dsimp only [sv39_make_leaf_checked]; simp

theorem keel_sv39_make_leaf_checked_rejects_non_leaf (ppn : Int) (u : Bool) :
    sv39_make_leaf_checked ppn false false false u = 0 := by
  dsimp only [sv39_make_leaf_checked]; simp

theorem keel_sv39_make_leaf_checked_eq_raw (ppn : Int) (r w x u : Bool)
    (hwx : ¬ (w ∧ x)) (hwr : ¬ (w ∧ ¬ r)) (hleaf : r ∨ x) :
    sv39_make_leaf_checked ppn r w x u = sv39_make_leaf_raw ppn r w x u := by
  dsimp only [sv39_make_leaf_checked, sv39_make_leaf_raw]
  cases r <;> cases w <;> cases x <;> simp_all

theorem keel_sv39_make_leaf_checked_always_wx_safe (ppn : Int) (r w x u : Bool) :
    sv39_raw_is_wx_safe (sv39_make_leaf_checked ppn r w x u) = true := by
  cases r <;> cases w <;> cases x
  · rw [keel_sv39_make_leaf_checked_rejects_non_leaf]; decide
  · rw [keel_sv39_make_leaf_checked_eq_raw ppn false false true u (by simp) (by simp) (by simp)]
    exact (keel_sv39_make_leaf_passes_wx_check ppn false false true u (by simp) (by simp) (by simp)).1
  · rw [keel_sv39_make_leaf_checked_rejects_write_without_read]; decide
  · rw [keel_sv39_make_leaf_checked_rejects_wx]; decide
  · rw [keel_sv39_make_leaf_checked_eq_raw ppn true false false u (by simp) (by simp) (by simp)]
    exact (keel_sv39_make_leaf_passes_wx_check ppn true false false u (by simp) (by simp) (by simp)).1
  · rw [keel_sv39_make_leaf_checked_eq_raw ppn true false true u (by simp) (by simp) (by simp)]
    exact (keel_sv39_make_leaf_passes_wx_check ppn true false true u (by simp) (by simp) (by simp)).1
  · rw [keel_sv39_make_leaf_checked_eq_raw ppn true true false u (by simp) (by simp) (by simp)]
    exact (keel_sv39_make_leaf_passes_wx_check ppn true true false u (by simp) (by simp) (by simp)).1
  · rw [keel_sv39_make_leaf_checked_rejects_wx]; decide

theorem keel_sv39_pte_leaf_fields_exact (ppn : Int) (r w x u : Bool) :
    let pte := Sv39Pte_leaf ppn r w x u
    pte.valid = 1 ∧ pte.ppn = ppn ∧
    pte.read = (if r then 1 else 0) ∧
    pte.write = (if w then 1 else 0) ∧
    pte.exec = (if x then 1 else 0) ∧
    pte.user = (if u then 1 else 0) ∧
    (¬ (w = true ∧ x = true) → pte.write = 0 ∨ pte.exec = 0) := by
  cases r <;> cases w <;> cases x <;> cases u <;> simp [Sv39Pte_leaf]

theorem keel_sv39_unmap_zero_clears_valid_leaf_and_user :
    sv39_raw_is_valid_leaf 0 = false ∧ sv39_raw_is_user 0 = false ∧ sv39_raw_is_wx_safe 0 = true := by
  decide

-- ============================================================================
-- 10. A-12 Proof-Coverage Gate & Shrink-Only Monotonic Ratchet Arithmetic
--     (Models `tools/check_proof_coverage/main.taut` pure kernels verbatim)
-- ============================================================================

def covCountsValid (total proved ffi nonffi : Int) : Bool :=
  decide (0 ≤ total) && decide (0 ≤ proved) && decide (0 ≤ ffi) && decide (0 ≤ nonffi) &&
  decide (proved + ffi + nonffi = total)

def covPackageOk (total proved ffi nonffi ffi_max allowed_nonffi : Int) : Bool :=
  covCountsValid total proved ffi nonffi &&
  decide (ffi ≤ ffi_max) &&
  decide (nonffi ≤ allowed_nonffi)

def covPctX10 (proved denom : Int) : Int :=
  if denom ≤ 0 then 1000
  else if proved ≥ denom then 1000
  else if proved ≤ 0 then 0
  else (proved * 1000) / denom

def covRatchetFfiOk (base_ffi_max cur_ffi_max : Int) : Bool :=
  decide (0 ≤ cur_ffi_max) && decide (cur_ffi_max ≤ base_ffi_max)

def covRatchetLockedEntryOk (base_locked cur_locked : Bool) (base_ffi_max cur_ffi_max : Int) : Bool :=
  (!base_locked || cur_locked) && covRatchetFfiOk base_ffi_max cur_ffi_max

def covRatchetAllowlistShrinkOnly (base_allow cur_allow : List String) : Bool :=
  cur_allow.all (fun x => base_allow.contains x)

-- `covCountsValid` guarantees `proved + nonffi = total - ffi` (exact safe-denominator conservation)!
theorem keel_a12_cov_counts_conserve_safe_denom (total proved ffi nonffi : Int)
    (h : covCountsValid total proved ffi nonffi = true) :
    0 ≤ total - ffi ∧ proved + nonffi = total - ffi ∧ proved ≤ total - ffi := by
  dsimp only [covCountsValid] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

-- `covPctX10` is ALWAYS bounded in `[0..1000]` (0.0% .. 100.0%)!
theorem keel_a12_cov_pct_x10_bounds (proved denom : Int) :
    0 ≤ covPctX10 proved denom ∧ covPctX10 proved denom ≤ 1000 := by
  dsimp only [covPctX10]
  split
  · omega
  · split
    · omega
    · split
      · omega
      · constructor
        · exact Int.ediv_nonneg (by omega) (by omega)
        · have hle : proved * 1000 ≤ denom * 1000 := by omega
          have hdiv : (proved * 1000) / denom ≤ (denom * 1000) / denom :=
            Int.ediv_le_ediv (by omega) hle
          have hmul : (denom * 1000) / denom = 1000 := Int.mul_ediv_cancel_left 1000 (by omega)
          omega

-- A positive safe denominator reaches `covPctX10 = 1000` (100.0%) IFF `proved ≥ denom`!
theorem keel_a12_cov_pct_1000_iff (proved denom : Int) (hd : 0 < denom) (hp : 0 ≤ proved ∧ proved ≤ denom) :
    covPctX10 proved denom = 1000 ↔ proved = denom := by
  dsimp only [covPctX10]
  have hnd : ¬ denom ≤ 0 := by omega
  simp only [hnd, ite_false]
  by_cases hge : proved ≥ denom
  · simp only [hge, ite_true]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  · simp only [hge, ite_false]
    by_cases h0 : proved ≤ 0
    · simp only [h0, ite_true]; exact ⟨fun h => by omega, fun h => by omega⟩
    · simp only [h0, ite_false]
      constructor
      · intro heq
        have hlt : proved * 1000 < 1000 * denom := by omega
        have hdiv : (proved * 1000) / denom < 1000 := Int.ediv_lt_of_lt_mul hd hlt
        omega
      · intro heq; omega

-- A-12 LOCKED_100 Gate (`allowed_nonffi = 0`): passes IFF `nonffi = 0`, `ffi ≤ ffi_max`, and `proved = total - ffi` (100.0% safe)!
theorem keel_a12_locked100_iff_full_safe_coverage (total proved ffi nonffi ffi_max : Int) :
    covPackageOk total proved ffi nonffi ffi_max 0 = true ↔
      (0 ≤ total ∧ 0 ≤ proved ∧ 0 ≤ ffi ∧ nonffi = 0 ∧ proved + ffi = total ∧ ffi ≤ ffi_max) := by
  dsimp only [covPackageOk, covCountsValid]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, by omega, by omega, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, by omega⟩, by omega⟩, h6⟩, by omega⟩

-- A-12 Negative Control Theorem #1: ANY `LOCKED_100` package dropping even 1 function (`nonffi ≥ 1`) FAILS CLOSED!
theorem keel_a12_locked100_rejects_single_gap (total proved ffi nonffi ffi_max : Int)
    (hgap : nonffi ≥ 1) :
    covPackageOk total proved ffi nonffi ffi_max 0 = false := by
  cases h : covPackageOk total proved ffi nonffi ffi_max 0
  · rfl
  · exfalso
    have h0 := ((keel_a12_locked100_iff_full_safe_coverage total proved ffi nonffi ffi_max).mp h).2.2.2.1
    omega

-- A-12 Negative Control Theorem #2: ANY FFI count exceeding audited `ffi_max` FAILS CLOSED!
theorem keel_a12_locked100_rejects_ffi_overrun (total proved ffi nonffi ffi_max allowed : Int)
    (hover : ffi > ffi_max) :
    covPackageOk total proved ffi nonffi ffi_max allowed = false := by
  dsimp only [covPackageOk]
  have hf : decide (ffi ≤ ffi_max) = false := decide_eq_false (by omega)
  simp [hf]

-- A-12 Monotonicity: `covRatchetFfiOk` is reflexive, transitive, and antisymmetric (`ffi_max` can NEVER rise)!
theorem keel_a12_ratchet_ffi_refl (n : Int) (hn : 0 ≤ n) :
    covRatchetFfiOk n n = true := by
  dsimp only [covRatchetFfiOk]; simp [hn]

theorem keel_a12_ratchet_ffi_trans (a b c : Int)
    (hab : covRatchetFfiOk a b = true) (hbc : covRatchetFfiOk b c = true) :
    covRatchetFfiOk a c = true := by
  dsimp only [covRatchetFfiOk] at hab hbc ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem keel_a12_ratchet_ffi_antisymm (a b : Int)
    (hab : covRatchetFfiOk a b = true) (hba : covRatchetFfiOk b a = true) :
    a = b := by
  dsimp only [covRatchetFfiOk] at hab hba
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hab hba
  omega

-- A-12 Negative Control Theorem #3: Raising `ffi_max` even by 1 FAILS CLOSED!
theorem keel_a12_ratchet_rejects_raised_ffi_max (base cur : Int) (hraise : cur > base) :
    covRatchetFfiOk base cur = false := by
  dsimp only [covRatchetFfiOk]
  have hf : decide (cur ≤ base) = false := decide_eq_false (by omega)
  simp [hf]

-- A-12 Negative Control Theorem #4: Downgrading ANY `LOCKED_100` package to non-locked FAILS CLOSED!
theorem keel_a12_ratchet_rejects_locked_downgrade (base_ffi cur_ffi : Int) :
    covRatchetLockedEntryOk true false base_ffi cur_ffi = false := by
  dsimp only [covRatchetLockedEntryOk]; simp

-- A-12 Negative Control Theorem #5: Adding ANY entry to an empty (`0`-ALLOWLIST) manifest FAILS CLOSED!
theorem keel_a12_ratchet_empty_allowlist_rejects_any_addition (entry : String) (rest : List String) :
    covRatchetAllowlistShrinkOnly [] (entry :: rest) = false := by
  dsimp only [covRatchetAllowlistShrinkOnly]
  simp

-- A-12 Shrink-Only Transitivity: composing two monotonic ratchet steps stays strictly monotonic!
theorem keel_a12_ratchet_allowlist_trans (a b c : List String)
    (hab : covRatchetAllowlistShrinkOnly a b = true)
    (hbc : covRatchetAllowlistShrinkOnly b c = true) :
    covRatchetAllowlistShrinkOnly a c = true := by
  dsimp only [covRatchetAllowlistShrinkOnly] at hab hbc ⊢
  rw [List.all_eq_true] at hab hbc ⊢
  intro x hx
  have hxb := hbc x hx
  have hmem_b : x ∈ b := List.contains_iff_mem.mp hxb
  exact hab x hmem_b


