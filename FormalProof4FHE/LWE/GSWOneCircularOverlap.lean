import FormalProof4FHE.LWE.GSWOneCircularSlotBand

/-! # Cancelling all wrong overlap guesses by translating a uniform mask tape -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open GSWSelfKey Prediction Recycle

variable {q d : ℕ} [NeZero q] (a : ℕ)

omit [NeZero q] in
theorem divides {r : ℕ} (hq : q = 2^r) {n : ℕ} (hn : 0 < n) (hs : n < 2^a) :
    (n : ZMod q) ∣ (2 : ZMod q)^a := by
  obtain ⟨k,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hk : k ≤ a := by
    have hl : 2^k ≤ n := by
      rw [he]
      exact Nat.le_mul_of_pos_right _ (by obtain ⟨j,hj⟩ := hb; omega)
    by_contra! h
    exact hs.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans hl)
  have hu : IsUnit (b : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, hq]
    exact hb.coprime_two_right.pow_right r
  obtain ⟨u,hu⟩ := hu
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hu]
  refine ⟨↑u⁻¹ * 2^(a-k), ?_⟩
  rw [← mul_assoc, mul_assoc _ (↑u : ZMod q), Units.mul_inv, mul_one, ← pow_add,
    Nat.add_sub_of_le hk]

omit [NeZero q] in
theorem wrong {r : ℕ} (hq : q = 2^r) (hd : d < 2^a)
    (b c : Fin (d+1)) (h : b ≠ c) :
    ((b.val : ZMod q) - c.val) ∣ (2 : ZMod q)^a := by
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [← neg_sub, neg_dvd, ← Nat.cast_sub (show b.val ≤ c.val from hl.le)]
    exact divides a hq (Nat.sub_pos_of_lt hl) ((Nat.sub_le _ _).trans_lt
      ((Nat.le_of_lt_succ c.isLt).trans_lt hd))
  · rw [← Nat.cast_sub (show c.val ≤ b.val from hl.le)]
    exact divides a hq (Nat.sub_pos_of_lt hl) ((Nat.sub_le _ _).trans_lt
      ((Nat.le_of_lt_succ b.isLt).trans_lt hd))

def count (s u : Bits d) : Fin (d+1) :=
  ⟨Query.overlap s u, Nat.lt_succ_of_le (by
    unfold Query.overlap
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_) ?_
    · split <;> decide
    · simp)⟩

def parity (j : Fin (d+1)) := decide (j.val % 2 = 1)

theorem count_label (s u : Bits d) : parity (count s u) = Query.label s u := rfl

local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def delta (u : Bits d) (R : Vec q N) : Table (Vec q d) N :=
  fun i ↦ R i • binaryEmbed u

omit [NeZero q] in
theorem phase (s u : Bits d) (R : Vec q N) :
    vecMul (binaryEmbed s) (rows (delta u R)) = ((count s u).val : ZMod q) • R := by
  funext i
  change dotProduct (binaryEmbed s) (R i • binaryEmbed u) = _ * R i
  rw [dotProduct_smul, Query.inner, smul_eq_mul, mul_comm]
  rfl

def shift (z : Vec q N) := (2 : ZMod q)^a • z

omit [NeZero q] in
theorem translate (b c : Fin (d+1)) (w : ZMod q) (hw : (2:ZMod q)^a = (b.val - (c.val : ZMod q))*w)
    (R z : Vec q N) :
    ((b.val : ZMod q) - c.val) • (R + w • z) =
      ((b.val : ZMod q) - c.val) • R + shift a z := by
  rw [smul_add, smul_smul, shift, hw]

end FormalProof4FHE.LWE.GSWOneCircular.Overlap
