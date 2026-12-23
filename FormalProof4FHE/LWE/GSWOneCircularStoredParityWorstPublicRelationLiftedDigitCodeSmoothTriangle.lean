import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityShort

/-! # Shift bounds for a triangular coefficient over a modular ring -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto
variable {q m n : ℕ}
local notation "R" => ZMod q
local notation "U" => Prediction.Bits n
local notation "Dice" => Fin m × Fin m

def event (a b : R) : ℝ := if a = b then 1 else 0

def pad (u : Dice) : R := u.1.val + (u.2.val : R)

noncomputable def countAt (m : ℕ) (a : R) := ∑ u : Fin m × Fin m, event (pad u) a

theorem row_bound (hm : m ≤ q) (a : R) (i : ℕ) :
    (∑ j : Fin m, event ((i:R) + (j.val : R)) a) ≤ 1 := by
  by_cases h : ∃ j : Fin m, (i : R) + (j.val : R) = a
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [event,hj]
    · intro l _ hl
      apply ite_eq_right
      intro he
      have hn := congrArg ZMod.val (add_left_cancel (he.trans hj.symm))
      rw [ZMod.val_natCast_of_lt (l.isLt.trans_le hm),
        ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at hn
      exact hl (Fin.ext hn)
    simp
  push Not at h
  simp [event,h]

theorem count_step (hm : m ≤ q) (a : R) :
    |countAt m (a+1) - countAt m a| ≤ 1 := by
  let f := fun i : ℕ ↦ ∑ j : Fin m, event ((i:R) + (j.val : R)) (a+1)
  have he : countAt m (a+1) = ∑ i : Fin m, f i.val := by
    rw [countAt,Fintype.sum_prod_type]
    rfl
  have ht : countAt m a = ∑ i : Fin m, f (i.val+1) := by
    rw [countAt,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    apply Finset.sum_congr rfl
    intro j _
    simp only [event,pad,Nat.cast_add,Nat.cast_one,add_right_comm (i.val : R) 1,
      add_left_inj]
    rfl
  have hn (i) : 0 ≤ f i := Finset.sum_nonneg fun _ _ ↦ by unfold event; split <;> norm_num
  have hu (i) : f i ≤ 1 := row_bound hm _ _
  rw [he,ht,← Finset.sum_sub_distrib,Finset.sum_fin_eq_sum_range]
  rw [show (∑ i ∈ Finset.range m, if h : i < m then f i - f (i+1) else 0) =
      ∑ i ∈ Finset.range m, (f i - f (i+1)) from
        Finset.sum_congr rfl fun i hi ↦ dite_eq_left (Finset.mem_range.mp hi),
    Finset.sum_range_sub']
  exact abs_le.mpr ⟨by linarith [hn 0,hu m],by linarith [hn m,hu 0]⟩

theorem count_nat (hm : m ≤ q) (a : R) (b : ℕ) :
    |countAt m (a+(b:R)) - countAt m a| ≤ (b:ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_comm (b:ℝ)]
    exact (abs_sub_le _ (countAt m (a+(b:R))) _).trans (add_le_add (count_step hm _) ih)

theorem count_shift (hm : m ≤ q) (a : R) (z : ℤ) :
    |countAt m (a+(z:R)) - countAt m a| ≤ (z.natAbs:ℝ) := by
  cases z with
  | ofNat b => simpa using count_nat hm a b
  | negSucc b =>
    rw [abs_sub_comm]
    change |countAt m a - countAt m (a + ((-↑(b+1:ℕ) : ℤ):R))| ≤ ((b+1:ℕ):ℝ)
    rw [Int.cast_neg,Int.cast_natCast,← sub_eq_add_neg]
    simpa using count_nat hm (a - (↑(b+1 : ℕ):R)) (b+1)

theorem pad_shift (hm : m ≤ q) (a : R) (z : ℤ) :
    |(𝔼 u : Dice, event (pad u) (a+(z:R))) - (𝔼 u : Dice, event (pad u) a)| ≤
      (z.natAbs:ℝ) / (m:ℝ)^2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← sub_div,abs_div,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq,abs_of_nonneg (sq_nonneg (m:ℝ))]
  exact div_le_div_of_nonneg_right (count_shift hm a z) (sq_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
