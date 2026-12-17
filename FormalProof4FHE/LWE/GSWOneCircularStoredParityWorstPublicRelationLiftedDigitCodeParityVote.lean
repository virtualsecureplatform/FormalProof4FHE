import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityGrid
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Majority decoding from pairwise samples -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

abbrev Tape (n m : ℕ) := (Fin m → Prediction.Bits n) × Prediction.Bits n

noncomputable def points {m : ℕ} (a : Tape n m) := grid m a.2 a.1

theorem grid_miss (m : ℕ) (b : Bool) (v : Prediction.Bits n → Bool) (t : ℝ) (ht : 0 ≤ t)
    (hb : 1 ≤ t * (𝔼 x, agreesSign b (v x))) :
    (2:ℝ)^m * (𝔼 a : Tape n m, if Span.majority m false (v ∘ points a) ≠ b
      then (1:ℝ) else 0) ≤ t^2 := by
  let r := fun x ↦ agreesSign b (v x)
  let d := fun a : Tape n m ↦ ∑ i, (r (points a i) - 𝔼 x, r x)
  have hv : (𝔼 a, d a ^ 2) ≤ (2:ℝ)^m := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    apply total_square m (fun x ↦ r x - 𝔼 y, r y)
    · rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,sub_self]
    have hr : ∀ x, r x ^ 2 = 1 := fun x ↦ by unfold r agreesSign; split <;> norm_num
    simp only [sub_sq,hr,Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.expect_mul,
      ← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty]
    nlinarith [sq_nonneg (𝔼 x, r x)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rw [mul_comm ((2:ℝ)^m) (t^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg t))
  rw [Finset.mul_expect,Finset.mul_expect,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro a _
  split
  next h =>
    have hh : (∑ i, r (points a i)) ≤ 0 := vote_wrong m b _ h
    have hl : (2:ℝ)^m ≤ - (t * d a) := by
      simp only [d,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      change 1 ≤ t * (𝔼 x, r x) at hb
      linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^m),
        mul_nonpos_of_nonneg_of_nonpos ht hh]
    rw [mul_one,← sq,← mul_pow]
    simpa using pow_le_pow_left₀ (by positivity) hl 2
  simp only [mul_zero]
  positivity

noncomputable def word (m : ℕ) (v : Prediction.Bits n → Prediction.Bits n) (a : Tape n m) :
    Prediction.Bits n := fun i ↦ Span.majority m false (fun j ↦ v (points a j) i)

theorem grid_word (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (s : Prediction.Bits n)
    (v : Prediction.Bits n → Prediction.Bits n)
    (h : ∀ i, 1 ≤ t * (𝔼 x, agreesSign (s i) (v x i)))
    (hd : 2 * (n:ℝ) * t^2 ≤ (2:ℝ)^m) :
    1 ≤ 2 * (𝔼 a : Tape n m, if s = word m v a then (1:ℝ) else 0) := by
  let lost := fun (a : Tape n m) (i : Fin n) ↦
    if word m v a i ≠ s i then (1:ℝ) else 0
  have hsum : (2:ℝ)^m * (𝔼 a, ∑ i, lost a i) ≤ (n:ℝ)*t^2 := by
    rw [Finset.expect_sum_comm,Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ grid_miss m (s i) (fun x ↦ v x i) t
      ht (h i)).trans ?_
    simp
  have hpoint (a : Tape n m) :
      1 - (if s = word m v a then (1:ℝ) else 0) ≤ ∑ i, lost a i := by
    split
    · rw [sub_self]
      exact Finset.sum_nonneg fun _ _ ↦ by unfold lost; split <;> norm_num
    next hn =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      refine le_trans ?_ (Finset.single_le_sum (f := lost a)
        (fun _ _ ↦ by unfold lost; split <;> norm_num) (Finset.mem_univ i))
      simp [lost,Ne.symm hi]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ hpoint a)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  have hpos : 0 < (2:ℝ)^m := by positivity
  have hl : (𝔼 a, ∑ i, lost a i) ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  linarith


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
