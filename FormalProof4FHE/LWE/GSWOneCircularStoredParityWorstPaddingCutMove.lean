import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProbeSearch

/-! # Orthogonality of differences under pairs of translation symmetries -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}


variable {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι]

def parallelMoves (G : ι → α → ℝ) (z : α) :=
  ∀ i j, i ≠ j → ∃ u, (∀ x, G i (x+u) = G i x) ∧ (∀ x, G j (x+u) = G j (x+z))

theorem move_cancel (f g : α → ℝ) (z u : α) (hf : ∀ x, f (x+u) = f x)
    (hg : ∀ x, g (x+u) = g (x+z)) :
    (𝔼 x, f x * (g (x+z) - g x)) = 0 := by
  have h : (𝔼 x, f x * g (x+z)) = 𝔼 x, f x * g x := by
    apply Fintype.expect_equiv (Equiv.addRight u)
    intro x
    change _ = f (x+u) * g (x+u)
    rw [hf,hg]
  simp only [mul_sub,Finset.expect_sub_distrib,h,sub_self]

theorem move_second (G : ι → α → ℝ) (z : α) (hs : parallelMoves G z)
    (hb : ∀ i x, G i x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 x, (∑ i, (G i (x+z) - G i x))^2) ≤ (Fintype.card ι : ℝ) := by
  let D := fun i x ↦ G i (x+z) - G i x
  have he (i j : ι) (h : i ≠ j) : (𝔼 x, D i x * D j x) = 0 := by
    obtain ⟨u,hi',hj⟩ := hs i j h
    apply move_cancel (D i) (G j) z u _ hj
    intro x
    simp only [D,add_right_comm x u z,hi']
  change (𝔼 x, (∑ i, D i x)^2) ≤ _
  simp only [sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
  refine le_trans (b := ∑ _i : ι, (1:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  rw [Finset.sum_eq_single i]
  · conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := α)) (1:ℝ)]
    apply Finset.expect_le_expect
    intro x _
    have hu := hb i (x+z)
    have hv := hb i x
    have hd : |D i x| ≤ 1 := by
      unfold D
      rw [abs_le]
      constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
    simpa [sq,abs_mul_self] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  · exact fun j _ hj ↦ he j i hj
  simp

theorem move_mean [Nonempty ι] (G : ι → α → ℝ) (z : α) (hs : parallelMoves G z)
    (hb : ∀ i x, G i x ∈ Set.Icc (0:ℝ) 1) (r : ℝ) (hr : 0 ≤ r)
    (hd : 1 ≤ r^2 * (Fintype.card ι : ℝ)) :
    (𝔼 x, |(𝔼 i, G i (x+z)) - (𝔼 i, G i x)|) ≤ r := by
  let S := fun x ↦ ∑ i, (G i (x+z) - G i x)
  have hh : (𝔼 x, |S x|)^2 ≤ (Fintype.card ι : ℝ) := by
    refine le_trans (b := 𝔼 x, (S x)^2) ?_ (move_second G z hs hb)
    simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α ↦ (1:ℝ))
      (fun x ↦ |S x|)
  have he (x : α) : |(𝔼 i, G i (x+z)) - (𝔼 i, G i x)| =
      |S x| * (Fintype.card ι : ℝ)⁻¹ := by
    rw [← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,abs_div,
      abs_of_nonneg (show 0 ≤ (Fintype.card ι : ℝ) by positivity),div_eq_mul_inv]
  simp only [he,← Finset.expect_mul]
  rw [← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,pow_two (Fintype.card ι : ℝ),← mul_assoc]
  exact hh.trans (le_mul_of_one_le_left (by positivity) hd)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
