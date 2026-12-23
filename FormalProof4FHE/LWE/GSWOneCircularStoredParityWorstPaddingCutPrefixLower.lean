import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCenterWeight

/-! # Transferring any sound exclusion of a translation prefix -/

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


def prefixSafe (u : Centers k m) (p : Fin m → Bool) (F G : System k → Bool) :=
  ∀ X t, p = t ∘ u → F (labelInput k t X) = true → G X = true

private theorem supported_floor {α : Type} [Fintype α] (μ : ProbComp α)
    (a : ℝ) (G : α → ℝ) (h : ∀ x, x ∈ support μ → a ≤ G x) :
    a ≤ expectation μ G := by
  rw [← expectation_const μ a]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support μ
  · exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem prefix_lower (hk : 3 ≤ k) (r : Slots k) (u : Centers k m)
    (p : Fin m → Bool) (F G : System k → Bool) (h : prefixSafe k u p F G) :
    1 - uniformMean k G ≤ cutRisk k F (narrowPrecision k) +
      (2:ℝ)^m * faceGap k hk r (centerMask k u) (fillCenters k u p) G := by
  let a := 1 - cutRisk k F (narrowPrecision k) - uniformMean k G
  have he : a = (2:ℝ)^m * expectation ($ᵗ Secret k) (fun s ↦ if p = s ∘ u then a else 0) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    conv_rhs =>
      arg 2
      arg 2
      ext s
      rw [show (if p = s ∘ u then a else 0) = (if p = s ∘ u then (1:ℝ) else 0) * a
        from by split <;> simp]
    rw [← Finset.expect_mul,← mul_assoc,center_weight,one_mul]
  rw [← sub_le_iff_le_add',sub_right_comm,show 1 - cutRisk k F (narrowPrecision k) -
    uniformMean k G = a from rfl,he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold faceGap rowMean
  simp only [expectation]
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply supported_floor
  intro e hx
  by_cases hs : p = s ∘ u
  · have hn (l : Edge k) : (LatticeCrypto.centeredRepr (rowNoise k hk r e l)).natAbs ≤
        narrowPrecision k :=
      (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r l)))
    simp only [center_face,hs,ite_true,Finset.expect_sub_distrib,
      Finset.expect_const Finset.univ_nonempty]
    unfold a cutRisk
    gcongr
    conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
    rw [← Finset.expect_sub_distrib]
    apply Finset.expect_le_expect
    intro C _
    split
    · rename_i hr
      have hg := h (plainCut k C s (rowNoise k hk r e)) s hs (by
        rw [label_plain]
        exact (hr s _ hn _).mpr rfl)
      simp [outputValue,hg]
    rw [sub_self]
    exact ENNReal.toReal_nonneg
  simp [center_face,hs]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
