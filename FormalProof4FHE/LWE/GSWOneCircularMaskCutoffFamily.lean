import FormalProof4FHE.LWE.GSWOneCircularMaskCutoff

/-! # Removing both extreme ranges of the directional powers for the native family -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Tangent.Clique

variable (D : ∀ k, ViewObserver k)
local notation "L" k:arg => Layout.affine (native k) (dimension k) (publicSamples k)

noncomputable def variance (k : ℕ) :=
  total (native k) (publicSamples k) (fresh k) (D k) (L k) / 4

theorem weighted_bound (k : ℕ) :
    (remainder D k)^2 ≤ (changeRank D k : ℝ) * variance D k / 2^(dimension k) := by
  have he : remainder D k = Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅ -
      2 * gap (native k) (publicSamples k) (fresh k) (D k) (L k) := by
    linarith only [residual_eq D k]
  rw [he]
  exact weighted (native k) (publicSamples k) (fresh k) (D k) (L k)

theorem of_weighted (hc : negligible (fun k ↦ ENNReal.ofReal (expense D k)))
    (hv : negligible (fun k ↦ ENNReal.ofReal
      ((changeRank D k : ℝ) * variance D k / 2^(dimension k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff D hc]
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ hv
  intro k
  rw [sq_abs]
  exact ENNReal.ofReal_le_ofReal (weighted_bound D k)

variable {ι : ℕ → Type} [∀ k, Fintype (ι k)]
  (B : ∀ k, OrthonormalBasis (ι k) ℝ
    (imageSpace (native k) (publicSamples k) (fresh k) (D k)
      (Layout.affine (native k) (dimension k) (publicSamples k))))

noncomputable def retained (k : ℕ) :=
  middle (native k) (publicSamples k) (fresh k) (D k) (L k) (B k) k

theorem comparison (k : ℕ) :
    |remainder D k - retained D B k| ≤
      Real.sqrt ((1/2:ℝ)^k) + Real.sqrt ((1/2:ℝ)^k) := by
  have he : remainder D k = Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅ -
      2 * gap (native k) (publicSamples k) (fresh k) (D k) (L k) := by
    linarith only [residual_eq D k]
  rw [he]
  exact band (native k) (publicSamples k) (fresh k) (D k) (L k) (B k) k

theorem circular_iff_middle (hc : negligible (fun k ↦ ENNReal.ofReal (expense D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |retained D B k|) := by
  rw [circular_iff D hc]
  apply Internal.Shuffle.transfer
  have hs : negligible (fun k ↦ ENNReal.ofReal (Real.sqrt ((1/2:ℝ)^k))) := by
    apply Tangent.Joint.decay
    simp_rw [fun k : ℕ ↦ Real.sq_sqrt (by positivity : 0 ≤ (1/2:ℝ)^k)]
    exact DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (negligible_ofReal_add hs hs)
  exact fun k ↦ ENNReal.ofReal_le_ofReal (comparison D B k)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
