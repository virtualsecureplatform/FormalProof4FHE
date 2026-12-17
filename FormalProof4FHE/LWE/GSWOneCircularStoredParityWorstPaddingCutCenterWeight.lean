import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAssemblyFamily

/-! # Uniform secret assignments on a selected set of coordinates -/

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


theorem center_balance (u : Centers k m) (p q : Fin m → Bool) :
    (𝔼 s : Secret k, if p = s ∘ u then (1:ℝ) else 0) =
    (𝔼 s : Secret k, if q = s ∘ u then (1:ℝ) else 0) := by
  let φ := fun (s : Secret k) i ↦ xor (s i)
    (xor (fillCenters k u p i) (fillCenters k u q i))
  have hi' : Function.Involutive φ := by
    intro s
    funext i
    simp [φ]
  apply Fintype.expect_equiv hi'.toPerm
  intro s
  have he : p = s ∘ u ↔ q = φ s ∘ u := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    simp only [Function.comp_apply,φ,fillCenters,u.injective.extend_apply]
    cases p i <;> cases q i <;> cases s (u i) <;> decide
  change (if p = s ∘ u then (1:ℝ) else 0) = if q = φ s ∘ u then 1 else 0
  simp only [he]

theorem center_weight (u : Centers k m) (p : Fin m → Bool) :
    (2:ℝ)^m * (𝔼 s : Secret k, if p = s ∘ u then (1:ℝ) else 0) = 1 := by
  have h : (∑ q : Fin m → Bool, 𝔼 s : Secret k, if q = s ∘ u then (1:ℝ) else 0) = 1 := by
    rw [← Finset.expect_sum_comm]
    simp
  simp_rw [center_balance k u _ p] at h
  simpa using h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
