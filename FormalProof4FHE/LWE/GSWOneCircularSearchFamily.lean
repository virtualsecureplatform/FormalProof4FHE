import FormalProof4FHE.LWE.GSWOneCircularSearchScale

/-! # A sufficient single-table search bound for the fresh stored-key game -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Query
open High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d h : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hh : ∀ k, h k ≤ d k)

noncomputable def recovery (h : ℕ → ℕ) (p k : ℕ) :=
  chance (cutoff k) (narrow k) (High.observer e D k) (h k) (digits k) (depth p k)

theorem query_count (hi : ∀ k, d k ≤ dimension k) (p k : ℕ) :
    d k * 2 ^ depth p k ≤ ((2 * (Polynomial.X+1)^5) * poly p).eval k := by
  rw [Polynomial.eval_mul]
  have he : (2 * (Polynomial.X+1)^5 : Polynomial ℕ).eval k = dimension k := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [he]
  exact Nat.mul_le_mul (hi k) (by have := depth_upper p k; omega)

theorem circular_of_search
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k)))
    (hr : ∀ p, negligible (fun k ↦ ENNReal.ofReal (recovery e D h p k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_digit e D hh lo hi hz hb).mpr
  refine decay hi (digitBias e D h) (recovery e D h) (fun _ ↦ abs_nonneg _) ?_ ?_ hr
  · intro p k
    unfold recovery chance BoundedMoment.expectation
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · intro p k
    exact search_bound (cutoff k) (narrow k) (High.observer e D k) (h k) (digits k) (depth p k)

end FormalProof4FHE.LWE.GSWOneCircular.Query
