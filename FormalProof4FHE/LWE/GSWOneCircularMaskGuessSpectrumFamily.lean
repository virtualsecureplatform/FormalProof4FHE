import FormalProof4FHE.LWE.GSWOneCircularMaskGuessSpectrum

/-! # Removing both extreme sizes and secret-dependent sets of Walsh coefficients -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (A : ∀ k, Bits (dimension k) → Finset (Bits (r k)))

noncomputable def scaleAt (k : ℕ) :=
  size (native k) (publicSamples k) (fresh k) (D k) (E k)

noncomputable def remaining (k : ℕ) :=
  tail (native k) (publicSamples k) (fresh k) (D k) (E k) (A k)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (scaleAt D E k)) := by
  apply Tangent.Joint.decay
  apply Tangent.Joint.decay
  have hw := double_wide (r := r) (check D E) hc
  refine negligible_of_le ?_ (negligible_polynomial_mul hw 16)
  intro k
  rw [scaleAt, size, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (mul_nonneg (by norm_num) (advantage_nonneg _ _)),
    ENNReal.ofReal_mul (by norm_num)]
  norm_num [check]

theorem circular_iff (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, (𝔼 s, ((A k s).card : ℝ)) * (scaleAt D E k)^2 ≤
      ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D E A k|) := by
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul (decay D E hc) (2 + P))
  filter_upwards [hp] with k hk
  rw [Polynomial.eval_add, show Polynomial.eval k (2 : Polynomial ℕ) = 2 by simp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_add, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  refine (bound (native k) (publicSamples k) (fresh k) (D k) (E k) (A k)).trans ?_
  rw [add_mul, pow_succ, ← mul_assoc _ (_^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))

theorem band (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D E (fun _ _ ↦ ∅) k|) := by
  apply circular_iff D E _ 0 _ hc
  simp

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
