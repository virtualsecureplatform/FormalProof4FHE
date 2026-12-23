import FormalProof4FHE.LWE.GSWOneCircularHigh

/-! # The remaining high-digit comparison under binary LWE -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

def observer (k : ℕ) := Core.test (e k) (cutoff k) (native k) (publicSamples k)
  (wideRadius k) (retries k) (D k)

noncomputable def binaryCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) ((d k).choose 2) (narrow k))
    (reduction (cutoff k) (observer e D k))

noncomputable def remaining (k : ℕ) := step (cutoff k) (narrow k) (observer e D k)

theorem circular_iff_high
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (binaryCost e D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remaining e D k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  have h (k : ℕ) : |Core.tableGap e D k -
      (((d k).choose 2 + 1 : ℕ) : ℝ) * remaining e D k| ≤ binaryCost e D k :=
    comparison (cutoff k) (narrow k) (observer e D k)
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ remaining e D k := abs_nonneg _
    refine (le_mul_of_one_le_left hp (by norm_cast; omega :
      (1 : ℝ) ≤ ((d k).choose 2 + 1 : ℕ))).trans ?_
    linarith [(abs_le.mp (h k)).1]
  · intro hr
    let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5)^2 + 1
    have hp (k : ℕ) : P.eval k = dimension k ^ 2 + 1 := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    have hm : negligible (fun k ↦ ENNReal.ofReal
        ((((d k).choose 2 + 1 : ℕ) : ℝ) * remaining e D k)) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hr P)
      intro k
      rw [hp, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add ?_ le_rfl)) (by positivity)
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (hi k) ((Nat.sub_le _ _).trans (hi k)))
    refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (h k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.High
