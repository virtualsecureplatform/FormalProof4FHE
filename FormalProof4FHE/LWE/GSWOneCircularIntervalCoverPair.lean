import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverFamily

/-! # The fixed-pair theorem at polynomial relative precision -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

variable {r : ℕ → ℕ} (H : ∀ k, Algorithm k (r k))

noncomputable def error (k : ℕ) : ℝ≥0∞ :=
  Pr[Pair.fails (first k) (second k) (H k) (levelAt k) (precision k) |
    Pair.instanceDraw (dimension k) (r k) (narrow k)]

def plan (k : ℕ) : Plan k (r k) :=
  Product.compiler (native k) (publicSamples k) (levelAt k) (ordered (first k) (second k) (H k))

theorem failure (k : ℕ) (hk : Ready k) :
    1 - joint (plan H) k ≤ ((dimension k).choose 2:ℝ) * (error H k).toReal := by
  let B := ordered (first k) (second k) (H k)
  have ha := Product.failure_le (native k) (publicSamples k) (levelAt k) B (precision k)
    (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k)
  have hb := joint_le (first k) (second k) (H k) (distinct k) (native k)
    (publicSamples k) (levelAt k) (precision k) (narrow k)
  have hc := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) probEvent_ne_top) (ha.trans hb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hc
  rw [joint, rate, sub_sub_cancel]
  exact hc

theorem sufficient_of_pair
    (h : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * (error H k).toReal ≤ 2) :
    Enough (plan H) size := by
  unfold Enough
  filter_upwards [h, eventually_ready] with k ht hk
  rw [size_eq]
  exact threshold (dimension_ge k) ENNReal.toReal_nonneg (failure H k hk) ht

theorem circular_of_pair (D : ∀ k, ViewObserver k)
    (h : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * (error H k).toReal ≤ 2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap (plan H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  circular (plan H) D size (sufficient_of_pair H h) hz hc


end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
