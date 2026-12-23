import FormalProof4FHE.LWE.GSWOneCircularWeakCompilerPairs

/-! # A fixed inverse-square error threshold for the fixed-pair algorithm -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security Reduction
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {r : ℕ → ℕ} (H : ∀ k, Algorithm k (r k))

def plan (k : ℕ) : Plan k (r k) :=
  Product.compiler (native k) (publicSamples k) (cutoff k) (ordered (first k) (second k) (H k))

theorem failure (k : ℕ) (hk : 3 ≤ k) :
    1 - probability (plan H) k ≤ ((dimension k).choose 2:ℝ) * (pairError H k).toReal := by
  let B := ordered (first k) (second k) (H k)
  have ha := Product.failure_le (native k) (publicSamples k) (cutoff k) B (tolerance k)
    (narrowPrecision k) rfl (Product.scale_bound k hk) (narrow k) (narrow_support_bound k)
  have hb := joint_le (first k) (second k) (H k) (distinct k) (native k)
    (publicSamples k) (cutoff k) (tolerance k) (narrow k)
  have hc := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) probEvent_ne_top) (ha.trans hb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hc
  rw [probability, rate, sub_sub_cancel]
  exact hc

theorem threshold {n : ℕ} (hn : 2 ≤ n) {p e : ℝ} (he : 0 ≤ e)
    (hp : 1 - p ≤ (n.choose 2:ℝ) * e) (ht : (n:ℝ)^2 * e ≤ 2) :
    1 ≤ (n:ℝ) * p := by
  have hc : 2 * (n.choose 2:ℝ) ≤ (n:ℝ) * (n - 1:ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ n by omega)]
    exact_mod_cast (show 2 * n.choose 2 ≤ n * (n-1) by
      rw [Nat.choose_two_right, Nat.mul_comm 2]
      exact Nat.div_mul_le_self _ _)
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ) * e by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)
  linarith

theorem sufficient_of_pair
    (h : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * (pairError H k).toReal ≤ 2) :
    Sufficient (plan H) size := by
  unfold Sufficient
  filter_upwards [h, Filter.eventually_ge_atTop 3] with k ht hk
  rw [size_eq]
  exact threshold (dimension_ge k) ENNReal.toReal_nonneg (failure H k hk) ht

theorem circular_of_pair (D : ∀ k, ViewObserver k)
    (h : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * (pairError H k).toReal ≤ 2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (cost (plan H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) :=
  circular (plan H) D size (sufficient_of_pair H h) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
