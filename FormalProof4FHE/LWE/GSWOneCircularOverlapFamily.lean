import FormalProof4FHE.LWE.GSWOneCircularOverlapCorrelation

/-! # A linear loss for the full stored-key parity reduction -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem room (k : ℕ) (hk : 7 ≤ k) : dimension k < 2 ^ cutoff k := by
  have ht : 8 ≤ scale k := by unfold scale; omega
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  calc
    _ = 2 * scale k ^ 5 := hn
    _ ≤ 2 * (2 ^ scale k) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (scale k * 5 + 1) := by rw [← pow_mul, pow_succ _ (scale k * 5), mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by
      unfold cutoff
      have : 8 * scale k ≤ scale k ^ 2 := by nlinarith
      omega)

variable {d : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

noncomputable def residual (k : ℕ) :=
  bias (cutoff k) (narrow k) (High.observer e D k)

theorem linear_bound (k : ℕ) (hk : 7 ≤ k) (hi : d k ≤ dimension k) :
    |Core.tableGap e D k - (d k + 1:ℝ) * residual e D k| ≤ High.binaryCost e D k :=
  comparison (cutoff k) (narrow k) (High.observer e D k)
    (r := scale k ^ 2) (by simp [modulus]) (hi.trans_lt (room k hk))

theorem circular_iff_overlap
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (High.binaryCost e D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual e D k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  constructor
  · intro ht
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht hb)
    filter_upwards [Filter.eventually_ge_atTop 7] with k hk
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ residual e D k := abs_nonneg _
    refine (le_mul_of_one_le_left hp (show (1 : ℝ) ≤ d k + 1 by simp)).trans ?_
    linarith [(abs_le.mp (linear_bound e D k hk (hi k))).1]
  · intro hr
    let P : Polynomial ℕ := 2 * (Polynomial.X + 1)^5 + 1
    have hp (k : ℕ) : P.eval k = dimension k + 1 := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    refine negligible_of_eventuallyLE ?_ (negligible_add (negligible_polynomial_mul hr P) hb)
    filter_upwards [Filter.eventually_ge_atTop 7] with k hk
    simp only [Pi.add_apply, hp]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_trans ?_ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_add, Nat.cast_one]
    have hp' := mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (hi k) : (d k:ℝ) ≤ dimension k) (le_refl 1))
      (show 0 ≤ residual e D k from abs_nonneg _)
    linarith [(abs_le.mp (linear_bound e D k hk (hi k))).2]

end FormalProof4FHE.LWE.GSWOneCircular.Overlap
