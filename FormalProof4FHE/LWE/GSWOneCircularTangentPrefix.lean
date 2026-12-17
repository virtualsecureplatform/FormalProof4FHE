import FormalProof4FHE.LWE.GSWOneCircularTangentDecay

/-! # A sufficient estimate allowing cancellation between different orders -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle

theorem sixth_decay :
    negligible (fun k ↦ ENNReal.ofReal ((1/2 : ℝ)^(scale k / 6))) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ by positivity) ?_
  refine SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _) ?_
  refine SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _) ?_
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [Filter.eventually_ge_atTop 24] with k hk
  apply ENNReal.ofReal_le_ofReal
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold scale; omega)

theorem prefix_decay (F : ∀ k, Interaction.Groups (dimension k) → ℝ)
    (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, ∀ m ≤ dimension k / 2 + 1,
      |prefixSum (F k) (scale k) m| ≤ ((P.eval k : ℕ) : ℝ) * 2^(scale k / 6)) :
    negligible (fun k ↦ ENNReal.ofReal
      |(-1:ℝ)^scale k * Extrapolate.difference (sourceDimension k) (scale k)
        (Interaction.mean (Interaction.high (scale k) (thin (F k))))|) := by
  let Q : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul sixth_decay (Q*P))
  filter_upwards [hp] with k hk
  have hq : Q.eval k = 2 * scale k + 1 := by simp [Q, scale]
  rw [Polynomial.eval_mul, hq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (prefix_bound _ (Interaction.size k).le _ hk).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : 2^(scale k/6) * ((1/2 : ℝ)^((scale k/6)+(scale k/6))) = (1/2 : ℝ)^(scale k/6) := by
    rw [pow_add, ← mul_assoc, ← mul_pow, show (2:ℝ) * (1/2) = 1 by norm_num, one_pow, one_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega :
      scale k/6 + scale k/6 ≤ scale k/3)) (by positivity)).trans_eq he

variable (D : ∀ k, ViewObserver k)

noncomputable def prefixAt (k m : ℕ) :=
  prefixSum (Clique.response (narrow k) (cutoff k) (High.observer Slot.full D k)) (scale k) m

theorem circular_of_prefix
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k)))
    (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, ∀ m ≤ dimension k / 2 + 1,
      |prefixAt D k m| ≤ ((P.eval k : ℕ) : ℝ) * 2^(scale k / 6)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_grid D hz hc]
  exact prefix_decay (fun k ↦ Clique.response (narrow k) (cutoff k)
    (High.observer Slot.full D k)) P hp

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
