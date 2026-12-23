import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalInterval

/-! # Total conditional prediction error on a logarithmic interval -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

theorem interval_decay (hc : negligible (fun k ↦ ENNReal.ofReal (narrowCost h D k)))
    (j : ℕ → ℕ) (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, 2^(d k - j k) ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 s, ∑ i ∈ Finset.Ico (j k) (d k),
      loss (native k) (publicSamples k) (D k) (fresh k) s i)) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (18 * ((count k:ℝ) * (1/2:ℝ)^retries k)^2)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul
      DiscreteGaussianTail.half_pow_negligible (18 * rowPolynomial^2))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, rowPolynomial_eval,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 18,
      Nat.cast_ofNat, Nat.cast_pow, mul_pow, ← pow_mul, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold retries scale
    nlinarith

  refine negligible_of_eventuallyLE ?_ (negligible_add
    (negligible_polynomial_mul (decay h D hc) P) (negligible_polynomial_mul ht size))
  filter_upwards [hp] with k hk
  by_cases hj : j k < d k
  · rw [Pi.add_apply, size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_trans (ENNReal.ofReal_le_ofReal
      (interval (native k) (publicSamples k) (D k) (h k) (wideRadius k) (retries k) hj)) ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
      (ENNReal.ofReal_le_ofReal ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (h k)))
        (by positivity)
  · simp [Finset.Ico_eq_empty_of_le (Nat.le_of_not_gt hj)]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
