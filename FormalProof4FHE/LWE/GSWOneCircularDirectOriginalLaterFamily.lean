import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalLater

/-! # Simultaneous control of the late predictions under one narrow LWE bound -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

def tester (k : ℕ) :=
  letI : NeZero (dimension k) := ⟨by
    rw [← size_eq]
    simp [size]⟩
  pooled (native k) (publicSamples k) (D k) (h k)

noncomputable def doubleCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (tester h D k))

noncomputable def allowance (k : ℕ) :=
  32 * ((dimension k:ℝ) * LearningWithErrors.realAdvantage
    (binary (d k) (count k + count k) (fresh k)) (tester h D k)) +
    18 * ((count k:ℝ) * (1/2:ℝ)^retries k)^2

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (allowance h D k)) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (count k + count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  have hw : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (d k) (count k + count k) (fresh k)) (tester h D k))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine (zero_narrow (d k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) (tester h D k)).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _
  unfold allowance
  apply negligible_ofReal_add
  · refine negligible_of_le ?_ (negligible_polynomial_mul hw (32 * size))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, size_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 32, Nat.cast_ofNat, mul_assoc]
  · refine negligible_of_le ?_ (negligible_polynomial_mul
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

theorem all_later (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k)))
    (v : ∀ k, Fin (dimension k)) (hv : ∀ᶠ k in Filter.atTop, d k ≤ (v k).val) :
    negligible (fun k ↦ ENNReal.ofReal
      (𝔼 s, (success (native k) (publicSamples k) (D k) (fresh k) s (v k) - 1/2)^2)) := by
  refine negligible_of_eventuallyLE ?_ (decay h D hc)
  filter_upwards [hv] with k hk
  let inst : NeZero (dimension k) := ⟨by have := (v k).isLt; omega⟩
  exact ENNReal.ofReal_le_ofReal
    (later (native k) (publicSamples k) (D k) (h k) (wideRadius k) (retries k) (v k) hk)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame
