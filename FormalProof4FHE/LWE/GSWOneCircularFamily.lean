import FormalProof4FHE.LWE.GSWOneCircularProduct

/-! # Binary-secret LWE reduction with an explicit weighted-product failure term -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters Reduction GSWSampling

def cutoff (k : ℕ) := scale k ^ 2 - 2 * scale k
def tolerance (k : ℕ) := 2 ^ (scale k ^ 2 - 4 * scale k)

noncomputable def overhead (m k : ℕ) : ℝ :=
  loss m (wideRadius k) (retries k) (narrowPrecision k + weight k)

theorem overhead_le (m k : ℕ) :
    overhead m k ≤ ((m * (scale k ^ 4 + 3) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hw : 1 ≤ weight k := by unfold weight; exact one_le_pow₀ (by decide)
  have hnum : narrowPrecision k + weight k ≤ (scale k ^ 4 + 1) * weight k := by
    unfold narrowPrecision
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hw) _
  have hden : weight k * 2 ^ k ≤ 2 * wideRadius k + 1 := by
    have h : 2 ^ k ≤ radius k := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    unfold wideRadius
    have := Nat.mul_le_mul_left (weight k) h
    omega
  have hf : ((narrowPrecision k + weight k : ℕ) : ℝ) / (2 * wideRadius k + 1) ≤
      ((scale k : ℝ) ^ 4 + 1) * (1 / 2 : ℝ) ^ k := by
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ k) hnum).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hden)
  unfold overhead loss
  push_cast at hf ⊢
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [retry_error_le_half_pow k]

theorem overhead_negligible (rows : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (overhead (rows.eval k) k)) := by
  apply negligible_of_le (g := fun k ↦
    ((rows.eval k * (scale k ^ 4 + 3) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
  · intro k
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal (overhead_le (rows.eval k) k)
  · have h := negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
      (rows * ((Polynomial.X + 1) ^ 4 + Polynomial.C 3))
    simpa [scale] using h

theorem family_le (k : ℕ) (hk : 3 ≤ k) (g : GSWGadget.Parameters (modulus k))
    (hb : g.base = 2) (hl : g.levels = scale k ^ 2)
    {r : ℕ} (H : Product.Builder (modulus k) (dimension k) r)
    (D : Observer g (dimension k) (publicSamples k)) :
    let n := dimension k
    let p := publicSamples k
    let m := errorCount g n p
    let A := liftObserver g n p D
    let C := Product.compiler g p (cutoff k) H
    advantage g n p (fresh k) D ≤
      (overhead m k + Pr[Product.miss g p (cutoff k) H (tolerance k) |
        tapes (narrow k) n r m].toReal +
        LearningWithErrors.realAdvantage (binary n (r + m) (narrow k))
          (reduce C (wideRadius k) (retries k) A)) +
      (LearningWithErrors.realAdvantage (binary n m (narrow k))
        (NoiseFlooding.reduction (fresh k) A) + overhead m k) := by
  intro n p m A C
  have hs : ∀ d : Fin g.levels, 2 ^ (d.val - cutoff k) * tolerance k ≤ 2 ^ cutoff k := by
    rw [hl]
    exact Product.scale_bound k hk
  have he := Product.failure_le g p (cutoff k) H (tolerance k) (narrowPrecision k) hb hs
    (narrow k) (narrow_support_bound k)
  refine (circular_le g n p C (narrow k) (wideRadius k) (retries k)
    (narrowPrecision k + weight k) _ (narrow_support_bound k) D).trans ?_
  refine add_le_add (add_le_add (add_le_add le_rfl
    (ENNReal.toReal_mono probEvent_ne_top he)) le_rfl) (add_le_add le_rfl ?_)
  unfold overhead loss
  gcongr
  exact Nat.le_add_right _ _


def native (k : ℕ) : GSWGadget.Parameters (modulus k) where
  base := 2
  levels := scale k ^ 2
  one_lt_base := by decide
  modulus_le_capacity := by unfold modulus; exact le_rfl

noncomputable def rowPolynomial : Polynomial ℕ :=
  let t := Polynomial.X + 1
  let n := 2 * t ^ 5
  let growth := (n + 1) * t ^ 2
  (growth + 2 * Polynomial.X + 1) + n * growth

theorem rowPolynomial_eval (k : ℕ) :
    rowPolynomial.eval k = errorCount (native k) (dimension k) (publicSamples k) := by
  simp [rowPolynomial, errorCount, native, publicSamples, growth, dimension,
    RecursiveFeatureBootstrapParameters.dimension, RecursiveFeaturePublicKeyParameters.dimension,
    binaryDimension, scale]

theorem native_overhead_negligible :
    negligible (fun k ↦ ENNReal.ofReal
      (overhead (errorCount (native k) (dimension k) (publicSamples k)) k)) := by
  simpa only [rowPolynomial_eval] using overhead_negligible rowPolynomial

end FormalProof4FHE.LWE.GSWOneCircular
