import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalBound

/-! # Clean-key prediction criterion for the existing fresh GSW family -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
open Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def size : Polynomial ℕ := 2 * (Polynomial.X + 1)^5

theorem size_eq (k : ℕ) : size.eval k = dimension k := by
  simp [size, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]

noncomputable def prediction (k : ℕ) :=
  bias (native k) (publicSamples k) (D k) (fresh k)

noncomputable def ordinary (k : ℕ) :=
  lwe (native k) (publicSamples k) (D k) (fresh k)

theorem residual :
    negligible (fun k ↦ ENNReal.ofReal
      |response D k ∅ - 2 * ordinary D k - (dimension k : ℝ) * prediction D k|) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible ((size+2)*rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, size_eq, rowPolynomial_eval,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul (dimension k + 2),
    Nat.cast_add (dimension k) 2, Nat.cast_ofNat, mul_assoc (↑(dimension k) + 2 : ℝ)]
  apply ENNReal.ofReal_le_ofReal
  refine (bounded_gap (native k) (publicSamples k) (D k) (wideRadius k) (retries k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

theorem circular_iff_clean_prediction
    (hl : negligible (fun k ↦ ENNReal.ofReal |ordinary D k|)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |prediction D k|) := by
  have he : negligible (fun k ↦ ENNReal.ofReal
      |response D k ∅ - (dimension k : ℝ) * prediction D k|) := by
    refine negligible_of_le ?_ (negligible_ofReal_add (residual D) (negligible_ofReal_add hl hl))
    intro k
    apply ENNReal.ofReal_le_ofReal
    generalize response D k ∅ = a, (dimension k : ℝ) * prediction D k = b, ordinary D k = c
    have h := abs_add_le (a - 2*c - b) (c+c)
    rw [show a - 2*c - b + (c+c) = a-b by ring] at h
    exact h.trans (add_le_add le_rfl (abs_add_le _ _))
  simp_rw [← origin]
  unfold response at he
  rw [Internal.Shuffle.transfer _ _ he]
  constructor
  · intro h
    refine negligible_of_le ?_ h
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (dimension k) : (0:ℝ) ≤ _)]
    apply le_mul_of_one_le_left (abs_nonneg _)
    have hp : 1 ≤ dimension k := by
      rw [← size_eq]
      change 0 < _
      simp [size]
    exact_mod_cast hp
  · intro h
    refine negligible_of_le ?_ (negligible_polynomial_mul h size)
    intro k
    rw [size_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (dimension k) : (0:ℝ) ≤ _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original
