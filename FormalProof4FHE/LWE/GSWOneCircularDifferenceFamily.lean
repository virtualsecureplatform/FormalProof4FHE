import FormalProof4FHE.LWE.GSWOneCircularDifference

/-! # A sufficient bound on the response of a stored-key observer -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def dim (k : ℕ) := 2 * scale k ^ 3

theorem cover (k : ℕ) : dim k * scale k ^ 2 = dimension k := by
  simp only [dim, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, mul_one, mul_assoc, ← pow_add]

theorem fits (k : ℕ) : dim k ≤ dimension k := by
  rw [← cover]
  exact Nat.le_mul_of_pos_right _ (pow_pos (scale_pos k) _)

variable (D : ∀ k, ViewObserver k)

def test (k : ℕ) := reduction (fits k) (scale k) (native k) (publicSamples k) (D k)

noncomputable def curve (k : ℕ) :=
  response (fresh k) (native k) (publicSamples k) (D k)

noncomputable def error (k : ℕ) :=
  |difference (dim k) (scale k) (curve D k)|

theorem circular_of_difference
    (ht : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (test D) k)))
    (he : negligible (fun k ↦ ENNReal.ofReal (error D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have hw := Restriction.wide_negligible (r := dim) (test D) ht
  let P : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1) + 1)
  have hp (k : ℕ) : P.eval k = 2 * (2 * scale k + 1) := by simp [P, scale]
  have hc : negligible (fun k ↦ ENNReal.ofReal
      ((2 * ((2*scale k+1 : ℕ) : ℝ)) * LearningWithErrors.realAdvantage
        (binary (dim k) (count k) (fresh k)) (test D k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
    intro k
    rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_mul, Nat.cast_ofNat]
  refine negligible_of_le ?_ (negligible_ofReal_add he hc)
  intro k
  exact ENNReal.ofReal_le_ofReal (bound (fits k) (scale k) _ _ _ (D k))

theorem circular_of_approximation
    (ht : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (test D) k)))
    (P : ℕ → Polynomial ℝ) (hp : ∀ k, (P k).natDegree < scale k)
    (ε : ℕ → ℝ) (he : negligible (fun k ↦ ENNReal.ofReal (ε k)))
    (ha : ∀ k i, i ≤ 2 * scale k →
      let j := node (dim k) (scale k) i
      |curve D k j - (P k).eval (j : ℝ)| ≤ ε k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply circular_of_difference D ht
  let B : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  have hb (k : ℕ) : B.eval k = 2 * scale k + 1 := by simp [B, scale]
  refine negligible_of_le ?_ (negligible_polynomial_mul he B)
  intro k
  rw [hb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (approximation _ _ _ (P k) (hp k) _ (ha k))

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
