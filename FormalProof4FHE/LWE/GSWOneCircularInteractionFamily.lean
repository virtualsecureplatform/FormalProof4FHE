import FormalProof4FHE.LWE.GSWOneCircularTail

/-! # The residual interaction bound at the fresh GSW parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Interaction
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem size (k : ℕ) : 2*(sourceDimension k * scale k ^ 2) = dimension k := by
  rw [← Extrapolate.cover, Extrapolate.dim, sourceDimension, mul_assoc]

theorem fits (k : ℕ) : sourceDimension k ≤ dimension k := by
  have hx : sourceDimension k ≤ Extrapolate.dim k :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  exact hx.trans (Extrapolate.fits k)

variable (D : ∀ k, ViewObserver k)

def test (k : ℕ) :=
  reduction (fits k) (scale k) (native k) (publicSamples k) (D k)

noncomputable def residual (k : ℕ) :=
  mass (scale k) (gap (fresh k) (native k) (publicSamples k) (D k))

set_option maxHeartbeats 600000 in
theorem circular_of_mass
    (ht : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (test D) k)))
    (he : negligible (fun k ↦ ENNReal.ofReal (residual D k * (1/2 : ℝ)^scale k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have hw := Restriction.wide_negligible (r := sourceDimension) (test D) ht
  let P : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  have hp (k : ℕ) : P.eval k = 2 * scale k + 1 := by simp [P, scale]
  have hc : negligible (fun k ↦ ENNReal.ofReal
      ((2 * ((2*scale k+1 : ℕ) : ℝ)) * LearningWithErrors.realAdvantage
        (binary (sourceDimension k) (Security.count k) (fresh k)) (test D k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hw (2*P))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, hp, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  have hb : negligible (fun k ↦ ENNReal.ofReal
      (((2*scale k+1 : ℕ) : ℝ) * (residual D k * (1/2 : ℝ)^scale k))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul he P)
    intro k
    rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
  intro k
  exact ENNReal.ofReal_le_ofReal
    (advantage_le_mass (fits k) _ _ _ _ (D k) (scale_pos k) (size k).le)

theorem circular_of_polynomial_mass
    (ht : negligible (fun k ↦ ENNReal.ofReal (Prefix.narrowCost (test D) k)))
    (P : Polynomial ℕ) (hp : ∀ᶠ k in Filter.atTop, residual D k ≤ ((P.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  apply circular_of_mass D ht
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible P)
  filter_upwards [hp] with k hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul hk ?_ (by positivity) (by positivity))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)

end FormalProof4FHE.LWE.GSWOneCircular.Interaction
