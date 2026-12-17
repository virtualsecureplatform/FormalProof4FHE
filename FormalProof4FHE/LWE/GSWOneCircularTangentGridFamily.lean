import FormalProof4FHE.LWE.GSWOneCircularTangentGridMass

/-! # A growing cutoff for the original mismatch-clique response -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  test (cutoff k) (High.observer Slot.full D k) (sourceDimension k) (scale k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) ((dimension k).choose 2)
    (narrow k)) (challenge D k)

noncomputable def remaining (k : ℕ) :=
  residual (narrow k) (cutoff k) (High.observer Slot.full D k) (sourceDimension k) (scale k)

noncomputable def mass (k : ℕ) :=
  orderMass (Clique.response (narrow k) (cutoff k) (High.observer Slot.full D k)) (scale k)

theorem circular_iff_grid
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D k|) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  simp_rw [table_eq]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1) + 1)
  refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
  intro k
  have hn := Interaction.size k
  have hp : P.eval k = 2 * (2 * scale k + 1) := by simp [P, scale]
  rw [remaining, Tangent.response, comparison _ _ _ _ _ (by omega), hp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat]
  exact le_rfl

theorem circular_of_mass
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k)))
    (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, mass D k ≤ ((P.eval k : ℕ) : ℝ) * 2^scale k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_grid D hz hc]
  let Q : Polynomial ℕ := 2 * (Polynomial.X + 1) + 1
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (Q*P))
  filter_upwards [hp] with k hk
  have hq : Q.eval k = 2 * scale k + 1 := by simp [Q, scale]
  rw [Polynomial.eval_mul, hq, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, remaining, residual, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (residual_bound _ (scale_pos k) (Interaction.size k).le).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (1/4 : ℝ)^scale k)).trans ?_
  rw [mul_assoc, ← mul_pow, show (2:ℝ) * (1/4) = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) (Nat.cast_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
