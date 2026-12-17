import FormalProof4FHE.LWE.GSWOneCircularShuffleSparse

/-! # Random block layouts and a cubic cutoff at the fresh GSW parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def challenge (k : ℕ) :=
  test (partition k)
    (cutoff k) (High.observer Slot.full D k) (scale k)

noncomputable def binaryGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) ((dimension k).choose 2)
    (narrow k)) (challenge D k)

noncomputable def remaining (k : ℕ) :=
  remainder (scale k^2) (sourceDimension k) (scale k) (Interaction.coeff (Color.profile D k))

theorem error (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remaining D k)|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc Sides.lossPolynomial)
  intro k
  rw [Sides.loss, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
  exact ENNReal.ofReal_le_ofReal (comparison (partition k) (cutoff k) (narrow k)
    (High.observer Slot.full D k) (scale k) (by simp))

theorem circular_iff_average
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D k|) := by
  have he := error D hc
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem space (k : ℕ) (hk : 1 ≤ k) :
    scale k^2 * sourceDimension k + 4*scale k ≤ dimension k := by
  have hr : 2 ≤ scale k := by unfold scale; omega
  have ht : 4 ≤ scale k^4 := by
    exact le_trans (by decide : 4 ≤ 2^4) (Nat.pow_le_pow_left hr _)
  rw [← Interaction.size k, sourceDimension]
  nlinarith [Nat.mul_le_mul_right (scale k) ht]

noncomputable def low (k : ℕ) :=
  sparseMass (scale k) (Interaction.coeff (Color.profile D k))

noncomputable def high (k : ℕ) :=
  dense (sourceDimension k) (scale k) (Interaction.coeff (Color.profile D k))

theorem tail_error (P : Polynomial ℕ)
    (hl : ∀ᶠ k in Filter.atTop, low D k ≤ (2:ℝ)^scale k * P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal |remaining D k - high D k|) := by
  let Q : Polynomial ℕ := (2 * (Polynomial.X + 1) + 1)^2 * P
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible Q)
  filter_upwards [hl, Filter.eventually_ge_atTop 1] with k h hk
  have hp : Q.eval k = (2 * scale k + 1)^2 * P.eval k := by simp [Q, scale]
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_pow]
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < sourceDimension k := pow_pos (scale_pos k) _
  refine (truncate _ _ (Interaction.coeff (Color.profile D k)) (scale_pos k) hm
    (space k hk)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ (1/2:ℝ)^(2*scale k))).trans ?_
  rw [← mul_assoc, two_mul, pow_add, mul_assoc _ _ ((2:ℝ)^scale k), ← mul_pow,
    show (1/2:ℝ)*2 = 1 by norm_num, one_pow, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) (by positivity)

theorem circular_iff_dense (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D k)))
    (hl : ∀ᶠ k in Filter.atTop, low D k ≤ (2:ℝ)^scale k * P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |high D k|) := by
  rw [circular_iff_average D hz hc]
  have he := tail_error D P hl
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm (remaining D k)]
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
      ((le_abs_self _).trans (abs_abs_sub_abs_le _ _)))

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
