import FormalProof4FHE.LWE.GSWOneCircularShuffleLinear

/-! # Removing any fixed linear range using only the two binary LWE dimensions -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem transfer (x y : ℕ → ℝ) (he : negligible (fun k ↦ ENNReal.ofReal |x k - y k|)) :
    negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ negligible (fun k ↦ ENNReal.ofReal |y k|) := by
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm (x k)]
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
      ((le_abs_self _).trans (abs_abs_sub_abs_le _ _)))

variable (D : ∀ k, ViewObserver k)

def repeated (n k : ℕ) :=
  test (partition k) (cutoff k)
    (iterate (partition k) (cutoff k) (High.observer Slot.full D k) (scale k) n) (scale k)

noncomputable def cost (n k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) ((dimension k).choose 2)
    (narrow k)) (repeated D n k)

noncomputable def response (n k : ℕ) :=
  moment (scale k^2) (sourceDimension k) (scale k) n (Interaction.coeff (Color.profile D k))

theorem step_error (n : ℕ) (hc : negligible (fun k ↦ ENNReal.ofReal (cost D n k))) :
    negligible (fun k ↦ ENNReal.ofReal |response D (n+1) k - response D n k|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc (Sides.lossPolynomial^(n+1)))
  intro k
  rw [Polynomial.eval_pow, Sides.loss, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_pow]
  apply ENNReal.ofReal_le_ofReal
  have he := step_delta (partition k) (cutoff k) (narrow k) (High.observer Slot.full D k)
    (scale k) (by simp) n
  unfold response Color.profile cost repeated
  rw [he, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤
    ((Sides.factor (scale k) : ℝ)^2)^(n+1)), advantage_eq_boolDistAdvantage]
  exact le_rfl

theorem circular_iff_power (n : ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j < n, negligible (fun k ↦ ENNReal.ofReal (cost D j k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |response D n k|) := by
  induction n with
  | zero =>
    rw [Core.circular_iff_block Slot.full D
      (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
    have he (k : ℕ) : |response D 0 k| = Core.tableGap Slot.full D k := by
      unfold response Color.profile
      rw [← moment_eq (partition k) (cutoff k) (narrow k) (High.observer Slot.full D k)
        (scale k) (by simp), pow_zero, one_mul, iterate, Color.clean]
      rfl
    simp_rw [he]
  | succ n ih =>
    exact (ih fun j hj ↦ hc j (by omega)).trans
      (transfer _ _ (step_error D n (hc n (by omega)))).symm

noncomputable def above (c k : ℕ) :=
  rest (sourceDimension k) (scale k) c (Color.profile D k)

theorem low_error (c : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal |response D (rounds c) k - above D c k|) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [Filter.eventually_ge_atTop (8+c^2)] with k hk
  apply ENNReal.ofReal_le_ofReal
  have hr : 8 ≤ scale k := by unfold scale; omega
  have hc : c^2 ≤ scale k := by unfold scale; omega
  have hm : 0 < sourceDimension k := pow_pos (scale_pos k) _
  refine (truncate_linear (sourceDimension k) (scale k) c (Color.profile D k)
    (value_bound _ _ _) hm hr hc (space k (by omega)) ?_).trans ?_
  · rw [← Interaction.size k, sourceDimension]
    exact le_of_eq (by ring)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)

theorem circular_iff_above (c : ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j < rounds c, negligible (fun k ↦ ENNReal.ofReal (cost D j k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |above D c k|) :=
  (circular_iff_power D _ hz hc).trans (transfer _ _ (low_error D c))

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
