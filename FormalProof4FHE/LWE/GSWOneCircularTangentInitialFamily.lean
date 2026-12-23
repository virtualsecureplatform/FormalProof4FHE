import FormalProof4FHE.LWE.GSWOneCircularTangentInitial

/-! # Dropping a logarithmic prefix of the scalar path at full LWE dimension -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Initial
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (c : ℕ) (D : ∀ k, ViewObserver k)

def length (k : ℕ) := min (dimension k - 2) (c * Nat.log 2 (k+1))
def rest (k : ℕ) := dimension k - length c k - 2

theorem size (k : ℕ) : dimension k = length c k + rest c k + 2 := by
  have hd : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have hp : 0 < scale k ^ 5 := pow_pos (scale_pos k) _
  unfold rest length
  omega

noncomputable def loss : Polynomial ℕ :=
  (2 * (Polynomial.X + 1)^5) * (Polynomial.X + 1)^c * 4

theorem loss_le (k : ℕ) :
    (length c k + 1) * 2^(length c k) * 4 ≤ (loss c).eval k := by
  have he : (loss c).eval k = dimension k * (k+1)^c * 4 := by
    simp [loss, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [he]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (by have := size c k; omega) ?_)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ?_
  rw [Nat.mul_comm c, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) c

def challenge (k : ℕ) :=
  Joint.test (narrow k) (zeroReduction D k)
    (Twin.test (cutoff k) (High.observer Slot.full D k) (draw (length c k)))

noncomputable def expense (k : ℕ) :=
  let N := (dimension k).choose 2
  LearningWithErrors.realAdvantage (binary (dimension k) (count k + (N+N)) (narrow k))
    (challenge c D k)

noncomputable def pairCost (k : ℕ) :=
  cost (length c k) (narrow k) (cutoff k) (High.observer Slot.full D k)

theorem identity (k : ℕ) :
    4 * expense c D k = (zeroCost D k)^2 + (pairCost c D k)^2 :=
  Joint.exact_cost (narrow k) (zeroReduction D k)
    (Twin.test (cutoff k) (High.observer Slot.full D k) (draw (length c k)))

noncomputable def mass (k : ℕ) :=
  ∑ j : Fin (length c k+1), power (narrow k) (cutoff k) (High.observer Slot.full D k) j.val

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (pairCost c D k))) :
    negligible (fun k ↦ ENNReal.ofReal (mass c D k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc (loss c))
  intro k
  refine (ENNReal.ofReal_le_ofReal (total (length c k) (narrow k) (cutoff k)
    (High.observer Slot.full D k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  have he : ENNReal.ofReal ((((length c k+1:ℕ):ℝ) * 2^length c k * 4)) ≤
      (((loss c).eval k : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast loss_le c k
  exact mul_le_mul_of_nonneg_right he (by positivity)

noncomputable def initial (k : ℕ) :=
  signedGap (narrow k) (cutoff k) (High.observer Slot.full D k) (length c k)

noncomputable def remainingGap (k : ℕ) :=
  tailGap (length c k) (narrow k) (cutoff k) (High.observer Slot.full D k) (rest c k)

theorem last_le (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    f n ≤ ∑ j : Fin (n+1), f j.val :=
  Finset.single_le_sum (f := fun j : Fin (n+1) ↦ f j.val)
    (fun j _ ↦ hf j.val) (Finset.mem_univ (Fin.last n))

theorem initial_decay (hc : negligible (fun k ↦ ENNReal.ofReal (pairCost c D k))) :
    negligible (fun k ↦ ENNReal.ofReal |initial c D k|) := by
  apply Joint.decay
  refine negligible_of_le ?_ (decay c D hc)
  intro k
  rw [sq_abs]
  apply ENNReal.ofReal_le_ofReal
  refine (squared (narrow k) (cutoff k) (High.observer Slot.full D k) (length c k)).trans ?_
  refine last_le (length c k) (power (narrow k) (cutoff k) (High.observer Slot.full D k)) ?_
  intro j
  unfold power
  exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem circular_iff (hc : negligible (fun k ↦ ENNReal.ofReal (expense c D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remainingGap c D k)) := by
  have hh := negligible_ofReal_add hc hc
  have h4 : negligible (fun k ↦ ENNReal.ofReal (4 * expense c D k)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hh hh)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)) := by
    apply Joint.decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  have hb : negligible (fun k ↦ ENNReal.ofReal (pairCost c D k)) := by
    apply Joint.decay
    refine negligible_of_le ?_ h4
    intro k
    rw [identity]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
  have hi := initial_decay c D hb
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  have he (k : ℕ) : |Core.tableGap Slot.full D k -
      ((rest c k+1 : ℕ) : ℝ) * remainingGap c D k| ≤ |initial c D k| := by
    rw [table_eq, remainingGap, ← remaining _ _ _ _ _ (size c k)]
    change abs (abs (Tangent.response D k) - abs (initial c D k - Tangent.response D k)) ≤ _
    rw [abs_sub_comm (initial c D k)]
    exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_cancel])
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hi)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ remainingGap c D k := abs_nonneg _
    refine (le_mul_of_one_le_left hp (by norm_cast; omega :
      (1 : ℝ) ≤ ((rest c k+1 : ℕ) : ℝ))).trans ?_
    linarith [(abs_le.mp (he k)).1]
  · intro hr
    have hm : negligible (fun k ↦ ENNReal.ofReal
        (((rest c k+1 : ℕ) : ℝ) * remainingGap c D k)) := by
      let P : Polynomial ℕ := 2 * (Polynomial.X+1)^5
      refine negligible_of_le ?_ (negligible_polynomial_mul hr P)
      intro k
      have hp : P.eval k = dimension k := by
        simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
          RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
      rw [hp, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := size c k; omega))
        (by positivity)
    refine negligible_of_le ?_ (negligible_ofReal_add hm hi)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Path.Initial
