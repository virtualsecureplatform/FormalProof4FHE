import FormalProof4FHE.LWE.GSWOneCircularLines

/-! # A cutoff on the number of distinct products in the full stored-key reduction -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Lines
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Interaction

def family (k : ℕ) := blocks (fits k)

theorem width_bound (k : ℕ) : width k ≤ scale k ^ 3 := by
  have h : width k ^ 2 ≤ scale k ^ 5 := Nat.sqrt_le' _
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (h.trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (scale_pos k) (by decide)))

theorem prime_bound (k : ℕ) : prime k ≤ 2 * scale k ^ 3 :=
  (spec k).2.2.trans (Nat.mul_le_mul_left _ (width_bound k))

abbrev Rows (k : ℕ) := Groups ((dimension k).choose 2)

def hit (k : ℕ) (A : Rows k) := Internal.touches (family k) A

theorem distinct (k : ℕ) (A : Rows k) : (hit k A).card ≤ A.card :=
  touches_le (spec k).2.1.le (fits k) A

noncomputable def weight (k : ℕ) (A : Rows k) :=
  (Sides.multiplier 1 (prime k) (hit k A))^2

theorem weight_range (k : ℕ) (A : Rows k) : 0 ≤ weight k A ∧ weight k A ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  rw [weight, Sides.kernel_eq 1 (prime k) (by simp), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Sides.kernel_unit _ _ _ _)

theorem vanish (k : ℕ) (A : Rows k) (h : A.card < prime k) : weight k A = 0 := by
  rw [weight, Sides.multiplier_zero 1 (prime k) (by simp) _ ((distinct k A).trans_lt h)]
  simp

variable (D : ∀ k, ViewObserver k)

def test (k : ℕ) := Internal.reduction (family k) (family k)
  (cutoff k) (High.observer Slot.full D k) (prime k)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (width k) ((dimension k).choose 2) (narrow k)) (test D k)

noncomputable def remainder (k : ℕ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows k ↦ prime k ≤ A.card),
    coeff (Color.profile D k) A * weight k A

theorem expansion (k : ℕ) :
    remainder D k = Sides.residual 1 (prime k)
      (Internal.profile (family k) (family k) (cutoff k) (narrow k)
        (High.observer Slot.full D k)) := by
  rw [Internal.survivors _ _ _ _ _ _ (by simp), remainder, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases h : prime k ≤ (hit k A).card
  · have hm := h.trans (distinct k A)
    unfold hit at h
    simp only [h, hm, and_self, ite_true, weight, sq, mul_assoc]
    rfl
  have hz := Sides.multiplier_zero 1 (prime k) (by simp) _ (lt_of_not_ge h)
  unfold hit at h
  simp [h, weight, hz]

noncomputable def loss : Polynomial ℕ :=
  (2 * (2 * (2 * (Polynomial.X + 1)^3) + 1))^2

theorem loss_bound (k : ℕ) : (Sides.factor (prime k))^2 ≤ loss.eval k := by
  simp only [loss, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, Sides.factor]
  have h := prime_bound k
  unfold scale at h
  exact Nat.pow_le_pow_left (by omega) _

theorem error (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remainder D k)|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc loss)
  intro k
  rw [expansion]
  refine (ENNReal.ofReal_le_ofReal (Internal.comparison (family k) (family k)
    (cutoff k) (narrow k) (High.observer Slot.full D k) (prime k) (by simp))).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (loss_bound k)) (by positivity)

theorem circular_iff_many_pairs
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D k|) := by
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
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.Lines
