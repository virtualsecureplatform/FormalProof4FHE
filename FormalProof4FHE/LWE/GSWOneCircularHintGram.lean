import FormalProof4FHE.LWE.GSWOneCircularHintColumn

/-! # Certified bounds on a quadratic form over signs -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
open Carry Fraction

variable {n : ℕ} (s : Fin n → Bool) (R : Fraction.Tensor n)

def sign (i : Fin n) := 2 * bit s i - 1

def signed := ∑ i, ∑ j, sign s i * sign s j * R i j

def weight (i : Fin n) := 2 * (∑ j, (R i j + R j i))

def constant := -(∑ i, ∑ j, R i j)

theorem center :
    4 * form s R = signed s R + constant R + ∑ i, bit s i * weight R i := by
  simp only [form, signed, sign, constant, weight, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [show (∑ i, ∑ j, bit s i * (2 * R j i)) = ∑ i, ∑ j, bit s j * (2 * R i j)
    from Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

def gram : Fraction.Tensor n := fun i j ↦ ∑ k, R k i * R k j

def action (i : Fin n) := ∑ j, sign s j * R i j

theorem gram_form : signed s (gram R) = ∑ i, (action s R i)^2 := by
  simp only [signed, gram, action, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ j, (∑ i, ∑ k, sign s i * sign s j * (R k i * R k j)) =
      ∑ k, ∑ i, sign s i * sign s j * (R k i * R k j) from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem square : (signed s R).natAbs ^ 2 ≤ n * (signed s (gram R)).natAbs := by
  have ha : (∑ i, sign s i * action s R i) = signed s R := by
    simp only [signed, action, Finset.mul_sum, mul_assoc]
  have hs (i : Fin n) : sign s i ^ 2 = 1 := by
    cases h : s i <;> norm_num [sign, bit, h]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (sign s) (action s R)
  rw [ha, ← gram_form] at hh
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hh
  have hm : ((signed s R)^2).natAbs ≤ ((n:ℤ) * signed s (gram R)).natAbs := by
    have := sq_nonneg (signed s R)
    omega
  simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using hm

def total := ∑ i, ∑ j, (R i j).natAbs

theorem total_bound : (signed s R).natAbs ≤ total R := by
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  cases hi : s i <;> cases hj : s j <;> norm_num [sign, bit, hi, hj]

def bound : ℕ → Fraction.Tensor n → ℕ
  | 0, A => total A
  | d+1, A => min (total A) (Nat.sqrt (n * bound d (gram A)))

theorem sound (d : ℕ) : (signed s R).natAbs ≤ bound d R := by
  induction d generalizing R with
  | zero => exact total_bound s R
  | succ d ih =>
    exact le_min (total_bound s R) (Nat.le_sqrt'.mpr ((square s R).trans
      (Nat.mul_le_mul_left _ (ih _))))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram
