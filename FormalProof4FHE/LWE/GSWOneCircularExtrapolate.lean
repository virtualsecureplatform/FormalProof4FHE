import FormalProof4FHE.LWE.GSWOneCircularPrefixFamily
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Central

/-! # Extrapolating to the all-real endpoint at square-spaced nodes

Apply a central difference of order 2r to P(d x²). After division by
the central binomial coefficient every weight has magnitude at most one. -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate

open Polynomial

def node (d r i : ℕ) := d * ((i-r + (r-i)))^2

theorem node_center (d r : ℕ) : node d r r = 0 := by simp [node]

theorem node_range {d r i : ℕ} (hi : i ≤ 2*r) (hne : i ≠ r) :
    d ≤ node d r i ∧ node d r i ≤ d * r^2 := by
  have hlo : 1 ≤ (i-r + (r-i)) := by omega
  have hhi : (i-r + (r-i)) ≤ r := by omega
  exact ⟨Nat.le_mul_of_pos_right _ (pow_pos hlo _), Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)⟩

theorem node_cast (d r i : ℕ) :
    (node d r i : ℝ) = d * (-(r : ℝ) + i)^2 := by
  unfold node
  rcases le_total i r with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    push_cast [Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    push_cast [Nat.cast_sub h]
    ring

def weight (r i : ℕ) : ℝ := (-1 : ℝ) ^ (2*r-i) * (2*r).choose i

theorem weight_abs (r i : ℕ) : |weight r i| = ((2*r).choose i : ℝ) := by
  simp [weight, abs_mul, abs_pow]

theorem annihilate {r : ℕ} (d : ℕ) (P : ℝ[X]) (hp : P.natDegree < r) :
    ∑ i ∈ Finset.range (2*r+1), weight r i * P.eval (node d r i : ℝ) = 0 := by
  let Q := P.comp (C (d : ℝ) * X^2)
  have hq : Q.natDegree < 2*r := by
    have hl : (C (d : ℝ) * X^2).natDegree ≤ 2 :=
      (natDegree_mul_le).trans (by simp)
    unfold Q
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ hl).trans_lt (by omega)
  have ht := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hq) (-(r : ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at ht
  simpa only [Q, eval_comp, eval_mul, eval_C, eval_pow, eval_X, Pi.zero_apply,
    nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, node_cast, weight] using ht

theorem origin_bound {r : ℕ} (d : ℕ) (P : ℝ[X]) (hp : P.natDegree < r)
    (B : ℝ)
    (hs : ∀ j, d ≤ j → j ≤ d*r^2 → |P.eval (j : ℝ)| ≤ B) :
    |P.eval 0| ≤ (2*r : ℝ) * B := by
  let S := (Finset.range (2*r+1)).erase r
  have hr : r ∈ Finset.range (2*r+1) := Finset.mem_range.mpr (by omega)
  have hcard : S.card = 2*r := by simp [S, Finset.card_erase_of_mem hr]
  let F := fun i ↦ weight r i * P.eval (node d r i : ℝ)
  have he : (∑ i ∈ S, F i) + F r = 0 :=
    (Finset.sum_erase_add _ F hr).trans (annihilate d P hp)
  have hz : F r = -(∑ i ∈ S, F i) := by linarith
  have hpos : 0 < (Nat.centralBinom r : ℝ) := by exact_mod_cast Nat.centralBinom_pos r
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = |F r| := by simp [F, abs_mul, weight_abs, node_center, Nat.centralBinom]
    _ = |∑ i ∈ S, F i| := by rw [hz, abs_neg]
    _ ≤ ∑ i ∈ S, |F i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (Nat.centralBinom r : ℝ) * B := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      obtain ⟨hl, hu⟩ := node_range (d := d) (Nat.le_of_lt_succ (Finset.mem_range.mp hmem)) hne
      unfold F
      rw [abs_mul, weight_abs]
      exact mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom i r)
        (hs _ hl hu) (abs_nonneg _) hpos.le
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
