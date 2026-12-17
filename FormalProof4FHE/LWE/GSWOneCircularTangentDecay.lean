import FormalProof4FHE.LWE.GSWOneCircularTangentAbel

/-! # Joint decay of the binomial grid weight and the inclusion ratio -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
open Interaction Extrapolate

theorem climb {r i : ℕ} (s : ℕ) (hi : 3*(i+s) ≤ 2*r) :
    2^s * (2*r).choose i ≤ (2*r).choose (i+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans ?_
    rw [← Nat.add_assoc]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (i+s))
    rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem outer_weight {r i : ℕ} (hi : i ≤ 2*r) (h : 2*r ≤ 3*(i-r+(r-i))) :
    2^(r/3) * (2*r).choose i ≤ r.centralBinom := by
  by_cases hh : i ≤ r
  · exact (climb (r := r) (i := i) (r/3) (by omega)).trans (Nat.choose_le_centralBinom _ _)
  rw [← Nat.choose_symm hi]
  exact (climb (r := r) (i := 2*r-i) (r/3) (by omega)).trans (Nat.choose_le_centralBinom _ _)

theorem inner_factor {n t : ℕ} (ht : 4*t ≤ n) (r : ℕ) :
    factor n t r ≤ (1/2 : ℝ)^r := by
  by_cases h : r ≤ n
  · have hn : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos h
    rw [factor, div_pow, one_pow, div_le_div_iff₀ hn (by positivity), one_mul,
      mul_comm _ ((2:ℝ)^r)]
    exact_mod_cast (Nat.mul_le_mul_left (2^r)
      (choose_scale (show 2*t ≤ 2*t by omega) r)).trans
        (choose_scale (show 2*(2*t) ≤ n by omega) r)
  rw [factor, Nat.choose_eq_zero_of_lt (by omega : n < r)]
  simp

theorem joint {n d r i : ℕ} (hn : 2*(d*r^2) ≤ n) (hi : i ≤ 2*r) :
    |Extrapolate.weight r i| * factor n (node d r i) r ≤
      (r.centralBinom : ℝ) * (1/2 : ℝ)^(r/3) := by
  rw [weight_abs]
  by_cases h : 2*r ≤ 3*(i-r+(r-i))
  · have ht : 2*node d r i ≤ n := by
      have hh : i-r+(r-i) ≤ r := by omega
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d
        (Nat.pow_le_pow_left hh 2))).trans hn
    have hf : factor n (node d r i) r ≤ 1 := by
      refine (factor_anti ht (Nat.zero_le r)).trans ?_
      simp [factor]
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ ((2*r).choose i : ℝ))).trans ?_
    rw [mul_one, div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast outer_weight hi h
  have ht : 4*node d r i ≤ n := by
    have hs := Nat.pow_le_pow_left (show 3*(i-r+(r-i)) ≤ 2*r by omega) 2
    have hh : 4*(i-r+(r-i))^2 ≤ 2*r^2 := by nlinarith
    unfold node
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left d hh).trans (by rwa [mul_left_comm])
  exact mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom i r)
    ((inner_factor ht r).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
    (factor_nonneg _ _ _) (by positivity)

theorem prefix_bound {n d r : ℕ} (F : Groups n → ℝ) (hn : 2*(d*r^2) ≤ n)
    (B : ℝ) (hp : ∀ m ≤ n/2+1, |prefixSum F r m| ≤ B) :
    |difference d r (mean (high r (thin F)))| ≤
      ((2*r+1 : ℕ) : ℝ) * (B * (1/2 : ℝ)^(r/3)) := by
  have hb := (abs_nonneg _).trans (hp 0 (Nat.zero_le _))
  have hc : 0 < (r.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos r
  rw [difference, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _i ∈ Finset.range (2*r+1),
    B * (1/2 : ℝ)^(r/3) * r.centralBinom) ?_ (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact le_of_eq (by ring))
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ 2*r := by simpa using Finset.mem_range.mp hi
  have ht : 2*node d r i ≤ n := by
    have hh : i-r+(r-i) ≤ r := by omega
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_left hh 2))).trans hn
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (layer_prefix F r ht B (fun m hm ↦ hp m (by omega))) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (joint hn hi') hb).trans_eq (by ring)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Grid
