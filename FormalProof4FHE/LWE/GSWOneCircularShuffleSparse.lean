import FormalProof4FHE.LWE.GSWOneCircularShuffleBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Exponential damping through a cubic row cutoff -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
open Interaction

theorem scaled_choose (n r : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (hn : (n:ℝ) ≤ u * ((2*r : ℕ) : ℝ)) :
    (n.choose (2*r) : ℝ) ≤ (u*3)^(2*r) := by
  have he := Real.pow_div_factorial_le_exp _ (by positivity : (0:ℝ) ≤ ((2*r : ℕ) : ℝ)) (2*r)
  have hx : Real.exp ((2*r : ℕ) : ℝ) ≤ 3^(2*r) := by
    rw [← mul_one (((2*r : ℕ) : ℝ)), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  refine (Nat.choose_le_pow_div (2*r) n).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn (2*r))
    (by positivity : (0:ℝ) ≤ (2*r).factorial)).trans ?_
  rw [mul_pow, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (he.trans hx) (by positivity :
    (0:ℝ) ≤ u^(2*r))).trans ?_
  rw [← mul_pow]

theorem sparse_choose (n r : ℕ) (hs : 3*n ≤ r^3) :
    (n.choose (2*r) : ℝ) ≤ ((r:ℝ)^2 / 2)^(2*r) := by
  rw [show (r:ℝ)^2/2 = (r:ℝ)^2/6 * 3 by ring]
  apply scaled_choose _ _ _ (by positivity)
  have h : 3*(n:ℝ) ≤ (r:ℝ)^3 := by exact_mod_cast hs
  push_cast
  nlinarith

variable {d : ℕ} (m r : ℕ)
local notation "Rows" => Groups (d.choose 2)

theorem sparse_cap (A : Rows) (hr : 0 < r) (hs : 3*A.card ≤ r^3) :
    cap (r^2) r A ≤ (1/2 : ℝ)^(2*r) := by
  classical
  have hm : (matchings r A).card ≤ A.card.choose (2*r) := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by positivity), ← mul_pow, Nat.cast_pow, one_div, inv_mul_eq_div]
  exact (show ((matchings r A).card : ℝ) ≤ (A.card.choose (2*r) : ℝ) by exact_mod_cast hm).trans
    (sparse_choose _ r hs)

variable (f : Groups (d.choose 2) → ℝ)

noncomputable def sparseMass :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows ↦ 3*A.card ≤ r^3), |f A|

noncomputable def dense :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows ↦ r^3 < 3*A.card), f A * weight (r^2) m r A

theorem truncate (hr : 0 < r) (hm : 0 < m) (hd : r^2*m + 4*r ≤ d) :
    |remainder (r^2) m r f - dense m r f| ≤
      ((2*r+1 : ℕ) : ℝ)^2 * ((1/2 : ℝ)^(2*r) * sparseMass r f) := by
  rw [expansion, ← Finset.sum_filter_add_sum_filter_not _ (fun A : Rows ↦ 3*A.card ≤ r^3)]
  simp only [not_le, dense, add_sub_cancel_right, sparseMass, ← mul_assoc, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A ha ↦ ?_)
  rw [abs_mul, mul_comm _ |f A|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (weight_bound _ _ _ A (by positivity) hm hr (by simp) hd).trans
    (mul_le_mul_of_nonneg_left (sparse_cap r A hr (Finset.mem_filter.mp ha).2) (sq_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Internal.Shuffle
