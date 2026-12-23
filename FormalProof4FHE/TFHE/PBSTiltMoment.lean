module
public import FormalProof4FHE.TFHE.PBSTiltGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
/-- Retain the quadratic Taylor coefficient, bounding the remainder
by x²/144 throughout the signed grid. -/
theorem exp_small {x : ℝ} (h : |x| ≤ 1/32) :
    Real.exp x ≤ 1 + x + 73/144*x^2 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 3 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hr := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
  rw [pow_succ |x| 2, sq_abs] at ht
  rw [sq_abs] at hr
  linarith

/-- The mean of the unshifted grid is negative. Keep this term to
avoid charging the whole cell width as a bias. -/
theorem grid_mgf : (𝔼 k : Cell, Real.exp (tilt k)) ≤
    Real.exp (14525/100000000 - (27/64)*(76/262144)) := by
  have h (k : Cell) : |tilt k| ≤ 1/32 := by
    have hk : (k.val:ℝ) < 2048 := by exact_mod_cast k.isLt
    rw [tilt, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have h' (k : Cell) : Real.exp (tilt k) ≤ 1 + 27*((k.val:ℝ)-1024)/2097152 +
      (73/144*729) * (((k.val:ℝ)^2 - 2048*k.val + 1048576)/4398046511104) := by
    refine (exp_small (h k)).trans_eq ?_
    unfold tilt
    ring
  have hs : (∑ k : Cell, (k.val:ℝ)) = 2096128 := by
    exact_mod_cast (show (∑ k : Cell, k.val) = 2096128 by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) 2048, Finset.sum_range_id])
  have hq : (∑ k : Cell, (k.val:ℝ)^2) = 2861214720 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2) 2048]
    have hsum (n : ℕ) : 6 * (∑ i ∈ Finset.range n, (i:ℝ)^2) =
        n * ((n:ℝ)-1) * (2*n-1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
        ring
    apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
    rw [hsum]
    norm_num
  refine (Finset.expect_le_expect (fun k _ => h' k)).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num


end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
