module
public import FormalProof4FHE.TFHE.PBSTiltBody
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
namespace BodyGrid
/-- The body translation uses a coarser grid and a larger tilt. -/
theorem exp_small {x : ℝ} (h : |x| ≤ 21/50) :
    Real.exp x ≤ 1 + x + 3/5*x^2 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 3 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hr := mul_le_mul_of_nonneg_left h (sq_nonneg |x|)
  rw [pow_succ |x| 2, sq_abs] at ht
  rw [sq_abs] at hr
  linarith [sq_nonneg x]

/-- The mean of the unshifted grid is negative. Keep this term to
avoid charging the whole cell width as a bias. -/
theorem grid_mgf : (𝔼 k : Fin 64, Real.exp (tilt k)) ≤
    Real.exp (44/1000 - 214272*(324/2^32)) := by
  have h (k : Fin 64) : |tilt k| ≤ 21/50 := by
    have hk : (k.val:ℝ) < 64 := by exact_mod_cast k.isLt
    rw [tilt, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have h' (k : Fin 64) : Real.exp (tilt k) ≤ 1 + 837*((k.val:ℝ)-32)/65536 +
      (3/5*700569) * (((k.val:ℝ)^2 - 64*k.val + 1024)/4294967296) := by
    refine (exp_small (h k)).trans_eq ?_
    unfold tilt
    ring
  have hs : (∑ k : Fin 64, (k.val:ℝ)) = 2016 := by
    exact_mod_cast (show (∑ k : Fin 64, k.val) = 2016 by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) 64, Finset.sum_range_id])
  have hq : (∑ k : Fin 64, (k.val:ℝ)^2) = 85344 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2) 64]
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


theorem upper_mgf (w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (upper 34 w x y)) ≤ Real.exp (|(w:ℝ)| * (44/1000)) := by
  by_cases h : w = 0
  · simp [upper,h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h; omega)
  have hp := Fintype.expect_equiv (cell 34 (w*x)) (fun y => Real.exp (tilt (cell 34 (w*x) y)))
    (fun k => Real.exp (tilt k)) (fun _ => rfl)
  simp only [upper,ite_eq_right h,Real.exp_add,← Finset.mul_expect,hp,hw',one_mul]
  refine (mul_le_mul_of_nonneg_left grid_mgf (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  norm_num

end BodyGrid

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
