module
public import FormalProof4FHE.TFHE.PBSSlopeMixture
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)
  (t : ℕ) (R : RingTape)

def spike (y : Space) := 2^t < mixture G R y

def heavy (y : Space) :=
  1/2 ≤ 𝔼 e, flag (spike G t R (y+widen e))

theorem outside :
    (∑ i, 𝔼 y, flag (heavy G t R (G i R y))) ≤
      2 * (𝔼 v, mixture G R v * flag (spike G t R v)) := by
  rw [←integrate G R (fun v => flag (spike G t R v)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun y _ => ?_
  by_cases h : heavy G t R (G i R y)
  · rw [flag_true h]
    unfold heavy at h
    linarith only [h]
  rw [flag_false h]
  exact mul_nonneg (by norm_num) (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem quadratic (v : Space) :
    2^t * (mixture G R v * flag (spike G t R v)) ≤ mixture G R v ^ 2 := by
  by_cases h : spike G t R v
  · rw [flag_true h,mul_one,sq]
    exact mul_le_mul_of_nonneg_right (le_of_lt h) (positive G R v)
  rw [flag_false h,mul_zero,mul_zero]
  exact sq_nonneg _

theorem unusual (h : ∀ i, Light (G i)) :
    (𝔼 r, ∑ i, 𝔼 y, flag (heavy G t r (G i r y))) ≤ 2^39/2^t := by
  refine (Finset.expect_le_expect fun r _ => outside G t r).trans ?_
  rw [le_div_iff₀ (by positivity),←Finset.mul_expect,mul_assoc,mul_comm _ ((2:ℝ)^t),
    Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (moment G h)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num)
  refine Finset.expect_le_expect fun r _ => ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun v _ => quadratic G t r v
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
