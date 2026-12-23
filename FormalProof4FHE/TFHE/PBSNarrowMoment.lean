module
public import FormalProof4FHE.TFHE.PBSNarrowSupport
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Exposure Slope
set_option exponentiation.threshold 4096
variable {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)
    (t : ℕ)
theorem moment (h : ∀ i, Quality (G i)) :
    (𝔼 R, 𝔼 y, mixture G R y ^ 2) ≤ 2^26 := by
  refine (Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun y _ => moment_point G R y).trans ?_
  simp only [← Finset.mul_expect,Finset.expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).light)
    (by norm_num : (0:ℝ) ≤ 2048)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem unusual (h : ∀ i, Quality (G i)) :
    (𝔼 r, ∑ i, 𝔼 y, flag (heavy G t r (G i r y))) ≤ 2^27/2^t := by
  refine (Finset.expect_le_expect fun r _ => Slope.outside G t r).trans ?_
  rw [le_div_iff₀ (by positivity),←Finset.mul_expect,mul_assoc,mul_comm _ ((2:ℝ)^t),
    Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (moment G h)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num)
  refine Finset.expect_le_expect fun r _ => ?_
  rw [Finset.mul_expect]
  exact Finset.expect_le_expect fun v _ => Slope.quadratic G t r v

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
