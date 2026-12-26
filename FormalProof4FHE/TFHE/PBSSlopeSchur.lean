module
public import FormalProof4FHE.TFHE.PBSSlopeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 8192

theorem schur (D : Space → ℝ) :
    (𝔼 u, 𝔼 v, D u * (D v * table u v)) ≤ (𝔼 u, D u ^ 2) * (1/2^1927) := by
  let L (u v) := D u^2 * table u v
  let H (u v) := D v^2 * table u v
  have hl : (𝔼 u, 𝔼 v, L u v) ≤ (𝔼 u, D u ^ 2) * (1/2^1927) := by
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun u _ => ?_
    unfold L
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (left_avg _) (sq_nonneg _)
  have hr : (𝔼 u, 𝔼 v, H u v) ≤ (𝔼 u, D u ^ 2) * (1/2^1927) := by
    rw [Finset.expect_comm,Finset.expect_mul]
    refine Finset.expect_le_expect fun v _ => ?_
    unfold H
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (right_avg _) (sq_nonneg _)
  refine le_trans (b := ((𝔼 u, 𝔼 v, L u v)+(𝔼 u, 𝔼 v, H u v))/2) ?_
    (by linarith only [hl,hr])
  simp only [←Finset.expect_add_distrib,div_eq_mul_inv,Finset.expect_mul]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => ?_
  unfold L H
  linarith only [mul_nonneg (sq_nonneg (D u-D v)) (table_nonneg u v)]
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
