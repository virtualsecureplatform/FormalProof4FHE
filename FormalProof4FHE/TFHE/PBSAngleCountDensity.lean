module
public import FormalProof4FHE.TFHE.PBSAngleCountMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Smooth
set_option exponentiation.threshold 40000
variable (s : Setup stock) (t : Twiddles) (r : RowWords)
    (i j : Fin 2048) (v : Vector) (z : Suffix → ℤ)
local notation "p" => (fun u => refTrial s t r u i)
local notation "q" => refTrial s t r v j


theorem light :
    (𝔼 R, norm2 (sample s t r i R)) ≤ 2^4 := by
  refine le_trans ?_ smooth_price
  apply bound (fun R => blur (sample s t r i R))
  intro v e
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (unfolded s t r i i v (fun j => (e j).val)) (by positivity))
  simp only [Finset.mul_expect,blur]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact one_offset ((refTrial s t r u i).state R stock.n) ((refTrial s t r v i).state R stock.n) e

theorem folded_average (b : Bool) :
    (𝔼 R, Folded.norm2 (Folded.sample s t r i b R)) ≤
      (Fintype.card Space:ℝ) * (1/(Fintype.card Folded.Noise:ℝ) * cost Folded.gridCost) := by
  apply bound (fun R => Folded.blur (Folded.sample s t r i b R))
  intro v e
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (folded s t r i i v (fun j => (e j).val) b) (by positivity))
  simp only [Finset.mul_expect,Folded.blur]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact Folded.one_offset b ((refTrial s t r u i).state R stock.n) ((refTrial s t r v i).state R stock.n) e

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
