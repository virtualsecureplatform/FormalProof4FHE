module
public import FormalProof4FHE.TFHE.PBSSlopeDelta
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
theorem gap (a b : ℤ) :
    expandedWord a 2 7 - expandedWord b 2 7 ≡ (code a b).val * 262144 [ZMOD 2^32] := by
  have he : expandedWord a 2 7 - expandedWord b 2 7 = position a b * 262144 := by
    simp only [← signedDigit_sum,←Finset.sum_sub_distrib,position,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num [Words.gadget]
    ring
  rw [he]
  exact Int.ModEq.mul_right' (c := 262144) (residue a b)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
