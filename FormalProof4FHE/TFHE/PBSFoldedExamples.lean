module
public import FormalProof4FHE.TFHE.PBSFoldedProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option maxRecDepth 12000

theorem full : checkChain 76 5173 5173 40 := by decide +kernel
theorem tighter : checkChain 76 5159 5159 41 := by decide +kernel
theorem boundary : checkChain 76 5174 5174 40 = false := by decide +kernel
theorem lower : checkChain 75 5176 5176 40 := by decide +kernel
theorem one_budget : checkChain 70 5111 1 40 := by decide +kernel
theorem one_more : checkChain 70 5112 1 40 = false := by decide +kernel

theorem self76 (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 76 (chain 5173))) ≤ 5173/2^40 := by
  simpa only [Nat.cast_ofNat] using self rows t b full
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
