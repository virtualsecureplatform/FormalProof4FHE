module
public import FormalProof4FHE.TFHE.PBSSlideStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slide
open Double Triple.Dormant Fiber

/-- A=(a,b), B=(a,c), C=(A,b), D=(B,a), E=(C,D), F=(E,B), G=(F,F).
The branches share a primary input, merge and then read B again. -/
def forks : List Op := [(0,0),(0,3),(1,0),(1,3),(1,3),(1,3),(0,1)]

theorem forks_check : check 2 forks := by decide +kernel

theorem forks_outside : ¬ Fiber.linked forks ∧ ¬ Layer.twoLayers forks := by decide +kernel

theorem forks40 (rows : RowLaws stock) (t : Twiddles) (bits : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Layer.outputFailure bits t forks)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => Layer.output_missed bits t forks v hv).trans
    (used29 bits rows t forks forks_check (by decide))

end Circuit.Slide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
