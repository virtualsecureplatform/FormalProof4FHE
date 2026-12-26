module
public import FormalProof4FHE.TFHE.PBSCrossStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 4096
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- A=(a,a), B=(b,b), C=(c,c), D=(a,b), E=(b,c), F=(a,c),
G=(F,E), H=(D,C), I=(B,A), J=(G,H), K=(J,I). -/
def complete : List Op :=
  [(0,1),(2,1),(6,7),(3,4),(0,1),(5,7),(5,6),(3,4),(4,4),(2,2),(0,0)]

set_option maxRecDepth 4096 in
theorem complete_check : rankCost 2 complete = 6 ∧ rankCost 2 complete + 84*complete.length ≤ 959 :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem outside : Route.score 2 complete.tail (0,1) ≥ 4096 := by decide +kernel

theorem complete55 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Radius.outputFailure b t complete)) ≤ 1/2^40 :=
  single b rows t _ complete_check.2

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
