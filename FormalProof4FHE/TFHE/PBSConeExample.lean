module
public import FormalProof4FHE.TFHE.PBSConeBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cone
open Double Triple.Dormant

/-- In order A=(a,b), B=(b,a), C=(A,A), D=(B,B), E=(C,D),
F=(C,c), G=(E,F), H=(C,A), I=(G,G). -/
def exampleGates : List Op :=
  [(1,1),(4,6),(1,0),(2,7),(1,0),(1,1),(1,1),(2,1),(0,1)]

theorem outside : ¬ Slide.check 2 exampleGates ∧ ¬ Layer.twoLayers exampleGates := by decide +kernel

set_option maxRecDepth 4096 in
theorem example_check : accepts 2 6 exampleGates := by decide +kernel

set_option maxRecDepth 4096 in
theorem example_cost : total 2 exampleGates ≤ 959 := by decide +kernel

theorem example40 (rows : RowLaws stock) (t : Twiddles) (bits : Fin 3 → Bool) :
    (stockLaw rows 3).real {v | Layer.missed bits t v exampleGates} ≤ 1/2^40 :=
  whole bits rows t 6 (by decide) _ example_check example_cost

end Circuit.Cone
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
