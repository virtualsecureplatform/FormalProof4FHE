module
public import FormalProof4FHE.TFHE.PBSTransportShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {Ω Y U : Type} [MeasurableSpace Ω] [Fintype Y] [Fintype U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Prop) (v : Ω → U) (g : Ω → U → Y)

def hit (y : Y) := {x | P x ∧ g x (v x) = y}

/-- The two copies occur only in an identity for a finite sum.
Within each copy, evaluation uses a single shared key. -/
theorem pair_identity :
    collision μ P v g =
      ∑ y, (μ.prod μ).real ((hit P v g y) ×ˢ (hit P v g y)) / target μ g y := by
  simp only [measureReal_prod_prod,collision,mass,hit,sq]

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
