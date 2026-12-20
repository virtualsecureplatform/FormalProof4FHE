module
public import FormalProof4FHE.TFHE.PBSLoggedStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

variable (os : List Op)
local notation "M" => List.length (Cone.distinct n os)

theorem stock42
    (h : unpaid t 42 bits rows os 189 ≤ M * (1/2^40 - 1/2^189)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ M * (1/2^40) :=
  sufficient t 42 bits rows os (p := 189) Hybrid.budget42 h

theorem stock44
    (h : unpaid t 44 bits rows os 183 ≤ M * (1/2^40 - 1/2^183)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ M * (1/2^40) :=
  sufficient t 44 bits rows os (p := 183) Hybrid.budget44 h

theorem stock48
    (h : unpaid t 48 bits rows os 147 ≤ M * (1/2^40 - 1/2^147)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ M * (1/2^40) :=
  sufficient t 48 bits rows os (p := 147) Hybrid.budget48 h
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
