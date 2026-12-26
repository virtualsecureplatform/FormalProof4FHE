module
public import FormalProof4FHE.TFHE.PBSHybridReduce
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows
variable {p q : ℕ}
local notation "P" => stockLaw rows (n+1)

theorem via42 (h : condition t 42 bits rows 190) : goal t 42 bits rows :=
  certify t 42 bits rows budget42 (by decide) h

theorem via44 (h : condition t 44 bits rows 184) : goal t 44 bits rows :=
  certify t 44 bits rows budget44 (by decide) h

theorem via46 (h : condition t 46 bits rows 165) : goal t 46 bits rows :=
  certify t 46 bits rows budget46 (by decide) h

theorem via48 (h : condition t 48 bits rows 148) : goal t 48 bits rows :=
  certify t 48 bits rows budget48 (by decide) h

theorem via55 (h : condition t 55 bits rows 102) : goal t 55 bits rows :=
  certify t 55 bits rows budget55 (by decide) h

theorem via69 (h : condition t 69 bits rows 49) : goal t 69 bits rows :=
  certify t 69 bits rows budget69 (by decide) h

theorem via72 (h : condition t 72 bits rows 42) : goal t 72 bits rows :=
  certify t 72 bits rows budget72 (by decide) h

theorem thin78 (os : List Op) (hz : pairs os = 0) :
    shared t 78 bits rows os ≤ (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ∧
    (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤
      shared t 78 bits rows os + os.length * (1/2^41) :=
  narrow t 78 bits rows os budget78 hz
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
