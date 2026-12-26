module
public import FormalProof4FHE.TFHE.PBSFanInRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FanIn
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e b r m p q : ℕ}


theorem per72 (hg : (D).length ≤ 1676) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^40) :=
  per t 72 bits rows os Hybrid.budget72 (by decide : fits 1676 41 10) hg (by decide +kernel)

theorem joint55 (hg : (D).length ≤ 1649) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      1/2^40 :=
  together t 55 bits rows os Hybrid.budget55 (by decide : fits 1649 51 10) hg (by decide +kernel)

theorem single55 (hg : (D).length ≤ 1602) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      1/2^57 :=
  together t 55 bits rows os Hybrid.budget55 (by decide : fits 1602 68 10) hg (by decide +kernel)

theorem through42 (hg : (D).length ≤ 1272) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (D).length * (1/2^189) :=
  per t 42 bits rows os Hybrid.budget42 (by decide : fits 1272 190 9) hg (by decide +kernel)

theorem through44 (hg : (D).length ≤ 1288) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      (D).length * (1/2^183) :=
  per t 44 bits rows os Hybrid.budget44 (by decide : fits 1288 184 9) hg (by decide +kernel)

theorem through46 (hg : (D).length ≤ 1340) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      (D).length * (1/2^164) :=
  per t 46 bits rows os Hybrid.budget46 (by decide : fits 1340 165 9) hg (by decide +kernel)

theorem through48 (hg : (D).length ≤ 1385) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      (D).length * (1/2^147) :=
  per t 48 bits rows os Hybrid.budget48 (by decide : fits 1385 148 9) hg (by decide +kernel)

theorem through55 (hg : (D).length ≤ 1510) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (D).length * (1/2^101) :=
  per t 55 bits rows os Hybrid.budget55 (by decide : fits 1510 102 9) hg (by decide +kernel)

theorem through69 (hg : (D).length ≤ 1654) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      (D).length * (1/2^48) :=
  per t 69 bits rows os Hybrid.budget69 (by decide : fits 1654 49 10) hg (by decide +kernel)

theorem through72 (hg : (D).length ≤ 1673) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^41) :=
  per t 72 bits rows os Hybrid.budget72 (by decide : fits 1673 42 10) hg (by decide +kernel)
end Circuit.FanIn
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
