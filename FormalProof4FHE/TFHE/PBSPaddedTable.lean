module
public import FormalProof4FHE.TFHE.PBSPaddedRates
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)
open Chronology (graph)
local notation "G" => List.toFinset (graph n os)
local notation "D" => Cone.distinct n os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
variable {g e a m p q : ℕ}

theorem through42 (hg : (D).length ≤ 1020) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      (D).length * (1/2^189) :=
  per t 42 bits rows os Hybrid.budget42 (by decide : fits 1020 190 12 8) hg (by decide +kernel)

theorem once42 (hg : (D).length ≤ 1020) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ 1/2^179 :=
  together t 42 bits rows os Hybrid.budget42 (by decide : fits 1020 190 12 8) hg (by decide +kernel)

theorem through44 (hg : (D).length ≤ 1040) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      (D).length * (1/2^183) :=
  per t 44 bits rows os Hybrid.budget44 (by decide : fits 1040 184 11 8) hg (by decide +kernel)

theorem once44 (hg : (D).length ≤ 1040) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ 1/2^172 :=
  together t 44 bits rows os Hybrid.budget44 (by decide : fits 1040 184 11 8) hg (by decide +kernel)

theorem through46 (hg : (D).length ≤ 1094) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      (D).length * (1/2^164) :=
  per t 46 bits rows os Hybrid.budget46 (by decide : fits 1094 165 9 8) hg (by decide +kernel)

theorem once46 (hg : (D).length ≤ 1094) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤ 1/2^153 :=
  together t 46 bits rows os Hybrid.budget46 (by decide : fits 1094 165 9 8) hg (by decide +kernel)

theorem through48 (hg : (D).length ≤ 1134) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      (D).length * (1/2^147) :=
  per t 48 bits rows os Hybrid.budget48 (by decide : fits 1134 148 8 8) hg (by decide +kernel)

theorem once48 (hg : (D).length ≤ 1134) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ 1/2^136 :=
  together t 48 bits rows os Hybrid.budget48 (by decide : fits 1134 148 8 8) hg (by decide +kernel)

theorem through55 (hg : (D).length ≤ 1255) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      (D).length * (1/2^101) :=
  per t 55 bits rows os Hybrid.budget55 (by decide : fits 1255 102 4 8) hg (by decide +kernel)

theorem once55 (hg : (D).length ≤ 1255) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤ 1/2^90 :=
  together t 55 bits rows os Hybrid.budget55 (by decide : fits 1255 102 4 8) hg (by decide +kernel)

theorem through69 (hg : (D).length ≤ 1390) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      (D).length * (1/2^48) :=
  per t 69 bits rows os Hybrid.budget69 (by decide : fits 1390 49 0 9) hg (by decide +kernel)

theorem once69 (hg : (D).length ≤ 1390) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^37 :=
  together t 69 bits rows os Hybrid.budget69 (by decide : fits 1390 49 0 9) hg (by decide +kernel)

theorem through72 (hg : (D).length ≤ 1403) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (D).length * (1/2^41) :=
  per t 72 bits rows os Hybrid.budget72 (by decide : fits 1403 42 0 9) hg (by decide +kernel)

theorem once72 (hg : (D).length ≤ 1403) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤ 1/2^30 :=
  together t 72 bits rows os Hybrid.budget72 (by decide : fits 1403 42 0 9) hg (by decide +kernel)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
