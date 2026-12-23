module
public import FormalProof4FHE.TFHE.PBSMarginRangeBill
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
variable {n : ℕ} (bits : Fin (n+1) → Bool) (laws : RowLaws stock)
  (t : Twiddles) (os : List Op)

theorem linked82 (hl : Fiber.linked os) (hg : os.length ≤ 5171) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) :=
  interval at82 bits laws t (l := 5111) (by decide +kernel) (by decide +kernel) os hl hg

theorem linked81_41 (hl : Fiber.linked os) (hg : os.length ≤ 5168) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤
      os.length * (1/2^41) :=
  interval at81 bits laws t (l := 5109) (by decide +kernel) (by decide +kernel) os hl hg

theorem linked81 (hl : Fiber.linked os) (hg : os.length ≤ 5175) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤
      os.length * (1/2^40) :=
  interval at81 bits laws t (l := 5116) (by decide +kernel) (by decide +kernel) os hl hg

theorem linked80 (hl : Fiber.linked os) (hg : os.length ≤ 5176) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤
      os.length * (1/2^40) :=
  interval at80 bits laws t (l := 5115) (by decide +kernel) (by decide +kernel) os hl hg

theorem used82 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  sharing at82 bits laws t (by decide +kernel) os h

theorem used81 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤
      (Cone.distinct n os).length * (1/2^42) :=
  sharing at81 bits laws t (by decide +kernel) os h

theorem used76 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      (Cone.distinct n os).length * (1/2^50) :=
  sharing at76 bits laws t (by decide +kernel) os h
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
