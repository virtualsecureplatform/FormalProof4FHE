module
public import FormalProof4FHE.TFHE.PBSCompensatedTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
open Margin (interval sharing Quote enough_link)
variable {d l z M : ℕ} (Q : Quote d)
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
variable {n : ℕ} (bits : Fin (n+1) → Bool) (laws : RowLaws stock)
  (t : Twiddles) (os : List Op)

theorem include_last (hc : Margin.enough_range Q 1 l z)
    (hf : Margin.enough_range Q (l+1) (M-1) z) (hw : Margin.fits Q true M (M*(1/2^z)))
    (hl : Fiber.linked os) (hg : os.length ≤ M) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^z) := by
  by_cases he : os.length ≤ M-1
  · exact interval Q bits laws t hc hf os hl he
  have h := enough_link Q bits laws t hw os hl hg
  push_cast at h
  rw [show os.length = M by omega]
  exact h

theorem linked86 (hl : Fiber.linked os) (hg : os.length ≤ 5161) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) :=
  include_last at86 bits laws t (l := 5102) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem linked85 (hl : Fiber.linked os) (hg : os.length ≤ 5174) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^40) :=
  include_last at85 bits laws t (l := 5114) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem linked84 (hl : Fiber.linked os) (hg : os.length ≤ 5176) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^40) :=
  include_last at84 bits laws t (l := 5116) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem linked85_41 (hl : Fiber.linked os) (hg : os.length ≤ 5164) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^41) :=
  include_last at85 bits laws t (l := 5104) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem linked84_41 (hl : Fiber.linked os) (hg : os.length ≤ 5170) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^41) :=
  include_last at84 bits laws t (l := 5110) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem linked81_41 (hl : Fiber.linked os) (hg : os.length ≤ 5172) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤
      os.length * (1/2^41) :=
  include_last at81 bits laws t (l := 5112) os (by decide +kernel) (by decide +kernel) (by decide +kernel) hl hg

theorem used86 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  sharing at86 bits laws t (by decide +kernel) os h

theorem used85 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      (Cone.distinct n os).length * (1/2^41) :=
  sharing at85 bits laws t (by decide +kernel) os h

theorem used84 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      (Cone.distinct n os).length * (1/2^42) :=
  sharing at84 bits laws t (by decide +kernel) os h

theorem used79 (h : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤
      (Cone.distinct n os).length * (1/2^50) :=
  sharing at79 bits laws t (by decide +kernel) os h
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
