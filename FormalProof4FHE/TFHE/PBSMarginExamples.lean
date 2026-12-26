module
public import FormalProof4FHE.TFHE.PBSMarginSuite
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

theorem joint_link73 (hl : Fiber.linked os) (hg : os.length ≤ 5117) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 73 os)) ≤ 1/2^40 := by
  have hp := enough_link at73 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint_link74 (hl : Fiber.linked os) (hg : os.length ≤ 5116) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 74 os)) ≤ 1/2^40 := by
  have hp := enough_link at74 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint_link75 (hl : Fiber.linked os) (hg : os.length ≤ 5109) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 75 os)) ≤ 1/2^40 := by
  have hp := enough_link at75 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint76 (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have hp := enough at76 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint77 (hg : (Cone.distinct n os).length ≤ 540) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have hp := enough at77 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint78 (hg : (Cone.distinct n os).length ≤ 158) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have hp := enough at78 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint79 (hg : (Cone.distinct n os).length ≤ 48) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤ 1/2^40 := by
  have hp := enough at79 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint80 (hg : (Cone.distinct n os).length ≤ 15) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤ 1/2^40 := by
  have hp := enough at80 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint81 (hg : (Cone.distinct n os).length ≤ 5) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤ 1/2^40 := by
  have hp := enough at81 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
