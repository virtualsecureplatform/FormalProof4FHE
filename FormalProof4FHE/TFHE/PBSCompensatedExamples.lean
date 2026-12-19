module
public import FormalProof4FHE.TFHE.PBSCompensatedSuite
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
open Margin (enough_link enough)
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
variable {n : ℕ} (bits : Fin (n+1) → Bool) (laws : RowLaws stock)
  (t : Twiddles) (os : List Op)

theorem joint_link76 (hl : Fiber.linked os) (hg : os.length ≤ 5117) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have hp := enough_link at76 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint_link77 (hl : Fiber.linked os) (hg : os.length ≤ 5115) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have hp := enough_link at77 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint_link78 (hl : Fiber.linked os) (hg : os.length ≤ 5107) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have hp := enough_link at78 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint_link79 (hl : Fiber.linked os) (hg : os.length ≤ 1974) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤ 1/2^40 := by
  have hp := enough_link at79 bits laws t (b := 1/2^40) (by decide +kernel) os hl hg
  push_cast at hp
  exact hp

theorem joint79 (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 79 os)) ≤ 1/2^40 := by
  have hp := enough at79 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint80 (hg : (Cone.distinct n os).length ≤ 595) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 80 os)) ≤ 1/2^40 := by
  have hp := enough at80 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint81 (hg : (Cone.distinct n os).length ≤ 189) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 81 os)) ≤ 1/2^40 := by
  have hp := enough at81 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint82 (hg : (Cone.distinct n os).length ≤ 62) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤ 1/2^40 := by
  have hp := enough at82 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint83 (hg : (Cone.distinct n os).length ≤ 21) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ 1/2^40 := by
  have hp := enough at83 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint84 (hg : (Cone.distinct n os).length ≤ 7) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ 1/2^40 := by
  have hp := enough at84 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint85 (hg : (Cone.distinct n os).length ≤ 2) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ 1/2^40 := by
  have hp := enough at85 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp

theorem joint86 (hg : (Cone.distinct n os).length ≤ 1) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ 1/2^40 := by
  have hp := enough at86 bits laws t (b := 1/2^40) (by decide +kernel) os hg
  push_cast at hp
  exact hp
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
