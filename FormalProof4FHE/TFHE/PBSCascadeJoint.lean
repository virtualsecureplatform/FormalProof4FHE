module
public import FormalProof4FHE.TFHE.PBSCascadeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable {n : ℕ}
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)
variable (os : List Op) (h : Fiber.linked os)
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
include h

theorem joint76 (hg : os.length ≤ 5294) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have he := certified Compensated.at76 bits laws t (b := 1/2^40) (m := 5294) (k := 2559)
    (l := 5050) (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem joint77 (hg : os.length ≤ 5293) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have he := certified Compensated.at77 bits laws t (b := 1/2^40) (m := 5293) (k := 2558)
    (l := 5050) (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem joint78 (hg : os.length ≤ 5289) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have he := certified Compensated.at78 bits laws t (b := 1/2^40) (m := 5289) (k := 2554)
    (l := 5050) (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem half83 (hg : os.length ≤ 5321) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤
      os.length * (1/2^41) :=
  interval Compensated.at83 bits laws t (a := 5100) (k := 2586) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem half84 (hg : os.length ≤ 5320) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^41) :=
  interval Compensated.at84 bits laws t (a := 5100) (k := 2585) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem half85 (hg : os.length ≤ 5317) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^41) :=
  interval Compensated.at85 bits laws t (a := 5100) (k := 2582) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
