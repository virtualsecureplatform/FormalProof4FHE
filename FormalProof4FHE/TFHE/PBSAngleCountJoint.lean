module
public import FormalProof4FHE.TFHE.PBSAngleCountTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Margin (Quote usage)
set_option exponentiation.threshold 8192
variable {n : ℕ}
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)
variable (os : List Op) (h : Fiber.linked os)
set_option maxRecDepth 24000
include h

theorem joint76 (hg : os.length ≤ 5136) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have he := enough_link Compensated.at76 bits laws t (b := 1/2^40) (m := 5136) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

theorem joint77 (hg : os.length ≤ 5135) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 := by
  have he := enough_link Compensated.at77 bits laws t (b := 1/2^40) (m := 5135) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

theorem joint78 (hg : os.length ≤ 5127) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 := by
  have he := enough_link Compensated.at78 bits laws t (b := 1/2^40) (m := 5127) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

theorem credit (hg : os.length ≤ 5150) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 7/2^40 := by
  have he := enough_link Compensated.at69 bits laws t (b := 7/2^40) (m := 5150) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

theorem old_limit (hg : os.length ≤ 5176) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 284/2^40 := by
  have he := enough_link Compensated.at69 bits laws t (b := 284/2^40) (m := 5176) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

theorem high (hg : os.length ≤ 5196) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 5042/2^40 := by
  have he := enough_link Compensated.at69 bits laws t (b := 5042/2^40) (m := 5196) (by decide +kernel)
    os h hg
  push_cast at he
  exact he

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
