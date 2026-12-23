module
public import FormalProof4FHE.TFHE.PBSAngleCountInterval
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

theorem per82 (hg : os.length ≤ 5196) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at82 bits laws t (l := 5124) (by decide +kernel) (by decide +kernel)
    os h hg

theorem per84 (hg : os.length ≤ 5195) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at84 bits laws t (l := 5124) (by decide +kernel) (by decide +kernel)
    os h hg

theorem per85 (hg : os.length ≤ 5193) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at85 bits laws t (l := 5124) (by decide +kernel) (by decide +kernel)
    os h hg

theorem per86 (hg : os.length ≤ 5180) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at86 bits laws t (l := 5120) (by decide +kernel) (by decide +kernel)
    os h hg

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
