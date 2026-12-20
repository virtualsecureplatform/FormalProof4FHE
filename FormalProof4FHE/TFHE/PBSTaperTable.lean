module
public import FormalProof4FHE.TFHE.PBSTaperRange
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable {n : ℕ}
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)
variable (os : List Op) (h : Fiber.linked os)
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
include h

theorem through82 (hg : os.length ≤ 5326) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at82 bits laws t (a := 5100) (k := 2591) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg


theorem per82 (hg : os.length ≤ 5327) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) := by
  rcases Nat.lt_or_eq_of_le hg with hl|he
  · exact through82 bits laws t os h (by omega)
  have hc := certified Compensated.at82 bits laws t (b := 5327/2^40) (m := 5327) (k := 2592)
    (l := 5050) (by decide +kernel) os h hg
  rw [he,mul_one_div]
  push_cast at hc ⊢
  exact hc

theorem per84 (hg : os.length ≤ 5326) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at84 bits laws t (a := 5100) (k := 2591) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem per85 (hg : os.length ≤ 5325) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at85 bits laws t (a := 5100) (k := 2590) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem per86 (hg : os.length ≤ 5319) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at86 bits laws t (a := 5100) (k := 2584) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
