module
public import FormalProof4FHE.TFHE.PBSCascadeRange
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

theorem per82 (hg : os.length ≤ 5292) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 82 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at82 bits laws t (a := 5100) (k := 2534) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem per83 (hg : os.length ≤ 5292) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at83 bits laws t (a := 5100) (k := 2534) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem through84 (hg : os.length ≤ 5291) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at84 bits laws t (a := 5100) (k := 2533) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem per84 (hg : os.length ≤ 5292) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤
      os.length * (1/2^40) := by
  rcases Nat.lt_or_eq_of_le hg with hl|he
  · exact through84 bits laws t os h (by omega)
  have hc := certified Compensated.at84 bits laws t (b := 5292/2^40) (m := 5292) (k := 2534)
    (l := 5050) (by decide +kernel) os h hg
  rw [he,mul_one_div]
  push_cast at hc ⊢
  exact hc

theorem through85 (hg : os.length ≤ 5290) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at85 bits laws t (a := 5100) (k := 2532) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg

theorem per85 (hg : os.length ≤ 5291) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤
      os.length * (1/2^40) := by
  rcases Nat.lt_or_eq_of_le hg with hl|he
  · exact through85 bits laws t os h (by omega)
  have hc := certified Compensated.at85 bits laws t (b := 5291/2^40) (m := 5291) (k := 2533)
    (l := 5050) (by decide +kernel) os h hg
  rw [he,mul_one_div]
  push_cast at hc ⊢
  exact hc

theorem per86 (hg : os.length ≤ 5284) :
    (stockLaw laws (n+1)).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤
      os.length * (1/2^40) :=
  interval Compensated.at86 bits laws t (a := 5100) (k := 2526) (l := 5050)
    (by decide +kernel) (by decide +kernel) os h hg
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
