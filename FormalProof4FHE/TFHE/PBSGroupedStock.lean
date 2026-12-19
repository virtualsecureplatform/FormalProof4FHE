module
public import FormalProof4FHE.TFHE.PBSGroupedCert
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option maxRecDepth 8000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint65 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 65 os)) ≤ 1/2^43 := by
  have he := certified bits rows t (d := 65) (k := 65) (b := 1/2^43)
    (by decide +kernel) (by decide) os hg
  push_cast at he
  exact he

theorem joint66 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ 1/2^43 := by
  have he := certified bits rows t (d := 66) (k := 63) (b := 1/2^43)
    (by decide +kernel) (by decide) os hg
  push_cast at he
  exact he

theorem joint67 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 67 os)) ≤ 1/2^41 := by
  have he := certified bits rows t (d := 67) (k := 61) (b := 1/2^41)
    (by decide +kernel) (by decide) os hg
  push_cast at he
  exact he

theorem used72 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^41) :=
  used bits rows t (k := 51) (by decide +kernel) (by decide) os hg

theorem all72 (os : List Op) (hg : os.length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^41) :=
  (used72 bits rows t os ((Chronology.size n os).trans hg)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
