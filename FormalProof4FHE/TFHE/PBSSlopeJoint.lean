module
public import FormalProof4FHE.TFHE.PBSSlopePer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option maxRecDepth 8000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint69 (os : List Op) (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^44 := by
  have he := grouped bits rows t (q := RMS.use69) (r := 72) (d := 69) (k := 65)
    (b := 1/2^44) (by decide +kernel) os hg hg
  push_cast at he
  exact he

theorem joint70 (os : List Op) (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 70 os)) ≤ 1/2^42 := by
  have he := grouped bits rows t (q := RMS.use70) (r := 70) (d := 70) (k := 63)
    (b := 1/2^42) (by decide +kernel) os hg hg
  push_cast at he
  exact he

theorem joint71 (os : List Op) (hg : (Cone.distinct n os).length ≤ 1356) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := RMS.use71) (r := 68) (d := 71) (k := 60)
    (b := 1/2^40) (by decide +kernel) os hg hg
  push_cast at he
  exact he
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
