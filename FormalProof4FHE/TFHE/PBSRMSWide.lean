module
public import FormalProof4FHE.TFHE.PBSRMSStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
set_option maxRecDepth 8000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint69 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^45 := by
  have he := grouped bits rows t (q := use69) (r := 72) (d := 69) (k := 65)
    (b := 1/2^45) (by decide +kernel) os hg hg
  push_cast at he
  exact he

theorem joint70 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 70 os)) ≤ 1/2^43 := by
  have he := grouped bits rows t (q := use70) (r := 70) (d := 70) (k := 63)
    (b := 1/2^43) (by decide +kernel) os hg hg
  push_cast at he
  exact he

theorem joint71 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use71) (r := 68) (d := 71) (k := 60)
    (b := 1/2^40) (by decide +kernel) os hg hg
  push_cast at he
  exact he

theorem joint72 (os : List Op) (hg : (Cone.distinct n os).length ≤ 437) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use72) (r := 66) (d := 72) (k := 58)
    (b := 1/2^40) (by decide +kernel) os (by omega) hg
  push_cast at he
  exact he

theorem joint73 (os : List Op) (hg : (Cone.distinct n os).length ≤ 109) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 73 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use73) (r := 64) (d := 73) (k := 56)
    (b := 1/2^40) (by decide +kernel) os (by omega) hg
  push_cast at he
  exact he

theorem joint74 (os : List Op) (hg : (Cone.distinct n os).length ≤ 29) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 74 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use74) (r := 62) (d := 74) (k := 54)
    (b := 1/2^40) (by decide +kernel) os (by omega) hg
  push_cast at he
  exact he

theorem joint75 (os : List Op) (hg : (Cone.distinct n os).length ≤ 8) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 75 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use75) (r := 60) (d := 75) (k := 53)
    (b := 1/2^40) (by decide +kernel) os (by omega) hg
  push_cast at he
  exact he

theorem joint76 (os : List Op) (hg : (Cone.distinct n os).length ≤ 2) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 := by
  have he := grouped bits rows t (q := use76) (r := 59) (d := 76) (k := 51)
    (b := 1/2^40) (by decide +kernel) os (by omega) hg
  push_cast at he
  exact he
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
