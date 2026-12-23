module
public import FormalProof4FHE.TFHE.PBSPreciseLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
set_option maxRecDepth 8000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint67 (os : List Op) (hg : (Cone.distinct n os).length ≤ 596) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 67 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 67) (k := 61) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem joint68 (os : List Op) (hg : (Cone.distinct n os).length ≤ 575) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 68 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 68) (k := 59) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem joint69 (os : List Op) (hg : (Cone.distinct n os).length ≤ 138) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 69) (k := 57) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem joint70 (os : List Op) (hg : (Cone.distinct n os).length ≤ 34) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 70 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 70) (k := 55) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem joint71 (os : List Op) (hg : (Cone.distinct n os).length ≤ 8) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 71) (k := 53) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem joint72 (os : List Op) (hg : (Cone.distinct n os).length ≤ 2) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (d := 72) (k := 51) (b := 1/2^40) (by decide +kernel) os hg
  push_cast at he
  exact he

theorem used71 (os : List Op) (hg : (Cone.distinct n os).length ≤ 606) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  used bits rows t (k := 53) (by decide +kernel) os hg

theorem all71 (os : List Op) (hg : os.length ≤ 606) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤
      os.length * (1/2^40) :=
  (used71 bits rows t os ((Chronology.size n os).trans hg)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))

theorem used72 (os : List Op) (hg : (Cone.distinct n os).length ≤ 605) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  used bits rows t (k := 51) (by decide +kernel) os hg

theorem all72 (os : List Op) (hg : os.length ≤ 605) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^40) :=
  (used72 bits rows t os ((Chronology.size n os).trans hg)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
