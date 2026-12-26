module
public import FormalProof4FHE.TFHE.PBSChronologyFixed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem used66 (os : List Op) (h : (Cone.distinct n os).length ≤ 604) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  per_gate bits rows t (by decide) (by decide) (Tilt.priced Tilt.check66).2
    604 40 (by decide) (by decide +kernel) (by decide +kernel) os h

theorem used65 (os : List Op) (h : (Cone.distinct n os).length ≤ 602) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 65 os)) ≤
      (Cone.distinct n os).length * (1/2^42) :=
  per_gate bits rows t (by decide) (by decide) (Tilt.priced Tilt.check65).2
    602 42 (by decide) (by decide +kernel) (by decide +kernel) os h

theorem used64 (os : List Op) (h : (Cone.distinct n os).length ≤ 602) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 64 os)) ≤
      (Cone.distinct n os).length * (1/2^43) :=
  per_gate bits rows t (by decide) (by decide) (Tilt.priced Tilt.check64).2
    602 43 (by decide) (by decide +kernel) (by decide +kernel) os h

theorem used61 (os : List Op) (h : (Cone.distinct n os).length ≤ 602) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 61 os)) ≤
      (Cone.distinct n os).length * (1/2^43) :=
  per_gate bits rows t (by decide) (by decide) (Tilt.priced Tilt.check61).2
    602 43 (by decide) (by decide +kernel) (by decide +kernel) os h

/-- No restriction on how the circuit is wired. -/
theorem all66 (os : List Op) (h : os.length ≤ 604) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      os.length * (1/2^40) :=
  (used66 bits rows t os ((size n os).trans h)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size n os)) (by positivity))

theorem joint65 (os : List Op) (h : (Cone.distinct n os).length ≤ 5) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 65 os)) ≤ 1/2^40 :=
  joint_one bits rows t (by decide) (by decide) (Tilt.priced Tilt.check65).2
    5 (by decide +kernel) os h

theorem joint64 (os : List Op) (h : (Cone.distinct n os).length ≤ 19) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 64 os)) ≤ 1/2^40 :=
  joint_one bits rows t (by decide) (by decide) (Tilt.priced Tilt.check64).2
    19 (by decide +kernel) os h

theorem joint61 (os : List Op) (h : (Cone.distinct n os).length ≤ 45) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 61 os)) ≤ 1/2^40 :=
  joint_one bits rows t (by decide) (by decide) (Tilt.priced Tilt.check61).2
    45 (by decide +kernel) os h

end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
