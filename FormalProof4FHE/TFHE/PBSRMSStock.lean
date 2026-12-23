module
public import FormalProof4FHE.TFHE.PBSRMSPer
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

theorem linked76 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^41) :=
  per bits rows t (q := use76) (r := 59) (k := 51) (by decide +kernel) os (.inl hl) hg

theorem used76 (os : List Op) (hg : (Cone.distinct n os).length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      (Cone.distinct n os).length * (1/2^41) :=
  used bits rows t (q := use76) (r := 59) (k := 51) (by decide +kernel) os hg

theorem all76 (os : List Op) (hg : os.length ≤ 960) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^41) :=
  (used76 bits rows t os ((Chronology.size n os).trans hg)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Chronology.size n os)) (by positivity))

theorem joint_link69 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤ 1/2^42 := by
  have he := certified bits rows t (q := use69) (r := 72) (d := 69) (k := 65)
    (b := 1/2^42) (by decide +kernel) os (.inl hl) hg
  push_cast at he
  exact he

theorem joint_link70 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 70 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (q := use70) (r := 70) (d := 70) (k := 63)
    (b := 1/2^40) (by decide +kernel) os (.inl hl) hg
  push_cast at he
  exact he

theorem joint_link71 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 1846) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 71 os)) ≤ 1/2^40 := by
  have he := certified bits rows t (q := use71) (r := 68) (d := 71) (k := 60)
    (b := 1/2^40) (by decide +kernel) os (.inl hl) hg
  push_cast at he
  exact he
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
