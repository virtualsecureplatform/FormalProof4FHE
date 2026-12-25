module
public import FormalProof4FHE.TFHE.PBSMirrorLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
set_option maxRecDepth 8000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint61 (os : List Op) (hg : (Cone.distinct n os).length ≤ 596) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 61 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 62) (by decide +kernel) os hg

theorem joint62 (os : List Op) (hg : (Cone.distinct n os).length ≤ 595) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 62 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 60) (by decide +kernel) os hg

theorem joint63 (os : List Op) (hg : (Cone.distinct n os).length ≤ 175) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 63 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 57) (by decide +kernel) os hg

theorem joint64 (os : List Op) (hg : (Cone.distinct n os).length ≤ 33) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 64 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 55) (by decide +kernel) os hg

theorem joint65 (os : List Op) (hg : (Cone.distinct n os).length ≤ 6) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 65 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 52) (by decide +kernel) os hg

theorem joint66 (os : List Op) (hg : (Cone.distinct n os).length ≤ 1) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ 1/2^40 :=
  certified bits rows t (k := 50) (by decide +kernel) os hg

theorem numbered61 (g : List Op) (hv : Program.valid (n+1) g) (hg : g.length ≤ 596) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t 61 g)) ≤ 1/2^40 := by
  refine (measureReal_mono ?_).trans
    (joint61 bits rows t (Program.program (n+1) g)
      ((Chronology.size n _).trans (by rwa [Program.length_program])))
  exact fun v hv' => (Program.equivalent bits t g hv v).mp hv'
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
