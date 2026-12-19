module
public import FormalProof4FHE.TFHE.PBSMirrorCert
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

theorem linked59 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 59 os)) ≤ 1/2^43 :=
  certified_link bits rows t (k := 67) (by decide +kernel) os h hg

theorem linked60 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 60 os)) ≤ 1/2^42 :=
  certified_link bits rows t (k := 65) (by decide +kernel) os h hg

theorem linked61 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 61 os)) ≤ 1/2^40 :=
  certified_link bits rows t (k := 62) (by decide +kernel) os h hg

theorem linked62 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 966) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 62 os)) ≤ 1/2^40 :=
  certified_link bits rows t (k := 60) (by decide +kernel) os h hg

theorem self61 (b : Fin 1 → Bool) (m : ℕ) (hm : m ≤ 4933) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 61 (chain m))) ≤ 1/2^40 :=
  linked61 b rows t _ (Fiber.self_linked m) (by simpa [chain] using hm)

theorem adjacent61 (b : Fin 2 → Bool) (m : ℕ) (hm : m ≤ 4933) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 61 (FourStep.adjacent m))) ≤ 1/2^40 :=
  linked61 b rows t _ (FourStep.linked_adjacent m) (by simpa [FourStep.adjacent] using hm)
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
