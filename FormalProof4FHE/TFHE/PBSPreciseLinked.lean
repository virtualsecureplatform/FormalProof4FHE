module
public import FormalProof4FHE.TFHE.PBSPrecisePer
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

theorem joint_link64 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 64 os)) ≤ 1/2^44 := by
  have he := certified_link bits rows t (d := 64) (k := 68) (b := 1/2^44)
    (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem joint_link65 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 65 os)) ≤ 1/2^42 := by
  have he := certified_link bits rows t (d := 65) (k := 65) (b := 1/2^42)
    (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem joint_link66 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ 1/2^41 := by
  have he := certified_link bits rows t (d := 66) (k := 63) (b := 1/2^41)
    (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem joint_link67 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 2456) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 67 os)) ≤ 1/2^40 := by
  have he := certified_link bits rows t (d := 67) (k := 61) (b := 1/2^40)
    (by decide +kernel) os h hg
  push_cast at he
  exact he

theorem linked72 (os : List Op) (h : Fiber.linked os) (hg : os.length ≤ 4933) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤ os.length * (1/2^41) :=
  linked_per bits rows t (k := 51) (by decide +kernel) os h hg

theorem self72 (b : Fin 1 → Bool) (m : ℕ) (hm : m ≤ 4933) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 72 (chain m))) ≤ m * (1/2^41) := by
  simpa only [chain,List.length_replicate] using linked72 b rows t _
    (Fiber.self_linked m) (by simpa [chain] using hm)

theorem adjacent72 (b : Fin 2 → Bool) (m : ℕ) (hm : m ≤ 4933) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 72 (FourStep.adjacent m))) ≤ m * (1/2^41) := by
  simpa only [FourStep.adjacent,List.length_replicate] using linked72 b rows t _
    (FourStep.linked_adjacent m) (by simpa [FourStep.adjacent] using hm)
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
