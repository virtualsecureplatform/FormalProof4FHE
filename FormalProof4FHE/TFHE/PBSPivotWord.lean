module
public import FormalProof4FHE.TFHE.PBSPivotStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pivot
open Double Triple.Dormant Fiber
open Circuit.Radius (missed)
set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem used66 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real {v | missed bits t 66 v os} ≤ os.length * (1/2^40) :=
  used bits rows t (by decide) (by decide) Tilt.check66 40 (by norm_num) os h hn

theorem used65 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real {v | missed bits t 65 v os} ≤ os.length * (1/2^41) :=
  used bits rows t (by decide) (by decide) Tilt.check65 41 (by norm_num) os h hn

theorem used64 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real {v | missed bits t 64 v os} ≤ os.length * (1/2^42) :=
  used bits rows t (by decide) (by decide) Tilt.check64 42 (by norm_num) os h hn

theorem used61 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real {v | missed bits t 61 v os} ≤ os.length * (1/2^43) :=
  used bits rows t (by decide) (by decide) Tilt.check61 43 (by norm_num) os h hn
theorem outputs66 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => Tilt.missed bits t (by decide) os v hv).trans
    (used66 bits rows t os h hn)

theorem self66 (b : Fin 1 → Bool) (m : ℕ) (hm : m ≤ 4211) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 66 (chain m))) ≤ m * (1/2^40) := by
  simpa only [chain,List.length_replicate] using outputs66 b rows t _
    (Fiber.self_linked m) (by simpa [chain] using hm)

theorem adjacent66 (b : Fin 2 → Bool) (m : ℕ) (hm : m ≤ 4211) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure b t 66 (FourStep.adjacent m))) ≤ m * (1/2^40) := by
  simpa only [FourStep.adjacent,List.length_replicate] using outputs66 b rows t _
    (FourStep.linked_adjacent m) (by simpa [FourStep.adjacent] using hm)

end Circuit.Pivot
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
