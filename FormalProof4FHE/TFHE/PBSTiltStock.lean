module
public import FormalProof4FHE.TFHE.PBSTiltLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
open Circuit
set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem used66 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2512) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t 66 v os} ≤ os.length * (1/2^40) :=
  linked_bound bits rows t (by decide) (by decide) check66 40 2512
    (by norm_num) (by norm_num) os h hn

theorem used65 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2513) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t 65 v os} ≤ os.length * (1/2^40) :=
  linked_bound bits rows t (by decide) (by decide) check65 40 2513
    (by norm_num) (by norm_num) os h hn

theorem used64 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2514) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t 64 v os} ≤ os.length * (1/2^40) :=
  linked_bound bits rows t (by decide) (by decide) check64 40 2514
    (by norm_num) (by norm_num) os h hn

theorem used65_41 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2512) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t 65 v os} ≤ os.length * (1/2^41) :=
  linked_bound bits rows t (by decide) (by decide) check65 41 2512
    (by norm_num) (by norm_num) os h hn

theorem used64_42 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2511) :
    (stockLaw rows (n+1)).real {v | Radius.missed bits t 64 v os} ≤ os.length * (1/2^42) :=
  linked_bound bits rows t (by decide) (by decide) check64 42 2511
    (by norm_num) (by norm_num) os h hn

theorem outputs66 (os : List Op) (h : Fiber.linked os) (hn : os.length ≤ 2512) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  (measureReal_mono fun v hv => missed bits t (by decide) os v hv).trans
    (used66 bits rows t os h hn)

theorem self66 (b : Fin 1 → Bool) (m : ℕ) (hm : m ≤ 2512) :
    (stockLaw rows 1).real (Set.ofPred (failure b t 66 (chain m))) ≤ m * (1/2^40) := by
  simpa only [chain,List.length_replicate] using outputs66 b rows t _
    (Fiber.self_linked m) (by simpa [chain] using hm)

theorem adjacent66 (b : Fin 2 → Bool) (m : ℕ) (hm : m ≤ 2512) :
    (stockLaw rows 2).real (Set.ofPred (failure b t 66 (FourStep.adjacent m))) ≤ m * (1/2^40) := by
  simpa only [FourStep.adjacent,List.length_replicate] using outputs66 b rows t _
    (FourStep.linked_adjacent m) (by simpa [FourStep.adjacent] using hm)

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
