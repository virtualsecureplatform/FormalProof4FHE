module
public import FormalProof4FHE.TFHE.PBSFoldedInterval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem linked41 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5159) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^41) := by
  by_cases h : os.length ≤ 4933
  · exact RMS.linked76 bits rows t os hl h
  exact interval bits rows t (q := RMS.use76) (r := 59) (k := 51) (l := 4934)
    (by decide +kernel) os hl (by omega) hg

theorem linked76 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5173) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤
      os.length * (1/2^40) := by
  by_cases h : os.length ≤ 5159
  · refine (linked41 bits rows t os hl h).trans ?_
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact interval bits rows t (q := RMS.use76) (r := 59) (k := 51) (l := 5160)
    (by decide +kernel) os hl (by omega) hg

theorem linked75 (os : List Op) (hl : Fiber.linked os) (hg : os.length ≤ 5176) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 75 os)) ≤
      os.length * (1/2^40) := by
  by_cases h : os.length ≤ 5173
  · refine (measureReal_mono ?_).trans (linked76 bits rows t os hl h)
    rintro v ⟨i,hi,hf⟩
    exact ⟨i,hi,fun hw => hf (RMS.shrink (by decide) (by decide) _ _ _ hw)⟩
  exact interval bits rows t (q := RMS.use75) (r := 60) (k := 53) (l := 5174)
    (by decide +kernel) os hl (by omega) hg
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
