module
public import FormalProof4FHE.TFHE.PBSFoldedLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
def fits (d g : ℕ) (b : ℚ) : Bool :=
  within (RMS.profile d).1 (RMS.profile d).2 d (RMS.power d) g b

def checkChain (d g B b : ℕ) : Bool :=
  RMS.checkChain d g B b || fits d g ((B:ℚ)/2^b)

variable (rows : RowLaws stock) (t : Twiddles) {d g B b : ℕ}

theorem linked {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op)
    (h : Fiber.linked os) (hg : os.length = g) (hc : checkChain d g B b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^b := by
  rw [checkChain,Bool.or_eq_true] at hc
  rcases hc with hold|ha
  · exact RMS.linked rows t bits os h hg hold
  have he := certified bits rows t (q := (RMS.profile d).1) (r := (RMS.profile d).2)
    (b := (B:ℚ)/2^b) (d := d) (k := RMS.power d) ha os h hg.le
  push_cast at he
  exact he

theorem self (bits : Fin 1 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤ (B:ℝ)/2^b :=
  linked rows t bits _ (Fiber.self_linked g) (by simp [chain]) hc

theorem adjacent (bits : Fin 2 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure bits t d (FourStep.adjacent g))) ≤
      (B:ℝ)/2^b :=
  linked rows t bits _ (FourStep.linked_adjacent g) (by simp [FourStep.adjacent]) hc
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
