module
public import FormalProof4FHE.TFHE.PBSVerifierProgram
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verifier
open Triple.Dormant
def checkChain (d g B b : ℕ) : Bool :=
  Precise.check true d (power d) g ((B:ℚ)/2^b)

variable (rows : RowLaws stock) (t : Twiddles) {d g B b : ℕ}

theorem linked {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op)
    (h : Fiber.linked os) (hg : os.length = g) (hc : checkChain d g B b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^b := by
  have he := Precise.certified_link bits rows t
    (b := (B:ℚ)/2^b) (d := d) (k := power d) hc os h hg.le
  push_cast at he
  exact he

theorem self (bits : Fin 1 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤ (B:ℝ)/2^b :=
  linked rows t bits _ (Fiber.self_linked g) (by simp [chain]) hc

theorem adjacent (bits : Fin 2 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure bits t d (FourStep.adjacent g))) ≤
      (B:ℝ)/2^b :=
  linked rows t bits _ (FourStep.linked_adjacent g) (by simp [FourStep.adjacent]) hc
end Circuit.Verifier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
