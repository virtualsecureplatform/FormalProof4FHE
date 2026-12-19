module
public import FormalProof4FHE.TFHE.PBSCompensatedCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def checkChain (d g B b : ℕ) : Bool :=
  offer d true g ((B:ℚ)/2^b) || Margin.checkChain d g B b

variable (rows : RowLaws stock) (t : Twiddles) {d g B b : ℕ}

theorem chain_sound {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op)
    (h : Fiber.linked os) (hg : os.length = g) (hc : checkChain d g B b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^b := by
  rw [checkChain,Bool.or_eq_true] at hc
  rcases hc with ha|hold
  · have he := offer_link bits rows t ha os h hg.le
    push_cast at he
    exact he
  exact Margin.chain_sound rows t bits os h hg hold

theorem self (bits : Fin 1 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤ (B:ℝ)/2^b :=
  chain_sound rows t bits _ (Fiber.self_linked g) (by simp [chain]) hc

theorem adjacent (bits : Fin 2 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure bits t d (FourStep.adjacent g))) ≤
      (B:ℝ)/2^b :=
  chain_sound rows t bits _ (FourStep.linked_adjacent g) (by simp [FourStep.adjacent]) hc
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
