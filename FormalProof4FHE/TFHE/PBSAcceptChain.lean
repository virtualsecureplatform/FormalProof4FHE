module
public import FormalProof4FHE.TFHE.PBSRampTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant
/-- Choose a binary pivot threshold near the balance of the two
terms. Soundness for every threshold is checked separately. -/
def threshold (m : ℕ) := 2510 - (71*(5239-m)+90)/100

def linked (d m : ℕ) (b : ℚ) :=
  decide (42 ≤ d ∧ d ≤ (Compensated.request d).1) &&
    (AngleCount.fits (Compensated.request d).2 m b ||
      Priority.fits (Compensated.request d).2 (threshold m) 5050 m b ||
      Cascade.fits (Compensated.request d).2 (m-2735) 5050 m b ||
      Taper.fits (Compensated.request d).2 (m-2735) 5050 m b)

def checkChain (d g B b : ℕ) : Bool :=
  linked d g ((B:ℚ)/2^b) || Compensated.checkChain d g B b

variable (rows : RowLaws stock) (t : Twiddles) {d g B b : ℕ}

theorem by_link {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op)
    (hl : Fiber.linked os) {q : ℚ} (hc : linked d os.length q) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (q:ℝ) := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hc
  refine (measureReal_mono (Margin.shrink bits t hc.1.1 hc.1.2 os)).trans ?_
  rcases hc.2 with ((h|h)|h)|h
  · exact AngleCount.enough_link _ bits rows t h os hl le_rfl
  · exact Priority.certified _ bits rows t h os hl le_rfl
  · exact Cascade.certified _ bits rows t h os hl le_rfl
  exact Taper.certified _ bits rows t h os hl le_rfl

theorem chain_sound {n : ℕ} (bits : Fin (n+1) → Bool) (os : List Op)
    (h : Fiber.linked os) (hg : os.length = g) (hc : checkChain d g B b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^b := by
  rw [checkChain,Bool.or_eq_true] at hc
  rcases hc with ha|hold
  · rw [← hg] at ha
    have he := by_link rows t bits os h ha
    push_cast at he
    exact he
  exact Compensated.chain_sound rows t bits os h hg hold

theorem self (bits : Fin 1 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤ (B:ℝ)/2^b :=
  chain_sound rows t bits _ (Fiber.self_linked g) (by simp [chain]) hc

theorem adjacent (bits : Fin 2 → Bool) (hc : checkChain d g B b) :
    (stockLaw rows 2).real (Set.ofPred (Tilt.failure bits t d (FourStep.adjacent g))) ≤
      (B:ℝ)/2^b :=
  chain_sound rows t bits _ (FourStep.linked_adjacent g) (by simp [FourStep.adjacent]) hc
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
