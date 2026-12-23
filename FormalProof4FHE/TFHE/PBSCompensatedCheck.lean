module
public import FormalProof4FHE.TFHE.PBSCompensatedProgram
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
def checkProgram (N d B : ℕ) (g : List Op) : Bool :=
  (decide (0 < N ∧ Program.valid N g) && passes (N-1) d B (Program.program N g)) ||
    Margin.checkProgram N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem sound (B : ℕ) (g : List Op) (h : checkProgram (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hv,hp⟩ | hold
  · refine (measureReal_mono ?_).trans (passes_sound bits rows t (Program.program (n+1) g) hp)
    exact fun v hv' => (Program.equivalent bits t g (of_decide_eq_true hv).2 v).mp hv'
  exact Margin.sound bits rows t B g hold

theorem single_budget (g : List Op) (h : checkProgram (n+1) d 1 g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ 1/2^40 := by
  simpa only [Nat.cast_one] using sound bits rows t _ _ h

theorem accepts86 (g : List Op) (hv : Program.valid (n+1) g) (h₀ : 0 < g.length)
    (hg : g.length ≤ 1356) : checkProgram (n+1) 86 g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true]
  refine Or.inl ⟨decide_eq_true ⟨by omega,hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true]
  refine Or.inl (Or.inl (Or.inl ?_))
  rw [offer,Bool.and_eq_true,Program.length_program,Verifier.charge,← mul_one_div]
  exact ⟨by decide +kernel,Margin.per at86 (by decide +kernel) h₀ hg⟩
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
