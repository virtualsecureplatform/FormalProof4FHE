module
public import FormalProof4FHE.TFHE.PBSFoldedChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
def checkProgram (N d B : ℕ) (g : List Op) : Bool :=
  (decide (0 < N ∧ Program.valid N g ∧ Fiber.linked (Program.program N g)) &&
    fits d g.length (Verifier.charge B)) || RMS.checkProgram N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem sound (B : ℕ) (g : List Op) (h : checkProgram (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hv,hp⟩ | hold
  · obtain ⟨_,hg,hl⟩ := of_decide_eq_true hv
    refine (measureReal_mono ?_).trans (linked rows t (g := g.length) (d := d) (B := B) (b := 40)
      bits (Program.program (n+1) g) hl (Program.length_program _ _) ?_)
    · exact fun v hv' => (Program.equivalent bits t g hg v).mp hv'
    rw [checkChain,Bool.or_eq_true]
    exact Or.inr hp
  exact RMS.sound bits rows t B g hold
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
