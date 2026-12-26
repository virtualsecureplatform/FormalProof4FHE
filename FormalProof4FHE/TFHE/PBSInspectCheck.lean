module
public import FormalProof4FHE.TFHE.PBSInspectPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
def passes (n d B : ℕ) (os : List Op) :=
  decide (42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧ 55 ≤ (Compensated.request d).1) &&
    (test (Compensated.request d).2 os.length B os || test (Compensated.request d).2 (Cone.distinct n os).length B os)

def checkProgram (N d B : ℕ) (g : List Op) :=
  ((decide (0 < N) && legal N g) && passes (N-1) d B (program N g)) ||
    Compensated.checkProgram N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem passes_sound {B : ℕ} (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨hl,hr,hd⟩,hp⟩ := h
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  refine (measureReal_mono (Margin.shrink bits t hl hr os)).trans (le_trans ?_ hq.le)
  rcases hp with hp|hp
  · exact tested _ bits t rows os hd (Chronology.size n os) hp
  exact tested _ bits t rows os hd le_rfl hp

theorem verify (B : ℕ) (g : List Op) (h : checkProgram (n+1) d B g = true) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,valid,equivalent] at h
  rcases h with ⟨hv,hp⟩ | hold
  · refine (measureReal_mono ?_).trans (passes_sound bits rows t (Program.program (n+1) g) hp)
    exact fun v hv' => (Program.equivalent bits t g hv.2 v).mp hv'
  exact Compensated.sound bits rows t B g hold

/-- Package the kernel computation so that applying its result to
a large concrete program never needs to evaluate the Boolean again. -/
structure Passed (N d B : ℕ) (g : List Op) : Prop where
  checked : checkProgram N d B g = true

theorem certified {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (B : ℕ) (g : List Op) (h : Passed (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 :=
  verify bits rows t B g h.checked
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
