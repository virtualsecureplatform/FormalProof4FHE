module
public import FormalProof4FHE.TFHE.PBSFringeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- The new circuit-wide bound applies to the literal program as well
as the fixed circuit after sharing identical requests. -/
def whole (d m B : ℕ) : Bool :=
  decide (42 ≤ d ∧ d ≤ (Compensated.request d).1 ∧ 55 ≤ (Compensated.request d).1 ∧ m ≤ 2547) &&
    decide (cost (Compensated.request d).2 m ≤ Verifier.charge B)

def passes (n d B : ℕ) (os : List Op) :=
  whole d os.length B || Accept.passes n d B os ||
    whole d (Cone.distinct n os).length B

def checkProgram (N d B : ℕ) (g : List Op) :=
  ((decide (0 < N) && Inspect.legal N g) && passes (N-1) d B (Inspect.program N g)) ||
    Compensated.checkProgram N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem whole_sound {m B : ℕ} (os : List Op)
    (hg : (Cone.distinct n os).length ≤ m) (h : whole d m B) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  simp only [whole,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hr,hd,hm⟩,hb⟩ := h
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  exact (measureReal_mono (Margin.shrink bits t hl hr os)).trans
    ((distinct _ bits t rows os hd hg hm).trans ((Rat.cast_le.mpr hb).trans hq.le))

theorem passes_sound {B : ℕ} (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  simp only [passes,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact whole_sound bits rows t os (Chronology.size n os) h
  · exact Accept.passes_sound bits rows t os h
  exact whole_sound bits rows t os le_rfl h

theorem verify (B : ℕ) (g : List Op) (h : checkProgram (n+1) d B g = true) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Inspect.valid,Inspect.equivalent] at h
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
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
