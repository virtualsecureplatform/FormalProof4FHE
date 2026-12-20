module
public import FormalProof4FHE.TFHE.PBSAcceptBranch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Accept
open Double Triple.Dormant
/-- A repeated request can hide a linked run in the original
wire list. Recompute both the length and the branching cut after caching. -/
def recheck (n d B : ℕ) (os : List Op) :=
  let ys := Cone.distinct n os
  decide (42 ≤ d) && ((consecutive ys && linked d ys.length (Verifier.charge B)) || branch d B ys)

def passes (n d B : ℕ) (os : List Op) :=
  whole d os.length B ||
    ((consecutive os && linked d os.length (Verifier.charge B)) || branch d B os) ||
    Inspect.passes n d B os || (whole d (Cone.distinct n os).length B || recheck n d B os)

def checkProgram (N d B : ℕ) (g : List Op) :=
  ((decide (0 < N) && Inspect.legal N g) && passes (N-1) d B (Inspect.program N g)) ||
    Compensated.checkProgram N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem passes_sound {B : ℕ} (os : List Op) (h : passes n d B os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ (B:ℝ)/2^40 := by
  simp only [passes,Bool.or_eq_true,Bool.and_eq_true,consecutive_iff] at h
  have hq : (Verifier.charge B:ℝ) = (B:ℝ)/2^40 := by unfold Verifier.charge;push_cast;rfl
  rcases h with ((hp|(⟨hl,hc⟩|hb))|hi)|(hp|hs)
  · exact (whole_sound bits rows t os (Chronology.size n os) hp).trans_eq hq
  · exact (by_link rows t bits os hl hc).trans_eq hq
  · exact (branch_sound bits rows t os hb).trans_eq hq
  · exact Inspect.passes_sound bits rows t os hi
  · exact (whole_sound bits rows t os le_rfl hp).trans_eq hq
  simp only [recheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,consecutive_iff] at hs
  refine (measureReal_mono (Profile.compact bits t hs.1 _)).trans (le_trans ?_ hq.le)
  exact hs.2.elim (fun h => by_link rows t bits _ h.1 h.2) (branch_sound bits rows t _)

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
end Circuit.Accept
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
