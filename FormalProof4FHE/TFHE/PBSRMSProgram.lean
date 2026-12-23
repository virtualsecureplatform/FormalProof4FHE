module
public import FormalProof4FHE.TFHE.PBSRMSRoute
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
/-- Keep previously certified circuits accepted. Test the sharper
bounds first, in particular the size-only and linked tests before
performing any ancestor analysis. -/
def checkProgram (N d B : ℕ) (g : List Op) : Bool :=
  (decide (0 < N ∧ Program.valid N g) && passes (N-1) d B (Program.program N g)) ||
    Verifier.check N d B g

variable {n d : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem sound (B : ℕ) (g : List Op) (h : checkProgram (n+1) d B g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ (B:ℝ)/2^40 := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨hv,hp⟩ | hold
  · refine (measureReal_mono ?_).trans (passes_sound bits rows t (Program.program (n+1) g) hp)
    exact fun v hv' => (Program.equivalent bits t g (of_decide_eq_true hv).2 v).mp hv'
  exact Verifier.sound bits rows t B g hold

theorem single_budget (g : List Op) (h : checkProgram (n+1) d 1 g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Program.failure bits t d g)) ≤ 1/2^40 := by
  simpa only [Nat.cast_one] using sound bits rows t _ _ h

theorem accepts76 (g : List Op) (hv : Program.valid (n+1) g) (h₀ : 0 < g.length)
    (hg : g.length ≤ 960) : checkProgram (n+1) 76 g.length g := by
  rw [checkProgram,Bool.or_eq_true,Bool.and_eq_true]
  refine Or.inl ⟨decide_eq_true ⟨by omega,hv⟩,?_⟩
  simp only [passes,Bool.or_eq_true]
  refine Or.inl (Or.inl ?_)
  rw [Bool.and_eq_true,Program.length_program,Verifier.charge,← mul_one_div]
  refine ⟨?_,decide_eq_true (Or.inl hg)⟩
  rw [affordable,show power 76 = 51 by decide +kernel]
  exact to_budget (q := use76) (r := 59) (d := 76) (k := 51) (z := 40) (by decide +kernel) h₀ (hg.trans (by decide))
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
