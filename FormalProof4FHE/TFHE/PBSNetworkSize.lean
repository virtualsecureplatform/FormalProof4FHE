module
public import FormalProof4FHE.TFHE.PBSProgramCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Program
open Double Triple.Dormant Fiber
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

/-- A size-only acceptance theorem for every nonempty well-formed
numbered NAND program, with no restrictions on fan-out or depth. -/
theorem accepts66 (g : List Op) (h : valid (n+1) g) (h₀ : 0 < g.length) (hg : g.length ≤ 604) :
    check (n+1) 66 g.length g := by
  change (decide (0 < n+1) && checkWith (Chronology.stepTest n) n 66 50 735 707 g
    (g.length * 2^39)) = true
  rw [checkWith,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨by simp,⟨decide_eq_true ⟨h,by decide,by decide⟩,Tilt.check66⟩,?_⟩
  unfold fits
  have ha : Chronology.amount 707 (program (n+1) g).length ≤ g.length * 2^39 := by
    rw [length_program]
    exact Chronology.interval 707 _ 604 (by decide +kernel) (by decide +kernel) _ h₀ hg
  simp only [decide_eq_true ha,Bool.true_or]

theorem all66 (g : List Op) (h : valid (n+1) g) (hg : g.length ≤ 604) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t 66 g)) ≤ g.length / 2^40 := by
  have hh := Chronology.all66 bits rows t (program (n+1) g) (by rwa [length_program])
  rw [length_program,mul_one_div] at hh
  refine (measureReal_mono ?_).trans hh
  exact fun v hv => (equivalent bits t g h v).mp hv

theorem counted66 (g : List Op) (h : valid (n+1) g)
    (hg : (Cone.distinct n (program (n+1) g)).length ≤ 604) :
    (stockLaw rows (n+1)).real (Set.ofPred (failure bits t 66 g)) ≤
      (Cone.distinct n (program (n+1) g)).length / 2^40 := by
  have hh := Chronology.used66 bits rows t _ hg
  rw [mul_one_div] at hh
  refine (measureReal_mono ?_).trans hh
  exact fun v hv => (equivalent bits t g h v).mp hv
end Circuit.Program
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
