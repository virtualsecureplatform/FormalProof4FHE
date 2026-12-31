module
public import FormalProof4FHE.HasteBoots.HayateJointRounds

@[expose] public section
/-! Necessary and sufficient release preflight conditions for
progress to the transcript. The number of extension iterations
follows from the zip length even before the length guards are applied. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}

namespace JointVM

variable (srv : Service X H) (a : Inputs X) (h : H)


theorem scan_body (i : Nat) (more : i < a.limit) (nz : (a.stage (1+i)).rows ≠ 0) :
    (program srv).guard (a.scanning i h) (a.checkAt i) (a.scanning (i+1) h) := by
  have first : (program srv).guard (a.roundAt i 74 h)
      ((a.round i).answers.len = (a.stage (1+i)).samples * (a.stage (1+i)).rows % 2^64)
      (a.roundAt i 82 h) :=
    Code.comparison (bad := 81) 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      (fun _ _ _ => Code.returns_none (c := program srv) 4 rfl)
  let m := fun b => (program srv).before (a.roundAt i 82 h) b 1 87
  have eq (b : Bank X) : (program srv).run (a.roundAt i 82 h) b 2 =
      resume 92 86 (if (a.stage (1+i)).rows = 0 then none
        else some (.word (a.stage (1+i)).rows.log2,m b)) := rfl
  simp only [ite_eq_right nz] at eq
  have log : (program srv).leads (a.roundAt i 82 h) (a.roundAt i 92 h) :=
    Code.hop 2 (m := fun b => (m b).write 86 (.word (a.stage (1+i)).rows.log2))
      eq (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  let step : Site X H := ⟨96,a.scan (i+1),h⟩
  have second : (program srv).guard (a.roundAt i 92 h)
      ((a.round i).polys.len = (a.stage (1+i)).rows.log2) step :=
    Code.comparison (bad := 95) 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      (fun _ _ _ => Code.returns_none (c := program srv) 4 rfl)
  have back : (program srv).leads step (a.scanning (i+1) h) :=
    Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact (scan_one srv a h i more).guard (first.trans (log.guard (second.lead back)))

theorem scan_all (nz : ∀ i < a.limit, (a.stage (1+i)).rows ≠ 0) (i : Nat) :
    (program srv).guard (a.scanning i h) (∀ j, i ≤ j → j < a.limit → a.checkAt j)
      (a.before 73 h) := by
  by_cases more : i < a.limit
  · refine ((scan_body srv a h i more (nz i more)).trans (scan_all nz (i+1))).change ?_
    constructor
    · rintro ⟨first,rest⟩ j lo hi
      by_cases eq : i = j
      · rw [← eq]; exact first
      exact rest _ (by omega) hi
    exact fun all => ⟨all i (Nat.le_refl i) more,fun j lo hi => all j (by omega) hi⟩
  exact ⟨fun _ => scan_end srv a h i more, fun bad => False.elim
    (bad fun _ lo hi => False.elim (more (Nat.lt_of_le_of_lt lo hi)))⟩
termination_by a.limit - i

def Inputs.checked (a : Inputs X) :=
  a.point.len = (a.stage 0).width.log2 ∧ a.answers.len = product a ∧
    a.base.len = a.groups.len ∧ a.size = a.links ∧ a.roots.len = a.links ∧
    a.last.len = (a.stage a.links).width ∧ ∀ j < a.limit, a.checkAt j

theorem checked (nz : (a.stage 0).width ≠ 0) (pos : a.targets.len ≠ 0)
    (le : a.links < 2^64) (fit : product a < 2^64)
    (rows : ∀ i < a.limit, (a.stage (1+i)).rows ≠ 0) :
    (program srv).guard (a.entry h) a.checked (a.before 73 h) := by
  refine ((headers srv a h nz pos le fit).trans
    ((scan_start srv a h).guard (scan_all srv a h rows 0))).change ?_
  simp only [Inputs.checked,and_assoc,Nat.zero_le,true_implies]

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
