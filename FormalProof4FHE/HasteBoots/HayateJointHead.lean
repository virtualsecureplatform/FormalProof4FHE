module
public import FormalProof4FHE.HasteBoots.HayateJointSizes
public import FormalProof4FHE.HasteBoots.HayateJointHop

@[expose] public section
/-! The head dimensions follow from checked usize arithmetic.
This includes the overflows and the short-circuit point length test. -/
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

theorem head_width (nz : (a.stage 0).width ≠ 0) :
    (program srv).leads (a.before 17 h) (a.test 24 h) := by
  let m := fun b => (program srv).before (a.before 17 h) b 1 21
  have eq (b : Bank X) : (program srv).run (a.before 17 h) b 2 =
      resume 24 26 (if (a.stage 0).width = 0 then none
        else some (.word (a.stage 0).width.log2,m b)) := rfl
  simp only [ite_eq_right nz] at eq
  exact Code.hop 2 (m := fun b => (m b).write 26 (.word (a.stage 0).width.log2))
    eq (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def product (a : Inputs X) := (a.stage 0).samples * a.targets.len

def result (a : Inputs X) (x : Cell X) (h : H) : Site X H :=
  ⟨31,(29,.word a.answers.len)::(33,x)::a.header,h⟩

theorem compute :
    (program srv).leads (a.before 27 h)
      (result a (if product a < 2^64 then .present (.word (product a)) else .absent) h) := by
  exact Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem guard_mul : (program srv).guard (a.before 27 h) (product a < 2^64) (a.test 34 h) := by
  have l := compute srv a h
  constructor
  · intro small
    rw [ite_eq_left small] at l
    exact l.trans (Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))
  intro big
  rw [ite_eq_right big] at l
  exact l.reject (Code.absent 7 (out := h) (fun _ => rfl))

theorem headers (nz : (a.stage 0).width ≠ 0) (pos : a.targets.len ≠ 0)
    (le : a.links < 2^64) (fit : product a < 2^64) :
    (program srv).guard (a.entry h)
      (a.point.len = (a.stage 0).width.log2 ∧ a.answers.len = product a ∧
        a.base.len = a.groups.len ∧ a.size = a.links ∧ a.roots.len = a.links ∧
        a.last.len = (a.stage a.links).width) (a.before 61 h) := by
  have wrap : ((a.links + 1 + 2^64 - 1)%2^64) = a.links := by
    rw [show a.links + 1 + 2^64 - 1 = a.links + 2^64 by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt le]
  refine (((setup srv a h).trans ((width srv a h pos).trans (head_width srv a h nz))).guard
    ((point_check srv a h).trans (((guard_mul srv a h).1 fit).guard
      ((answer_check srv a h).trans ((group_check srv a h).trans
        ((round_check srv a h).trans ((root_check srv a h).trans (last_check srv a h)))))))).change ?_
  rw [wrap]
  rfl

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
