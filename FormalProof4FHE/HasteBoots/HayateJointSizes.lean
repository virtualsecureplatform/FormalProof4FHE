module
public import FormalProof4FHE.HasteBoots.HayateJointLoad

@[expose] public section
/-! Exhaust the mismatched-length paths through the actual
Option::None return. Rust's wrapping stage subtraction is explicit. -/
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

def Inputs.test (a : Inputs X) (pc : Nat) (h : H) : Site X H :=
  match pc with
  | 24 => ⟨24,(23,.word a.point.len)::(26,.word (a.stage 0).width.log2)::a.header,h⟩
  | 34 => ⟨34,(29,.word a.answers.len)::
      (32,.data 0 (fun i => if i = 0 then .word ((a.stage 0).samples * a.targets.len) else .empty))::
        a.header,h⟩
  | _ => a.before pc h

theorem point_check :
    (program srv).guard (a.test 24 h) (a.point.len = (a.stage 0).width.log2) (a.before 27 h) := by
  exact Code.comparison (bad := 26) 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

theorem answer_check :
    (program srv).guard (a.test 34 h) (a.answers.len = (a.stage 0).samples * a.targets.len) (a.before 37 h) := by
  exact Code.comparison (bad := 36) 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

theorem group_check :
    (program srv).guard (a.test 37 h) (a.base.len = a.groups.len) (a.before 45 h) := by
  exact Code.comparison (bad := 44) 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

theorem round_check :
    (program srv).guard (a.test 45 h) (a.size = ((a.links+1+2^64-1)%2^64)) (a.before 51 h) := by
  exact Code.comparison (bad := 50) 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

theorem root_check :
    (program srv).guard (a.test 51 h) (a.roots.len = ((a.links+1+2^64-1)%2^64)) (a.before 57 h) := by
  exact Code.comparison (bad := 56) 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

theorem last_check :
    (program srv).guard (a.test 57 h) (a.last.len = (a.stage a.links).width) (a.before 61 h) := by
  exact Code.comparison (bad := 60) 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    (fun _ _ _ => Code.returns_none (c := program srv) 5 rfl)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
