module
public import FormalProof4FHE.HasteBoots.HayateJointGuard

@[expose] public section
/-! Argument slots and stage borrows in Code::verify. The verifier
has at least one stage and the directory determines its target width. -/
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

structure Inputs (X : Type) where
  links : Nat
  stage : Nat → Layer X
  tag : Cell X
  seed : Cell X
  groups : Slice X
  point : Slice X
  targets : Slice X
  answers : Slice X
  base : Slice X
  roots : Slice X
  size : Nat
  round : Nat → Round X
  last : Slice X

namespace Inputs

variable (a : Inputs X)

def layers : Cell X := .vector (a.links+1) (fun i => (a.stage i).cell)

def params : Cell X := .data 0 fun
  | 0 => .pair a.layers a.tag
  | _ => .empty

def claim : Cell X := .data 0 fun
  | 0 => a.seed
  | 1 => a.groups.cell
  | 2 => a.point.cell
  | 3 => a.targets.cell
  | _ => .empty

def proof : Cell X := .data 0 fun
  | 0 => a.answers.cell
  | 1 => a.base.cell
  | 2 => a.roots.cell
  | 3 => .vector a.size (fun i => (a.round i).cell)
  | 4 => a.last.cell
  | _ => .empty

def args : Live X := [(1,a.params),(2,a.claim),(3,a.proof)]

def entry (h : H) : Site X H := ⟨0,a.args,h⟩

def header : Live X :=
  (4,a.layers)::(5,(a.stage 0).cell)::(8,(a.stage a.links).cell)::
    (18,.word a.targets.len)::a.args

def before (pc : Nat) (h : H) : Site X H := ⟨pc,a.header,h⟩

end Inputs

variable (srv : Service X H) (a : Inputs X) (h : H)

theorem setup : (program srv).leads (a.entry h) (a.before 13 h) := by
  exact Code.path 6 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem width (pos : a.targets.len ≠ 0) :
    (program srv).leads (a.before 13 h) (a.before 17 h) := by
  have fork (b : Bank X) :
      (program srv).run (a.before 13 h) b 1 =
        .atBlock (if decide (a.targets.len = 0) then 16 else 17)
          ((program srv).atSite (a.before 13 h) b 1) := rfl
  simp only [decide_eq_true_eq,ite_eq_right pos] at fork
  exact Code.path 1 fork (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
