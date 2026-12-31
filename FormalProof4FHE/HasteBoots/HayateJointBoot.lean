module
public import FormalProof4FHE.HasteBoots.HayateJointSites

@[expose] public section
/-! The transcript, first points, answer binding, joint draw,
initial value and equality residual. The loop starts with the same
borrowed vectors and one live enumerate iterator. -/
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

structure Work (X : Type) where
  tape : Cell X
  pts : Cell X
  mix : X
  value : Cell X
  residual : Cell X

def Inputs.item (a : Inputs X) (i : Nat) := Cell.pair (.word i) (a.stage i).cell

def Inputs.atLoop (a : Inputs X) (i : Nat) : Live X :=
  [(117,.iter (a.links+1) a.item i),(4,a.layers),(2,a.claim),(3,a.proof)]

def Work.locals (w : Work X) (a : Inputs X) (i : Nat) : Live X :=
  (88,w.tape)::(91,w.pts)::(100,.custom w.mix)::(103,w.value)::(109,w.residual)::
    (374,.flag true)::(375,.flag true)::a.atLoop i

def Work.loop (w : Work X) (a : Inputs X) (i : Nat) (h : H) : Site X H :=
  ⟨109,w.locals a i,h⟩

def Inputs.boot (a : Inputs X) (t : Cell X) : Live X :=
  (88,t)::a.header

def Inputs.points (a : Inputs X) (t z : Cell X) : Live X :=
  (91,z)::(375,.flag true)::a.boot t

def Inputs.mix (a : Inputs X) (t z x : Cell X) : Live X :=
  (100,x)::a.points t z

def Inputs.value (a : Inputs X) (t z x v : Cell X) : Live X :=
  (103,v)::a.mix t z x

def Inputs.initial (a : Inputs X) (t z x v r : Cell X) : Live X :=
  (109,r)::a.value t z x v

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (t z v r : Cell X) (mix : X)

theorem transcript :
    reads srv (a.before 73 h) 167 [a.params,a.claim] 76 a.boot :=
  reading 0 73 88 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem points :
    writes srv ⟨76,a.boot t,h⟩ 168 t [(a.stage 0).cell] 80 (fun x y => a.points y x) :=
  writing 0 76 91 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem answers :
    writes srv ⟨80,a.points t z,h⟩ 169 t [.word 6,a.answers.cell] 90
      (fun _ y => a.points y z) :=
  writing 1 84 94 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem draw :
    writes srv ⟨90,a.points t z,h⟩ 170 t [.word 7,.word a.targets.len] 94
      (fun x y => a.mix y z x) :=
  writing 0 90 100 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem value :
    reads srv ⟨94,a.mix t z (.custom mix),h⟩ 171 [.custom mix,a.targets.cell] 100
      (a.value t z (.custom mix)) :=
  reading 1 98 103 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem residual :
    reads srv ⟨100,a.value t z (.custom mix) v,h⟩ 172 [a.point.cell] 101
      (a.initial t z (.custom mix) v) :=
  reading 0 100 109 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem launch :
    (program srv).leads ⟨101,a.initial t z (.custom mix) v r,h⟩
      (Work.loop ⟨t,z,mix,v,r⟩ a 0 h) :=
  Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
