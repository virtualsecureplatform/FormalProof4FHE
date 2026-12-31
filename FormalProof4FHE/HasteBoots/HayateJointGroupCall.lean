module
public import FormalProof4FHE.HasteBoots.HayateJointChild

@[expose] public section
/-! At stage zero the release verifier authenticates a parallel zip
of physical groups and base openings before calling combine_openings.
The two closure captures are the stage and the sampled indices. -/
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

namespace Work

def inspecting (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X) (ids : X) : Live X :=
  (373,.flag true)::w.sampled a i z child (.custom ids)

def decision (w : Work X) (a : Inputs X) (z child : Cell X) (ids : X) (x : Cell X) : Live X :=
  (167,x)::w.inspecting a 0 z child ids

def measured (w : Work X) (a : Inputs X) (z child : Cell X) (ids : X) (x : Cell X) : Live X :=
  (178,x)::(175,a.answers.cell)::w.inspecting a 0 z child ids

def remaining (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X) : Live X :=
  (124,child)::(130,z)::(88,w.tape)::(109,w.residual)::(122,.word i)::
    (123,(a.stage i).cell)::(374,.flag true)::(375,.flag false)::a.atLoop (i+1)

def assembling (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X)
    (ids : X) (ans : Slice X) (obs : Cell X) : Live X :=
  (100,.custom w.mix)::(235,ans.cell)::(232,w.value)::(233,w.pts)::(159,.custom ids)::(163,obs)::
    w.remaining a i z child

def claims (w : Work X) (a : Inputs X) (i : Nat) (z child b : Cell X) : Live X :=
  (231,b)::(373,.flag false)::w.remaining a i z child

end Work

def Inputs.pairs (a : Inputs X) : Cell X :=
  .vector (min a.groups.len a.base.len) (fun i => .pair (a.groups.get i) (a.base.get i))

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (w : Work X) (i : Nat)
variable (z child : Cell X) (ids : X)

theorem first :
    (program srv).leads ⟨131,w.sampled a 0 z child (.custom ids),h⟩
      ⟨135,w.inspecting a 0 z child ids,h⟩ :=
  Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem groups :
    reads srv ⟨135,w.inspecting a 0 z child ids,h⟩ 185
      [a.pairs,(a.stage 0).cell,.custom ids] 146 (w.decision a z child ids) :=
  reading 2 143 167 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem denied :
    (program srv).rejects ⟨146,w.decision a z child ids (.flag false),h⟩ :=
  Code.absent 14 (out := h) (fun _ => rfl)

theorem combine :
    reads srv ⟨146,w.decision a z child ids (.flag true),h⟩ 188
      [a.base.cell,a.groups.cell,.custom ids,.custom w.mix] 163 (w.measured a z child ids) :=
  reading 4 159 178 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem no_values :
    (program srv).rejects ⟨163,w.measured a z child ids .absent,h⟩ :=
  Code.absent 18 (out := h) (fun _ => rfl)

theorem got_values (obs : Cell X) :
    (program srv).leads ⟨163,w.measured a z child ids (.present obs),h⟩
      ⟨187,w.assembling a 0 z child ids a.answers obs,h⟩ :=
  Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem make_claims (ans : Slice X) (obs : Cell X) :
    reads srv ⟨187,w.assembling a i z child ids ans obs,h⟩ 191
      [w.value,w.pts,ans.cell,.custom w.mix,.custom ids,obs] 193 (w.claims a i z child) :=
  reading 1 190 231 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
