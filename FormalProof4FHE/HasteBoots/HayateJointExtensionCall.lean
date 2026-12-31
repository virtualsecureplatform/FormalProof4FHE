module
public import FormalProof4FHE.HasteBoots.HayateJointGroupCall
public import FormalProof4FHE.HasteBoots.HayateJointOperand

@[expose] public section
/-! Stage i+1 authenticates opening i against root i. Both
indices use release-mode wrapping subtraction. The answer slice and
the opening passed to values belong to the same round. -/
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

def later (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X) (ids : X) : Live X :=
  (197,(a.round i).cell)::w.inspecting a (i+1) z child ids

def fetched (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X)
    (ids root : X) : Live X :=
  (206,.custom root)::(196,(a.round i).cell)::(202,(a.round i).opening)::
    (203,(a.stage (i+1)).cell)::w.inspecting a (i+1) z child ids

def observed (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X)
    (ids : X) (v : Cell X) : Live X :=
  (201,v)::(196,(a.round i).cell)::w.inspecting a (i+1) z child ids

def returned (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X)
    (ids : X) (v : Cell X) : Live X :=
  (217,v)::(214,(a.round i).answers.cell)::w.inspecting a (i+1) z child ids

end Work

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (w : Work X) (i : Nat)
variable (z child : Cell X) (ids : X)
variable (root : X)

theorem sub_one (fit : i < 2^64) : (i+1+2^64-1)%2^64 = i := by
  rw [show i+1+2^64-1 = i+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt fit]

theorem later_round (fit : i < 2^64) (lt : i < a.size) :
    (program srv).leads ⟨131,w.sampled a (i+1) z child (.custom ids),h⟩
      ⟨141,w.later a i z child ids,h⟩ := by
  let s : Site X H := ⟨131,w.sampled a (i+1) z child (.custom ids),h⟩
  let m := fun b => (program srv).before s b 1 136
  have fetched (b : Bank X) :
      Code.direct (program srv).vm.globals (m b) ((program srv).exit 136) =
        some (141,197,181,[.vector a.size (fun j => (a.round j).cell),.word ((i+1+2^64-1)%2^64)]) := rfl
  have step (b : Bank X) : (program srv).run s b (1+1) =
      .atBlock 141 ((m b).write 197 (a.round i).cell) := by
    have e := fetched b
    rw [sub_one i fit] at e
    apply Code.call 1 136 rfl e
    change (if i < a.size then some ((a.round i).cell,m b) else none) = _
    rw [ite_eq_left lt]
  exact Code.hop 2 (m := fun b => (m b).write 197 (a.round i).cell)
    step (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem later_root (fit : i < 2^64) (lt : i < a.roots.len) (eq : a.roots.get i = .custom root) :
    (program srv).leads ⟨141,w.later a i z child ids,h⟩
      ⟨144,w.fetched a i z child ids root,h⟩ := by
  let s : Site X H := ⟨141,w.later a i z child ids,h⟩
  let m := fun b => (program srv).before s b 0 141
  have fetched (b : Bank X) :
      Code.direct (program srv).vm.globals (m b) ((program srv).exit 141) =
        some (144,206,177,[a.roots.cell,.word ((i+1+2^64-1)%2^64)]) := rfl
  have step (b : Bank X) : (program srv).run s b (0+1) =
      .atBlock 144 ((m b).write 206 (.custom root)) := by
    have e := fetched b
    rw [sub_one i fit] at e
    apply Code.call 0 141 rfl e
    change (if i < a.roots.len then some (a.roots.get i,m b) else none) = _
    rw [ite_eq_left lt,eq]
  exact Code.hop 1 (m := fun b => (m b).write 206 (.custom root))
    step (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem authenticate :
    reads srv ⟨144,w.fetched a i z child ids root,h⟩ 186
      [(a.round i).opening,(a.stage (i+1)).cell,.custom root,.custom ids,.flag false]
      150 (w.observed a i z child ids) :=
  reading 1 147 201 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem wrong_root :
    (program srv).rejects ⟨150,w.observed a i z child ids (.flag false),h⟩ :=
  Code.absent 15 (out := h) (fun _ => rfl)

theorem opening :
    reads srv ⟨150,w.observed a i z child ids (.flag true),h⟩ 189
      [(a.round i).opening,.custom ids,.custom w.mix,.flag false] 165 (w.returned a i z child ids) :=
  reading 3 162 217 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem short_opening :
    (program srv).rejects ⟨165,w.returned a i z child ids .absent,h⟩ :=
  Code.absent 19 (out := h) (fun _ => rfl)

theorem observed (obs : Cell X) :
    (program srv).leads ⟨165,w.returned a i z child ids (.present obs),h⟩
      ⟨187,w.assembling a (i+1) z child ids (a.round i).answers obs,h⟩ :=
  Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
