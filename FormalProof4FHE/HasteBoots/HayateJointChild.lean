module
public import FormalProof4FHE.HasteBoots.HayateJointEnumerate

@[expose] public section
/-! Use the current root and extension for a child commitment.
In the last iteration the final table occupies their position in the
transcript. Both arms rejoin at the current stage's index draw. -/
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

def look (w : Work X) (a : Inputs X) (i : Nat) : Live X :=
  (132,(a.stage (i+1)).cell)::w.child a i

def rootAt (w : Work X) (a : Inputs X) (i : Nat) (x : Cell X) : Live X :=
  (138,x)::(134,.ptr 88)::w.look a i

def borrowed (w : Work X) (a : Inputs X) (i : Nat) (x : Cell X) : Live X :=
  (136,x)::(134,.ptr 88)::w.look a i

def waiting (w : Work X) (a : Inputs X) (i : Nat) (z : Cell X) : Live X :=
  (141,z)::w.child a i

def opened (w : Work X) (a : Inputs X) (i : Nat) (z : Cell X) : Live X :=
  (130,z)::w.child a i

def ready (w : Work X) (a : Inputs X) (i : Nat) (z child : Cell X) : Live X :=
  (130,z)::w.selected a i child

def sampled (w : Work X) (a : Inputs X) (i : Nat) (z child ids : Cell X) : Live X :=
  (159,ids)::w.ready a i z child

end Work

def vacant : Cell X := .vector 0 (fun _ => .empty)

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (w : Work X) (i : Nat)
variable (root : X) (z child : Cell X) (ids : X)

theorem root_load (size : i < a.roots.len) (eq : a.roots.get i = .custom root) :
    (program srv).leads ⟨118,w.child a i,h⟩ ⟨120,w.rootAt a i (.custom root),h⟩ := by
  let s : Site X H := ⟨118,w.child a i,h⟩
  let m := fun b => (program srv).before s b 0 118
  have get (b : Bank X) : (program srv).run s b 1 = resume 120 138
      (if i < a.roots.len then some (a.roots.get i,m b) else none) := rfl
  rw [← eq]
  simp only [ite_eq_left size] at get
  exact Code.hop 1 (m := fun b => (m b).write 138 (a.roots.get i))
    get (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem borrow_root :
    reads srv ⟨120,w.rootAt a i (.custom root),h⟩ 178 [.custom root] 122 (w.borrowed a i) :=
  reading 0 120 136 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem bind_root :
    writes srv ⟨122,w.borrowed a i (.custom root),h⟩ 179 w.tape [.word 8,.custom root] 124
      (fun _ y => (w.setTape y).look a i) :=
  writing 0 122 133 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem next_points :
    writes srv ⟨124,w.look a i,h⟩ 168 w.tape [(a.stage (i+1)).cell] 126
      (fun x y => (w.setTape y).waiting a i x) :=
  writing 0 124 141 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def answerAt (a : Inputs X) (i : Nat) (w : Work X) (z : Cell X) : Live X :=
  (150,(a.round i).cell)::(145,.ptr 88)::w.waiting a i z

theorem extension_load (size : i < a.size) :
    (program srv).leads ⟨126,w.waiting a i z,h⟩ ⟨129,answerAt a i w z,h⟩ := by
  let s : Site X H := ⟨126,w.waiting a i z,h⟩
  let m := fun b => (program srv).before s b 0 126
  have get (b : Bank X) : (program srv).run s b 1 = resume 129 150
      (if i < a.size then some ((a.round i).cell,m b) else none) := rfl
  simp only [ite_eq_left size] at get
  exact Code.hop 1 (m := fun b => (m b).write 150 (a.round i).cell)
    get (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem child_answers :
    writes srv ⟨129,answerAt a i w z,h⟩ 169 w.tape [.word 6,(a.round i).answers.cell] 137
      (fun _ y => (w.setTape y).waiting a i z) :=
  writing 1 133 144 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem enter_child :
    (program srv).leads ⟨137,w.waiting a i z,h⟩ ⟨127,w.opened a i z,h⟩ :=
  Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem final_table :
    writes srv ⟨119,w.finalStage a i,h⟩ 169 w.tape [.word 12,a.last.cell] 123
      (fun _ y => (w.setTape y).finalStage a i) :=
  writing 1 121 153 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem enter_last :
    (program srv).leads ⟨123,w.finalStage a i,h⟩ ⟨127,w.ready a i vacant .absent,h⟩ :=
  Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem pick :
    writes srv ⟨127,w.ready a i z child,h⟩ 182 w.tape [(a.stage i).cell] 131
      (fun x y => (w.setTape y).sampled a i z child x) :=
  writing 0 127 159 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
