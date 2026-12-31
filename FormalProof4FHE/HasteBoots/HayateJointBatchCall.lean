module
public import FormalProof4FHE.HasteBoots.HayateJointExtensionCall
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameBatch

@[expose] public section
/-! In a nonterminal stage the verifier binds the entire
claim vector, draws batching coefficients and updates the residual.
The new sum replaces the running value. -/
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

def Work.batch (w : Work X) (a : Inputs X) (i : Nat) (z : Cell X) (q : Bundle X) : Live X :=
  (297,(a.stage (i+1)).cell)::w.claims a i z (.present (a.stage (i+1)).cell) q.cell

def Work.sum (w : Work X) (a : Inputs X) (i : Nat) (z : Cell X)
    (q : Bundle X) (x : Cell X) : Live X :=
  (307,x)::w.batch a i z q

def live (p : Pending X) (a : Inputs X) (i : Nat) : Live X :=
  (88,p.tape)::(130,p.points)::(103,p.value)::(109,p.residual)::(122,.word i)::
    (297,(a.stage (i+1)).cell)::(374,.flag true)::a.atLoop (i+1)

variable (srv : Service X H) (a : Inputs X) (h : H)
variable (w : Work X) (i : Nat)
variable (z : Cell X) (q : Bundle X) (v : Cell X) (coef : X)

theorem values :
    writes srv ⟨193,w.claims a i z (.present (a.stage (i+1)).cell) q.cell,h⟩
      169 w.tape [.word 9,q.values.cell] 201 (fun _ y => (w.setTape y).batch a i z q) :=
  writing 2 198 299 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem batch :
    writes srv ⟨201,w.batch a i z q,h⟩ 193 w.tape [q.cell] 204
      (fun x y => (w.setTape y).sum a i z q x) :=
  writing 0 201 307 88 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem update :
    writes srv ⟨204,w.sum a i z q (.pair v (.custom coef)),h⟩ 194 w.residual
      [q.cell,(a.stage i).cell.field 0,.custom coef] 211
      (fun _ r => live ⟨w.tape,z,v,r⟩ a i) :=
  writing 1 208 312 109 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def polys (a : Inputs X) (i : Nat) := (a.round i).polys

def iter (v : Slice X) (j : Nat) : Cell X := .iter v.len v.get j

def foldState (p : Pending X) (a : Inputs X) (i : Nat) (g : Slice X) : Live X :=
  (322,g.cell)::live p a i

def each (p : Pending X) (a : Inputs X) (i j : Nat) (g : Slice X) : Live X :=
  (328,iter (polys a i) j)::foldState p a i g

def zero : Slice X := ⟨0,fun _ => .empty⟩

theorem start_polys (p : Pending X) (lt : i < a.size) :
    (program srv).leads ⟨211,live p a i,h⟩ ⟨224,each p a i 0 zero,h⟩ := by
  let s : Site X H := ⟨211,live p a i,h⟩
  let m := fun b => (program srv).before s b 1 213
  have call (b : Bank X) : (program srv).run s b 2 = resume 217 325
      (if i < a.size then some ((a.round i).cell,m b) else none) := rfl
  simp only [ite_eq_left lt] at call
  let after : Site X H := ⟨217,(325,(a.round i).cell)::foldState p a i zero,h⟩
  have get : (program srv).leads s after :=
    Code.hop 2 (m := fun b => (m b).write 325 (a.round i).cell)
      call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact get.trans (Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩))

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
