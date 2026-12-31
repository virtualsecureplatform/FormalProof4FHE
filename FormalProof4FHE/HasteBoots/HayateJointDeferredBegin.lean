module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredInput

@[expose] public section
/-! The deferred entry borrows the supplied parent. On a
successful begin the child is a separate local and the result's table
counts feed the checked iterator before the dimension tests. -/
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


namespace Deferred

variable (srv : Service X H) (a : Job X) (h : H) (p t : Cell X)
    (u : Initial X) (d : Nat)


theorem begin_call :
    writes srv (a.entry p h) 1 p [a.params,a.roots.cell,a.stages.cell,a.supplied] 2
      (fun x y => (15,x)::a.main y) :=
  writing 0 0 15 320 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem err (pc : Nat) (keep : Live X) (n : Nat)
    (out : ∀ b, ∃ g, (program srv).run ⟨pc,keep,h⟩ b n =
      .returned (.data 1 g) h) : fails (program srv) ⟨pc,keep,h⟩ := by
  intro target bank
  obtain ⟨g,e⟩ := out bank
  unfold Code.run at e
  unfold Code.attempts
  rw [Machine.advance _ n,e,Machine.returned_iff]
  simp [Cell.absent]

theorem begin_err {g : Nat → Cell X} :
    fails (program srv) ⟨2,(15,.data 1 g)::a.main p,h⟩ :=
  err srv h _ _ 5 (fun _ => ⟨_,rfl⟩)

theorem prepared :
    (program srv).leads ⟨2,(15,ok (u.b.cell t))::u.a.main u.parent,h⟩
      ⟨8,u.prepared t,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem whir :
    reads srv ⟨8,u.prepared t,h⟩ 4 [u.a.geometry] 12
      (fun x => (27,x)::(25,u.a.geometry)::u.prepared t) :=
  reading 0 8 27 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def shapeAt (d : Nat) (other : Nat → Cell X) : Cell X :=
  .data 0 fun i => if i = 0 then .word d else other i

theorem summed (other : Nat → Cell X) :
    (program srv).leads ⟨12,(27,shapeAt d other)::(25,u.a.geometry)::u.prepared t,h⟩
      ⟨22,u.testing t d,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
