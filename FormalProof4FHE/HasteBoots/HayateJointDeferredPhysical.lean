module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredPlain

@[expose] public section
/-! Feed the actual four-dimensional physical field to
physical_rows along with the layout, logical width and low dimension.
A failed physical-to-logical check cannot return Ok. -/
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

def low (logical lift : Nat) := (logical + 2^64 - lift) % 2^64

theorem low_eq (logical lift : Nat) (size : logical < 2^64) (fit : lift ≤ logical) :
    low logical lift = logical - lift := by
  rw [low,show logical+2^64-lift = logical-lift+2^64 by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : logical-lift < 2^64)]

def liftState (u : Ready X) (t : Cell X) (layouts : Slice X) (n : Nat) :=
  (100,layouts.cell)::(101,.word (low u.a.logical n))::u.live t

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)

variable (layouts : Slice X) (n : Nat) (physical : Slice X) (gamma rho : Cell X)


theorem physical_rows {f : Nat → Cell X} (lift : u.a.inner = lifted n f)
    (present : u.b.layouts = .present layouts.cell) :
    reads srv ⟨45,u.live t,h⟩ 19 [u.a.stages.cell,layouts.cell,u.a.physical.cell,.word u.a.width,
      .word (low u.a.logical n),.word n,u.b.queries.cell,u.b.values.cell] 69
      (fun x => (106,x)::liftState u t layouts n) := by
  rw [← u.restore _ _ lift present]
  exact reading 6 67 106 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem physical_err {g : Nat → Cell X} :
    fails (program srv) ⟨69,(106,.data 1 g)::liftState u t layouts n,h⟩ :=
  err srv h _ _ 14 (fun _ => ⟨_,rfl⟩)

theorem lifted_rows :
    (program srv).leads ⟨69,(106,ok physical.cell)::liftState u t layouts n,h⟩
      ⟨77,(104,physical.cell)::liftState u t layouts n,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
