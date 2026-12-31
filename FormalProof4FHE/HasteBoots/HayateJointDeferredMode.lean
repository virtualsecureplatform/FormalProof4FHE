module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredResolve

@[expose] public section
/-! Only matching geometry and layout variants proceed.
Plain openings additionally require an empty physical vector. -/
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

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)


def Ready.mode (u : Ready X) (inner layouts : Cell X) : Ready X :=
  {u with a := {u.a with inner := inner}, b := {u.b with layouts := layouts}}

def liftParam (n : Nat) (rest : Nat → Cell X) : Cell X :=
  .data 0 fun i => if i = 1 then .word n else rest i

def lifted (n : Nat) (rest : Nat → Cell X) : Cell X := .present (liftParam n rest)

theorem Ready.restore (inner layouts : Cell X) (g : u.a.inner = inner) (l : u.b.layouts = layouts) :
    u.mode inner layouts = u := by
  rw [← g,← l]; rfl

theorem mismatch_plain {f g : Nat → Cell X} (plain : u.a.inner = .data 0 f)
    (present : u.b.layouts = .data 1 g) : fails (program srv) ⟨45,u.live t,h⟩ := by
  rw [← u.restore _ _ plain present]
  exact err srv h _ _ 12 (fun _ => ⟨_,rfl⟩)

theorem mismatch_lift {f g : Nat → Cell X} (lift : u.a.inner = .data 1 f)
    (absent : u.b.layouts = .data 0 g) : fails (program srv) ⟨45,u.live t,h⟩ := by
  rw [← u.restore _ _ lift absent]
  exact err srv h _ _ 12 (fun _ => ⟨_,rfl⟩)

theorem no_physical {f : Nat → Cell X} (plain : u.a.inner = .data 0 f)
    (empty : u.b.layouts = .absent) :
    guard (program srv) ⟨45,u.live t,h⟩ (u.a.physical.len = 0) ⟨61,u.live t,h⟩ := by
  rw [← u.restore _ _ plain empty]
  apply guard_false 62 4 (decide (u.a.physical.len = 0) == false) (by simp; rfl)
  · intro b
    simp only [beq_iff_eq]
    change Progress.atBlock (if decide (u.a.physical.len = 0) then 61 else 62) _ = _
    cases decide (u.a.physical.len = 0) <;> rfl
  · exact (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  · exact fun _ => rfl
  exact err srv h _ _ 10 (fun _ => ⟨_,rfl⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
