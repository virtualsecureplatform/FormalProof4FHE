module
public import FormalProof4FHE.HasteBoots.HayateJointDimensions

@[expose] public section
/-! Read and mutable call sites of the joint verifier. Only
the result and the designated receiver may change besides the
instrumented cursor. -/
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

abbrev reads (srv : Service X H) (s : Site X H) (id : Nat) (args : List (Cell X))
    (k : Nat) (live : Cell X → Live X) :=
  (program srv).sends s (srv.read id args s.state) (fun p => ⟨k,live p.1,p.2⟩)

abbrev writes (srv : Service X H) (s : Site X H) (id : Nat) (r : Cell X)
    (args : List (Cell X)) (k : Nat) (live : Cell X → Cell X → Live X) :=
  (program srv).sends s (srv.modify id r args s.state)
    (fun p => ⟨k,live p.1 p.2.1,p.2.2⟩)

variable {srv : Service X H} {s : Site X H} {id k : Nat} {args : List (Cell X)}

theorem reading {live : Cell X → Live X} (n pc dest : Nat)
    (step : ∀ b, (program srv).run s b (n+1) = resume k dest
      (srv.plain id args ((program srv).before s b n pc)))
    (state : ∀ b, ((program srv).before s b n pc).state = s.state)
    (ok : ∀ b x h, Holds
      (Service.applyRead ((program srv).before s b n pc) dest x h) (live x)) :
    reads srv s id args k live := by
  constructor
  · rintro ⟨x,h⟩ eq
    refine Code.hop (n+1)
      (m := fun b => Service.applyRead ((program srv).before s b n pc) dest x h)
      (fun b => ?_) (fun b => ⟨rfl,ok b x h⟩)
    have e := step b
    rw [Service.plain,state,eq] at e
    exact e
  intro eq
  refine Code.unavailable (n+1) (fun b => ?_)
  have e := step b
  rw [Service.plain,state,eq] at e
  exact e

theorem writing {live : Cell X → Cell X → Live X} {r : Cell X} (n pc dest p : Nat)
    (step : ∀ b, (program srv).run s b (n+1) = resume k dest
      (srv.update id p args ((program srv).before s b n pc)))
    (state : ∀ b, ((program srv).before s b n pc).state = s.state)
    (recv : ∀ b, ((program srv).before s b n pc).slots p = r)
    (ok : ∀ b x y h, Holds
      (Service.applyWrite ((program srv).before s b n pc) dest p x y h) (live x y)) :
    writes srv s id r args k live := by
  constructor
  · rintro ⟨x,y,h⟩ eq
    refine Code.hop (n+1)
      (m := fun b => Service.applyWrite ((program srv).before s b n pc) dest p x y h)
      (fun b => ?_) (fun b => ⟨rfl,ok b x y h⟩)
    have e := step b
    rw [Service.update,state,recv,eq] at e
    exact e
  intro eq
  refine Code.unavailable (n+1) (fun b => ?_)
  have e := step b
  rw [Service.update,state,recv,eq] at e
  exact e

end JointVM
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
