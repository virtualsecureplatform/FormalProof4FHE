module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredLabels

@[expose] public section
/-! Plain BatchFold draws gamma and rho on the child.
The support and initial sum produced by the plain statement
enter the same point-verification block as lifted openings. -/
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

structure Statement (X : Type) where
  gamma : Cell X
  support : Slice X
  sum : Cell X
  low : Nat

def pointState (u : Ready X) (q : Statement X) (t : Cell X) : Live X :=
  (169,.ptr 12)::(171,q.sum)::(173,u.a.rounds.cell)::(61,q.gamma)::(62,q.support.cell)::
    (64,.word q.low)::u.live t

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)


variable (gamma rho : Cell X)

theorem plain_gamma :
    writes srv ⟨61,u.live t,h⟩ 16 t [u.a.stages.cell] 64
      (fun g y => (75,g)::u.live y) :=
  writing 0 61 75 12 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem plain_rho :
    writes srv ⟨64,(75,gamma)::u.live t,h⟩ 18 t [label plainLabel] 66
      (fun r y => (79,r)::(75,gamma)::u.live y) := by
  refine writing 0 64 79 12 ?_ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  rw [← check_plain srv ⟨64,(75,gamma)::u.live t,h⟩ b]
  rfl

theorem plain_statement :
    reads srv ⟨66,(79,rho)::(75,gamma)::u.live t,h⟩ 20
      [u.a.stages.cell,u.b.values.cell,gamma,rho,.word u.a.width] 70
      (fun x => (86,x)::(75,gamma)::u.live t) :=
  reading 1 68 86 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem plain_enter (support : Slice X) (sum : Cell X) :
    (program srv).leads ⟨70,(86,.pair support.cell sum)::(75,gamma)::u.live t,h⟩
      ⟨76,pointState u ⟨gamma,support,sum,u.a.logical⟩ t,h⟩ :=
  Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
