module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredPhysical

@[expose] public section
/-! The lifted gamma and statement consume the validated
physical rows. Rho is drawn on the resulting child transcript. -/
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

def validated (u : Ready X) (t : Cell X) (layouts : Slice X) (n : Nat) (physical : Slice X) :=
  (104,physical.cell)::liftState u t layouts n

variable (srv : Service X H) (u : Ready X) (h : H) (t : Cell X)

variable (layouts : Slice X) (n : Nat) (physical : Slice X) (gamma rho : Cell X)


theorem lift_gamma :
    writes srv ⟨77,validated u t layouts n physical,h⟩ 25 t
      [u.a.stages.cell,.flag u.b.explicit,layouts.cell,physical.cell] 91
      (fun g y => (130,g)::validated u y layouts n physical) :=
  writing 2 88 130 12 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem lift_rho :
    writes srv ⟨91,(130,gamma)::validated u t layouts n physical,h⟩ 18 t [label liftLabel] 93
      (fun r y => (142,r)::(130,gamma)::validated u y layouts n physical) := by
  refine writing 0 91 142 12 ?_ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  rw [← check_lift srv ⟨91,(130,gamma)::validated u t layouts n physical,h⟩ b]
  rfl

theorem lift_statement :
    reads srv ⟨93,(142,rho)::(130,gamma)::validated u t layouts n physical,h⟩ 28
      [u.a.stages.cell,layouts.cell,physical.cell,.word u.a.width,gamma,rho] 102
      (fun x => (149,x)::(130,gamma)::(101,.word (low u.a.logical n))::u.live t) :=
  reading 2 98 149 (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem lift_enter (support : Slice X) (sum : Cell X) :
    (program srv).leads ⟨102,(149,.pair support.cell sum)::(130,gamma)::
      (101,.word (low u.a.logical n))::u.live t,h⟩
      ⟨76,pointState u ⟨gamma,support,sum,low u.a.logical n⟩ t,h⟩ :=
  Code.path 3 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
