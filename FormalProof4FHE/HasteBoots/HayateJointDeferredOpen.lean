module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredWeights

@[expose] public section
/-! Dispatch on layout presence. The lifted branch invokes
the map and mutable slicing closure over the verified counts. -/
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

variable (z support : Slice X) (sum : Cell X) (weights : Slice X)

theorem plain_weights (plain : u.b.layouts = .absent) :
    (program srv).leads ⟨99,weighted u t z support sum weights,h⟩
      ⟨109,weighted u t z support sum weights,h⟩ := by
  rw [← u.restore _ _ rfl plain]
  exact Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem lift_weights {g : Nat → Cell X} (lift : u.b.layouts = .data 1 g) :
    (program srv).leads ⟨99,weighted u t z support sum weights,h⟩
      ⟨108,weighted u t z support sum weights,h⟩ := by
  rw [← u.restore _ _ rfl lift]
  exact Code.path 2 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def Ready.splitOp (u : Ready X) := opened u.a.proof u.b.counts.len u.b.counts.get

theorem map_targets :
    sends (program srv) ⟨108,weighted u t z support sum weights,h⟩ u.splitOp
      (fun out => ⟨117,(201,out.1)::(199,.word out.2)::weighted u t z support sum weights,h⟩) := by
  let s : Site X H := ⟨108,weighted u t z support sum weights,h⟩
  let m := fun b => (program srv).before s b 2 114
  have call (b : Bank X) : (program srv).run s b 3 =
      resume 117 201 (u.splitOp.map fun r => (r.1,(m b).write 199 (.word r.2))) := rfl
  constructor
  · rintro ⟨out,stop⟩ pass
    simp only [pass,Option.map_some] at call
    exact Code.hop 3 (m := fun b => ((m b).write 199 (.word stop)).write 201 out) call (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro bad
  simp only [bad,Option.map_none] at call
  exact unavailable 3 call

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
