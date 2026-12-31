module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeResolved
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGroupCall

@[expose] public section
/-! Read the exact directory of each submitted proof through deferred_witness_group in direct mode. The other modes have no delayed segment. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign
open HayateLocations (Version)
open InputIndexedOracle (World)
open HayateParentBytes (direct)
open Circuit Circuit.Replay

namespace Notice.Execution

variable {v : Version} {k : ℕ} {rotate : Bool} {goal : Circuit.Statement k → Prop}
    {s : Spec (Vectors.index rotate) k goal} {a : Setup} {w : World}
    (e : Execution s a w) (h : Headers.Session v k)

def grouped :=
  if rotate then
    HayateParentRoots.rotation h.x h.rotationTail = List.ofFn e.request.plan.layout.commit ∧
      (direct v k → Caller.Raw.Group.accepts HayateDelayed.rotation 2 e.ctx)
  else
    HayateParentRoots.switching h.y h.switchingTail = List.ofFn e.request.plan.layout.commit ∧
      (direct v k → Caller.Raw.Group.accepts HayateDelayed.switching 12 e.ctx)

theorem grouped_iff : e.grouped h ↔ h.ordered rotate e.request e.proof := by
  simp only [grouped,Headers.Session.ordered,Caller.Raw.Group.adapter_iff]
  rfl

end Notice.Execution

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
