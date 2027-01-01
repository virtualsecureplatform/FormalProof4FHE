module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalSelection

@[expose] public section
/-! Normalize the role dimension and the request entry on an accepted projected call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateLocations (Version keyCount)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateDeferredLayout (empty sub)
open HayateDeferredStages (queries ntt stages)
open HayateSourceSelection (Listed)
open HayateStageView (equal)
open HayateGateProjection (whereAt)
open HayateStack (roundOuter)
open HayateScalarQuery (Broadcast)
open Feedback (contribution)
open Circuit.Replay.Sheet (address)
open HayateRustCalls (Value)
open Notice.Headers (Session)
open HayateFlow (Cursor)
open Wire (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Physical
variable {α : Type} {r k e : ℕ} {v : Version} {b : Bool} {a : Setup} {w : World}
    {obj : Setup → Bool → Value α} {h : Session v k} {start : Cursor}
    {regs : ArgumentsAt α} {xs : List Bytes} {o : Opening r}

def registered (o : Opening r) (valid : NativeBatch.Valid o.request.stages o.proof) :
    HayateReadOpening.Entry r :=
  ⟨(NativeBatch.scenario valid).size,(NativeBatch.batch valid).req⟩

theorem entry_eq (valid : NativeBatch.Valid o.request.stages o.proof) (mode : o.request.plan.layout.lift = b)
    (check : HayateDeferredStages.Valid (o.request.stages.source o.proof) b) :
    registered o valid =
      (stages (o.request.stages.source o.proof) check).entry (HayateDeferredParser.dimension b) := by
  subst b
  rfl

theorem parent_eq {s : HayateDeferredStages.Slot (o.request.stages.source o.proof)}
    (eq : s.val = position b k) (v : Version) (g i : ℕ) :
    answer (o.request.stages.source o.proof) s (whereAt o.request.plan v b k g i) =
      response o v b k g i := by
  unfold answer HayateDeferredStages.original response
  rw [eq]
  rfl

theorem valid_as (valid : NativeBatch.Valid o.request.stages o.proof)
    (mode : o.request.plan.layout.lift = b) :
    HayateDeferredStages.Valid (o.request.stages.source o.proof) b := mode ▸ valid.layout

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
