module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalEntry

@[expose] public section
/-! Lift the row construction to the exact requests and arrangements used on both accepted Rust calls. -/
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

theorem rotation_registered {op : Opening (HayateLocations.count v k)}
    (tab : Documents.Tables v k e) (z : HayateCubic.Point (20+e+1))
    (sent : Documents.Delivered obj true h a w op start regs xs)
    (form : Broadcast (question op true k) ((roundOuter e).point (List.ofFn z)))
    (valid : NativeBatch.Valid op.request.stages op.proof) (dims : (op.ctx a w).Dimensions) :
    ∃ read : Circuit.Lookup tab.rotationRows (registered op valid) z,
      Addresses (address ((op.ctx a w).arrangement dims)) read ∧
      ∀ (i : Fin 18) (g : Fin k), row (response op v true k g.val i.val) 0 =
        contribution (HayateLookupRoutes.main v k) (roundOuter e) 18
          (List.ofFn z) (scalars read) i g.val := by
  obtain ⟨s,pos,ord,query,plain⟩ := selected sent.profile.schedule
  have shape : HayateGeometry.Rotation v k op.request.plan := sent.profile.shape
  have check := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode check]
  obtain ⟨read,located,values⟩ := main_pull tab z (sent.coherent dims) check
    shape (sent.profile.slots rfl) ord query plain form
  refine ⟨read,located,?_⟩
  intro i g
  rw [←parent_eq (o := op) pos]
  exact values i g


theorem switch_registered {op : Opening (keyCount k)}
    (tab : Documents.Tables v k e) (z : HayateCubic.Point (10+e+1))
    (sent : Documents.Delivered obj false h a w op start regs xs)
    (form : Broadcast (question op false k) ((HayateStack.switching e).point (List.ofFn z)))
    (valid : NativeBatch.Valid op.request.stages op.proof) (dims : (op.ctx a w).Dimensions) :
    ∃ read : Circuit.Lookup tab.switchingRows (registered op valid) z,
      Addresses (address ((op.ctx a w).arrangement dims)) read ∧
      ∀ (i : Fin 25) (g : Fin k), row (response op v false k g.val i.val) 0 =
        contribution (HayateLookupRoutes.key v k) (HayateStack.switching e) 11
          (List.ofFn z) (scalars read) i g.val := by
  obtain ⟨s,pos,ord,query,plain⟩ := selected sent.profile.schedule
  have shape : HayateGeometry.Switching k op.request.plan := sent.profile.shape
  have check := valid_as (o := op) valid shape.mode
  rw [entry_eq (o := op) valid shape.mode check]
  obtain ⟨read,located,values⟩ := key_pull tab z (sent.coherent dims) check
    shape ord query plain form
  refine ⟨read,located,?_⟩
  intro i g
  rw [←parent_eq (o := op) pos]
  exact values i g

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
