module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalWords

@[expose] public section
/-! Package the lookup tree and terminal evidence independently of the early and late products. -/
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
variable {d g j n : ℕ}

structure Verified (reg : HayateRegistry.Registry r d g j n) (z : HayateGkr.Output j n)
    (op : Opening r) (a : Setup) (w : World) : Prop where
  tree : z.tree.ok
  terminal : ∀ (valid : NativeBatch.Valid op.request.stages op.proof) dims,
    ∃ read : Circuit.Lookup reg (registered op valid) z.tree.point,
      Addresses (address ((op.ctx a w).arrangement dims)) read ∧ reg.data.terminal read.values z

theorem Verified.equations {reg : HayateRegistry.Registry r d g j n}
    {z : HayateGkr.Output j n} (h : Verified reg z o a w)
    (valid : NativeBatch.Valid o.request.stages o.proof) (dims : (o.ctx a w).Dimensions) :
    let ent := registered o valid
    let plan := (o.ctx a w).arrangement dims
    ∃ read : Circuit.Lookup reg ent z.tree.point,
      (∀ i, address plan (ent.2.addr (read.pull i).slot) = address plan (reg.addr i)) ∧
      reg.data.terminal read.values z := h.terminal valid dims

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
