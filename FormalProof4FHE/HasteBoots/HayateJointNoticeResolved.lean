module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeJournal
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExecuted

@[expose] public section
/-! Derive physical row bounds from the selected PBS profile and connect the submitted bytes to the two forwarding methods and nested verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayateLocations (Version)
open Joint.ByteOracle.Xof.Deferred (Request)
open Headers.Session (geometry)
open InputIndexedOracle (World)
open Wire (Bytes)
variable {v : Version} {rotate : Bool} {s : Spec (Vectors.index rotate) k goal} {w : World}

theorem RoleReader.heights {r : ℕ} (req : Request r) (shape : geometry v k rotate req)
    (cap : req.plan.layout.cap = if rotate then 8 else 1) :
    ∀ i, 0 < req.plan.layout.rows i ∧ req.plan.layout.rows i ≤ req.plan.layout.cap := by
  intro i
  cases rotate
  · change HayateGeometry.Switching k req.plan at shape
    rw [req.plan.layout.single shape.mode,cap]
    decide
  change HayateGeometry.Rotation v k req.plan at shape
  rw [shape.rows,cap,HayateGeometry.height]
  split <;> decide

namespace Execution
variable (e : Execution s a w)

def nested (bs : Bytes) :=
  Vectors.parse bs = some e.proof ∧ Caller.Raw.executed e.ctx e.result e.parent e.child

theorem nested_accepts (bs : Bytes) (shape : geometry v k rotate e.request)
    (cap : e.request.plan.layout.cap = if rotate then 8 else 1) (run : e.nested bs) :
    e.accepts bs :=
  ⟨run.1,e.ctx.executed_accepts (RoleReader.heights _ shape cap)
    ((Caller.Raw.executed_iff e.ctx ..).mp run.2)⟩

theorem nested_iff (bs : Bytes) (small : k ≤ 1024) (shape : geometry v k rotate e.request)
    (cap : e.request.plan.layout.cap = if rotate then 8 else 1)
    (explicit : e.request.plan.layout.lift = true → e.request.stages.explicit = true) :
    e.nested bs ↔ e.accepts bs := by
  have profile : e.ctx.InputMode := by
    refine ⟨explicit,fun mode => ?_⟩
    have off : rotate = false := (RoleReader.shape small shape cap).1.symm.trans mode
    rw [cap,off]
    rfl
  exact and_congr_right (fun _ =>
    (Caller.Raw.executed_iff e.ctx ..).trans
      (e.ctx.executed_iff profile (RoleReader.heights _ shape cap) ..))

end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
