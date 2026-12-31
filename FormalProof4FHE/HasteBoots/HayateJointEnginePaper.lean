module
public import FormalProof4FHE.HasteBoots.HayateJointEngineScript

@[expose] public section
/-! Recover the paper object from the public role
messages and the proof. The remaining role checks refer only to
the front circuit and its lookup statements. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open Circuit Circuit.Replay
open HayateRepresentable (mapped serial)
open HayatePayload (Stream)
namespace Context
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {plan : HayateReadRows.Plan task.r} (c : Context plan) (b : c.Process)
    (v : Valid c.u c.pf) (d : c.Dimensions) (body : task.P)
    (raw : List HayateProfiles.Tape) (claim : Circuit.Statement k) (page : Stream)

def paper : task.Paper where
  body := body
  layout := c.arrangement d
  point := Rust.elems _ b.supplied.val
  values := Rust.elems task.r c.pf.targets.val
  size := (scenario v).size
  batch := c.atDepth v (stage i).K.log2

def before (task : Spec i k goal) := (calls task.j task.n task.xs task.ys).length

def front := ((task.role body).play (pool c.setup i 0)).run raw

def publicChecks :=
  let z := c.front body raw
  let e : HayateReadOpening.Entry task.r := ⟨(scenario v).size,(batch v).req⟩
  let role := task.role body
  (role.retry z ∨ role.checks (pool c.setup i 0) z e ∧
    Sheet.matchesAt (c.arrangement d) role z e) ∧
  task.register body z claim page

theorem paper_data (y : Word i task.r) :
    (c.paper b v d body).input y =
      ⟨body,c.channelAt b i y,(scenario v).size,c.atDepth v (stage i).K.log2⟩ := rfl

theorem paper_target :
    Vectors.target (c.adapt d b.beforeSeed b.supplied) i = (c.paper b v d body).target :=
  c.target_eq b i d

theorem replay :
    (c.paper b v d body).result c.setup raw =
      (c.front body raw,(Circuit.Replay.last c.setup (scenario v).size
        (c.channelAt b i 0) (c.atDepth v (stage i).K.log2)).run (raw.drop (before task))) := by
  erw [Spec.Paper.result,Spec.run,Circuit.Replay.play,serial,mapped]
  rfl

theorem public_iff (depth : dim plan = (stage i).K.log2)
    {t : Cursor} (run : c.verifies b t)
    (ok : b.safe (HayateDraws.take (dim plan+2) (raw.drop (before task)))) :
    (c.paper b v d body).checked c.setup raw claim page ↔ c.publicChecks v d body raw claim page := by
  have last := c.last_ok b v (raw.drop (before task)) 0 depth run ok
  rw [Spec.Paper.checked, c.replay]
  dsimp only at last ⊢
  rw [last.1, and_iff_right last.2]
  rfl

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
