module
public import FormalProof4FHE.HasteBoots.HayateJointInvocation

@[expose] public section
/-! Registration at the boundary of the source-level
deferred verifier. The public obligations concern transcript
placement, framing, key commitments and the earlier circuit checks.
Only one fully consumed proof contributes any fields. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Deferred

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)
open NativeBatch.Engine

variable {scanner : task.Scanner a (Outer L)}
    {ns : Output L R → Fin task.schedule.length → Outer L}
    {w : World} {z : Output L R} {names : Names} {keys : List (Hash L)}
    {claim : Circuit.Statement k} {page : Stream} {bs : Bytes}


def obligations (main : Bool) {task : Spec (Vectors.index main) k goal}
    (scanner : task.Scanner a (Outer L)) (ns : Output L R → Fin task.schedule.length → Outer L)
    (w : World) (z : Output L R) (dense : ℕ) (keys : List (Hash L))
    (claim : Circuit.Statement k) (page : Stream) (req : Request task.r)
    (body : task.P) (pf : Vectors.Proof) :=
  let c := load req w a pf
  req.plan.layout.lift = main ∧
  NativeBatch.Fits req.stages pf ∧ NativeBatch.Path.defaults req.stages dense ∧
  c.stages.total ≤ 320*1024+96 ∧
  ∀ b : c.Process,
    (∃ depth, c.positioned b (ns z) depth) ∧
    ∀ (d : c.Dimensions) (v : NativeBatch.Valid req.stages pf),
      let u := Vectors.tables c.original pf
      let lab := PublicRows.assign req.plan.size (task.pub claim)
      hits L keys (Directory.queries u d.valid req.fit (Single.Xof.hash w)) ∧
      PublicRows.trusted a (Vectors.index main) u d.valid (Single.Xof.hash w)
        (enc L) (receipt w keys) lab ∧
      c.publicChecks v d body (List.ofFn (response L w ∘ ns z)) claim page ∧
      scanner.observed ns (response L w) z (enc L) (receipt w keys) u (c.paper b v d body)

def run (main : Bool) {task : Spec (Vectors.index main) k goal}
    (scanner : task.Scanner a (Outer L)) (ns : Output L R → Fin task.schedule.length → Outer L)
    (w : World) (z : Output L R) (dense : ℕ) (names : Names) (keys : List (Hash L))
    (claim : Circuit.Statement k) (page : Stream) (bs : Bytes) :=
  ∃ (req : Request task.r) (e : Cursor) (parent child : NativeTranscript.Transcript)
    (body : task.P), invoked req w a bs e parent child ∧ names = e.names ∧
    hits L keys e.queries ∧
    ∀ pf, Vectors.parse bs = some pf →
      obligations main scanner ns w z dense keys claim page req body pf

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
