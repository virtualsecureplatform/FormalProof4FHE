module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReport

@[expose] public section
/-! Two accepted role executions on consecutive parent states. The public statement here is the original one, including both inputs. -/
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

namespace Packed
open Notice (RoleReader Execution)
open Notice.Headers (Session)
open NativeBatch
open NativeBatch.Engine.Context (scanner)
open HayateLocations (Version)
open HayatePublicClaim (normal)
variable {pk : HayateStatementWords.Key} {w : World} {z : Output L R}
    {claim : Circuit.Statement k} {xs : Stream} {bs bs' : Bytes}
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

structure Pair (cfg : Suite m s) (a : Setup) (w : World) where
  header : Session cfg.version k
  app : Bytes
  profile : Digest
  left : Execution (rotate := true) m a w
  right : Execution (rotate := false) s a w

variable {cfg : Suite m s} {r : Report L m s}

namespace Pair
variable (e : Pair cfg a w)

def prepare := PublicRows.build a (Single.Xof.hash w) pk e.header.x.1.2.1 e.header.x.1.2.2.1
def inputs (pk : HayateStatementWords.Key) :=
  e.prepare (pk := pk) ++ e.left.inputs ++ e.right.inputs

structure Checked (pk : HayateStatementWords.Key) (r : Report L m s) (claim : Circuit.Statement k)
    (xs : Stream) (bs bs' : Bytes) : Prop where
  fit : e.app.length < TranscriptFrame.lengthLimit
  main : e.app ≠ HayateChildren.app
  statement : e.header.represents pk claim
  repeated : e.header.y.1 = e.header.x.1.2.2
  bank : PublicRows.honest a (Single.Xof.hash w) pk e.header.x
  rotation : e.left.Checked cfg.left cfg.small e.header claim xs bs
    (HayateFlow.start e.app e.profile) r.first
  switching : e.right.Checked cfg.right cfg.small e.header claim xs bs' e.left.finish r.second

structure Recorded (pk : HayateStatementWords.Key) (r : Report L m s) : Prop where
  left : r.leftNames = e.left.result.names
  right : r.rightNames = e.right.result.names
  entries : r.keys.map (enc L) = e.inputs pk
  authentic : r.log = receipt w r.keys

def bounded := e.left.sideCalls.length + e.right.sideCalls.length + 9652309 ≤ 2^40

end Pair

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
