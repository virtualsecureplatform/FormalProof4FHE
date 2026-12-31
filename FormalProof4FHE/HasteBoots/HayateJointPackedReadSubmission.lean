module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadDriver

@[expose] public section
/-! Combine key preparation, both native verifier programs, and the final receipt. The second circuit starts with the output of the first verifier. -/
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

open HayateWide (Reads)
open Filter
open Single (Extra)
namespace Adaptive
variable {D E U V : Type} {d n j t : ℕ} {w : World}

abbrev Roots := (Fin 16 → Digest) × (Fin 13 → Digest)

structure Submission (L : ℕ) (m : Rotation k) (s : Key k) (D E : Type) where
  leftCtx : Digest
  rightCtx : Digest
  first : Roots → Side.Front L D m.r
  second : Roots → Side.Result → Side.Front L E s.r

def report (m : Rotation k) (s : Key k) (first second : Side.Result) (log : TraceLog L) :
    Report L m s :=
  ⟨addresses L m.schedule.length first.challenges,addresses L s.schedule.length second.challenges,
    first.names,second.names,log⟩

variable {cfg : Suite m s}

def keyRoots (e : Pair cfg a w) : Roots := (e.header.x.1.1,e.header.x.1.2.2.2)

def shown (L : ℕ) (e : Pair cfg a w) (log : TraceLog L) :=
  report m s (Side.output e.left) (Side.output e.right) log

namespace Submission
variable (b : Submission L m s D E) {e : Pair cfg a w}

def finish (pre : List Bytes) (first second : Side.Result) : Program L (Option (Report L m s)) :=
  (capture (pre ++ first.inputs ++ second.inputs)).map fun log => some (report m s first second log)

def pair (a : Setup) (roots : Roots) (pre : List Bytes) : Program L (Option (Report L m s)) :=
  thenSome (Side.execute a (b.first roots)) fun first =>
    thenSome (Side.execute a (b.second roots first)) (finish pre first)

def execute (a : Setup) (pk : HayateStatementWords.Key) : Program L (Report L m s) :=
  (prepare L a pk b.leftCtx b.rightCtx).bind fun data =>
    (b.pair a data.1 data.2).map fun x => x.getD (After.emptyReport L m s)

structure Ran (e : Pair cfg a w) (pk : HayateStatementWords.Key) (bs bs' : Bytes) : Prop where
  primary : b.leftCtx = e.header.x.1.2.1
  secondary : b.rightCtx = e.header.x.1.2.2.1
  first : (b.first (keyRoots e)).returns w (Side.beginAt e.left bs) e.left.calls
  second : (b.second (keyRoots e) (Side.output e.left)).returns w (Side.beginAt e.right bs') e.right.calls
  prep : writable L (e.prepare (pk := pk))
  left : Side.domain e.left L
  right : Side.domain e.right L

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
