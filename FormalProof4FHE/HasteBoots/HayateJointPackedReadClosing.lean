module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadBatch

@[expose] public section
/-! Replay the claims seed and the linked child finish. The finish input contains the entire earlier seed request, so its length bound covers both. -/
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

open NativeTranscript (Transcript utf8 absorb forkChild finishField challengeBytes)
open NativeFieldVector (State)
open HayateRustChannel (Reader reply prompted request)
open HayateRustBatch (channel)
open HayateLeaves (Sextic)
open TranscriptFrame (littleEndian)
variable {r : ℕ} {p : HayateReadRows.Plan r} {u : NativeBatch.Input p}
    {pf : Vectors.Proof} {x y parent : Transcript} {pairs : List (Sextic × Sextic)}
    {values : List Sextic} {replies : List Reader} {g h : State} {label : String}

open WhirProofBytes (Vec)
variable {path : Path w u pf parent}

def Pending.payload (z : Pending) (pf : Vectors.Proof) : Seed.Payload :=
  (pf.directory.trees,pf.directory.slots,pf.directory.sizes,z.answers,pf.targets)

def writeSeed (z : Pending) (pf : Vectors.Proof) (seed : Bytes) : Transcript :=
  HayateCommands.answer (Link.prior z.next (z.payload pf)) (utf8 Seed.seedLabel) 64 seed

def close (z : Pending) (pf : Vectors.Proof) (result : Digest) :
    Program L (Transcript × Bytes) :=
  (get (Link.input z.next (z.payload pf)) 64).bind fun seed =>
    let last := Link.finishInput (writeSeed z pf seed) result
    (get last 64).map fun hash => (absorb z.owner 7 (utf8 NativeBatch.label) hash,last)

theorem size (b : Path w u pf parent) (result : Digest) :
    b.key.length ≤ (b.finishKey result).length := by
  let pre := Link.prior b.beforeSeed b.data
  let name := utf8 Seed.seedLabel
  let now := absorb pre 2 name (littleEndian 8 64)
  let data := (challengeBytes w pre name 64).run.1.1
  have sub : now.input.length ≤ (absorb now 3 name data).input.length := by
    simp only [absorb,List.length_append]
    omega
  have middle : b.key.length ≤ b.child.input.length := sub
  refine middle.trans ?_
  simp only [Path.finishKey,Link.finishInput,Link.posted,NativeTranscript.appendBytes,
    NativeTranscript.requestInput,absorb,List.length_append]
  omega

theorem close_ok (b : Path w u pf parent) {result : Digest}
    (room : fits L (b.finishKey result)) :
    Program.Gives (L := L) (close (pending b) pf result) w
      ((b.closed result).1,b.finishKey result) 2 := by
  have key : fits L b.key := (size b result).trans room
  unfold close
  refine (get_ok (w := w) key 64).bind (j := 1) ?_
  exact Program.Gives.map _ (get_ok (w := w) room 64)

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
