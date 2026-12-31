module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadFrames

@[expose] public section
/-! For an extension-field draw, read the rejection sampler’s own stream and then hash the bytes it consumed, including rejected candidates. -/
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

def thenSome (p : Program L (Option D)) (k : D → Program L (Option E)) :
    Program L (Option E) :=
  p.bind fun r => match r with
  | none => Program.done none
  | some x => k x

theorem then_ok {p : Program L (Option D)} {k : D → Program L (Option E)}
    {x : D} {y : E} (head : p.Gives w (some x) n) (tail : (k x).Gives w (some y) j) :
    (thenSome p k).Gives w (some y) (n+j) := by
  unfold thenSome
  exact head.bind (j := j) tail

def complete (x : Transcript) (l : Bytes) (n : ℕ) : Program L (Option (State × Transcript)) :=
  thenSome (fetch (HayateFieldRequest.address x l n) (HayateStreamField.finish x l n)) fun r =>
    (finalize r.phase).map fun t => some (r,t)

theorem complete_ok {l : Bytes} (pass : HayateStreamField.read w x l n = some g)
    (addr : fits L (HayateFieldRequest.address x l n)) (recLen : fits L (HayateFlow.receipt g)) :
    Program.Gives (L := L) (complete x l n) w (some (g,resumeAt w g)) 2 := by
  unfold complete
  refine then_ok (field_ok addr pass) (j := 1) ?_
  exact Program.Gives.map _ (finalize_ok recLen)

def short (L : ℕ) (q : Reader) := fits L q.1 ∧ fits L q.2

def draw (x : Transcript) (l : String) : Program L (Option (State × Transcript)) :=
  complete (HayateTypedInput.prepare x .extension) (utf8 l) 6

theorem draw_ok (pass : NativeBatch.sample w x label = some g) (room : short L (ask x label g)) :
    Program.Gives (L := L) (draw x label) w (some (g,resumeAt w g)) 2 :=
  complete_ok (x := HayateTypedInput.prepare x .extension) (l := utf8 label) pass room.1 room.2

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
