module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadFront
public import FormalProof4FHE.HasteBoots.HayateCommands

@[expose] public section
/-! Execute the transcript fork and the receipt for the zero-length extension identity declaration. Both are ordinary hash reads. -/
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

def finalize (v : NativeTranscript.FieldPhase) : Program L Transcript :=
  (get (NativeFieldReceipt.input v) 64).map fun d =>
    absorb v.pending 5 v.label (littleEndian 16 v.consumed.length ++ d)

theorem finalize_ok {v : NativeTranscript.FieldPhase} (fit : fits L (NativeFieldReceipt.input v)) :
    Program.Gives (L := L) (finalize v) w (finishField w v).run.1 1 :=
  (get_ok (w := w) fit 64).map (fun d =>
    absorb v.pending 5 v.label (littleEndian 16 v.consumed.length ++ d))

def identity (x : Transcript) : Program L Transcript :=
  finalize (HayateFieldRequest.phase (NativeExtensionRequest.prepare x 6 7)
    HayateFlow.identity 0)

theorem identity_ok (x : Transcript) :
    Program.Gives (L := L) (identity x) w (identified w x) 1 := by
  apply finalize_ok
  change (utf8 "HasteBoots consumed field bytes v1" ++ []).length ≤ 2^27+L
  exact le_trans (b := 2^27) (by decide +kernel) (Nat.le_add_right ..)

def beginRead (u : NativeBatch.Input p) (parent : Transcript) : Program L (Transcript × Transcript) :=
  let a := utf8 NativeBatch.label
  let z := utf8 NativeBatch.contextLabel
  let s := parentStep u parent
  (get (Path.forkKey u parent).input 64).bind fun seed =>
    let parked := HayateCommands.answer (absorb s 6 a z) HayateSeeds.label 64 seed
    (identity (HayateCommands.child s a z seed)).map fun child => (parked,child)

theorem beginRead_ok (size : fits L (Path.forkKey u parent).input) :
    Program.Gives (L := L) (beginRead u parent) w (beginAt w u parent) 2 := by
  simp only [beginRead]
  refine (get_ok (w := w) size 64).bind (j := 1) ?_
  exact Program.Gives.map _ (identity_ok _)

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
