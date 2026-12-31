module
public import FormalProof4FHE.HasteBoots.HayateJointRoleRun

@[expose] public section
/-! The key-switching circuit runs on the parent resumed by the
rotation verifier. The offset is the complete rotation schedule. -/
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

open Context (ReaderConfig scanner)
open NativeBatch
open NativeTranscript (Transcript)
open HayateHistory (Event)
variable {rc : ReaderConfig task a L}
    {ns : Output L R → Fin task.schedule.length → Outer L}
    {w : World} {z : Output L R} {names : Names} {keys : List (Hash L)}
    {claim : Circuit.Statement k} {page : Stream} {bs : Bytes}
    {req : Request task.r} {body : task.P} {pf : Vectors.Proof}
    {es : List HayateHistory.Event} {size : ℕ}

variable (v : OutputLog L R a m s)

def verified (w : World) (z : Output L R) (keys : List (Hash L)) (claim : Circuit.Statement k)
    (page : Stream) (rotation switching : Bytes) :=
  ∃ (left : ReaderConfig m a L) (right : ReaderConfig s a L)
    (app : Bytes) (profile : Digest) (mid endp : HayateFlow.Cursor),
    v.rot = scanner left ∧ v.sw = scanner right ∧
    left.offset = 0 ∧ right.offset = m.schedule.length ∧
    app.length < TranscriptFrame.lengthLimit ∧ app ≠ HayateChildren.app ∧
    transition true left (v.first z) w (v.mainDraws z) keys claim page rotation
      (HayateFlow.start app profile) mid ∧
    transition false right (v.second z) w (v.keyDraws z) keys claim page switching
      mid endp

omit [Fintype R] [DecidableEq R] in
theorem replay {rotation switching : Bytes} (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (ok : verified v w z keys claim page rotation switching) :
    run true v.rot v.first w z dense (v.mainDraws z) keys claim page rotation ∧
    run false v.sw v.second w z dense (v.keyDraws z) keys claim page switching := by
  obtain ⟨p,q,app,profile,mid,endp,rot,sw,zero,offset,fit,main,left,right⟩ := ok
  have ready : CircuitFlow.Ready L (enc L) (receipt w keys) (HayateFlow.start app profile)
      p.offset (slot true) := by
    rw [zero]
    exact CircuitFlow.ready_start _ _ fit main
  obtain ⟨first,after⟩ := left.record (dense := dense) limit ready
  erw [zero,Nat.zero_add,←offset] at after
  rw [rot,sw]
  exact ⟨first,(right.record (dense := dense) limit after).1⟩

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
