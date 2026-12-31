module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadBounds

@[expose] public section
/-! Carry the transcript invariant through both circuit prefixes and the resumed rotation parent without assuming a submitted receipt. -/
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

namespace Side
variable (e : Execution task a w)
    {pk : HayateStatementWords.Key}
    {v : Version} {rdr : RoleReader v main task} {small : k ≤ 1024} {h : Session v k}
    {start : HayateFlow.Cursor} {addr : Fin task.schedule.length → Outer L}

open TranscriptFrame (lengthLimit)
variable {X : Type} {f : X ↪ Bytes} {log : Log X}
    (pass : e.Checked rdr small h claim xs bs start addr)
    (limit : 2^27+L < lengthLimit) (room : Bounds e L)
variable (init : Range.current f log start) (read : CircuitFlow.Logged f log w e.calls)

include pass init read

theorem parent :
    ∃ es, CircuitFlow.Regular f log e.stop.children e.request.parent es := by
  rw [← pass.start]
  exact (Range.next pass.circuit init read pass.resumed).2

theorem framed : HayateDomains.framed e.request.parent := by
  obtain ⟨_,reg⟩ := parent e pass init read
  exact reg.frame

include limit room in
theorem continued
    (fork : Journal.held f log e.forkKey (InputIndexedOracle.block w e.forkKey 0 64))
    (close : Journal.held f log e.finishKey (InputIndexedOracle.block w e.finishKey 0 64)) :
    Range.current f log e.finish := by
  obtain ⟨_,reg⟩ := parent e pass init read
  have next := reg.sealed pass.room e.path (bounded e pass limit room) e.result.state fork close
  erw [resumed e pass.opening] at next
  exact ⟨rfl,_,next⟩

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
