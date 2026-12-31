module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadFraming
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadChecked

@[expose] public section
/-! The only remaining length checks on a deferred call concern the two transcript boundaries and the consumed field bytes. -/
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

structure Bounds (L : ℕ) : Prop where
  fork : fits L e.forkKey
  close : fits L e.finishKey
  field : ∀ q ∈ e.path.requests, fits L q.2

open TranscriptFrame (lengthLimit)
variable {X : Type} {f : X ↪ Bytes} {log : Log X}
    (pass : e.Checked rdr small h claim xs bs start addr)
    (limit : 2^27+L < lengthLimit) (room : Bounds e L)

theorem of_domain (h : domain e L) : Bounds e L := by
  have all := h.1
  rw [Execution.inputs] at all
  simp only [writable.merge] at all
  exact ⟨all.1.1.1.2.length _ List.mem_cons_self,all.2.length _ List.mem_cons_self,h.2⟩

include pass limit room

theorem bounded : NativeBatch.Fits e.request.stages e.proof := by
  apply e.path.fits (room.fork.trans_lt limit)
  have mem : e.path.gammaCall.1 ∈ e.challenges :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
  rw [pass.draws] at mem
  obtain ⟨x,_,eq⟩ := List.mem_map.mp mem
  exact (((on_outer _).mp ⟨x,eq⟩).1.trans_lt limit)

theorem auth_keys : writable L e.result.queries := by
  have ok := bounded e pass limit room
  have small := e.ctx.bounded_seed e.path pass.valid pass.dimensions
  have eq := e.path.key_eq pass.valid ok e.request.size
  have key := Range.seed e.path ok small
    (L := L) ((size e.path e.result.state).trans room.close)
  rw [eq] at key
  exact Range.checked key (e.passed pass.opening).2.2

theorem domain_of (frame : HayateDomains.framed e.request.parent)
    {c : Front L D task.r} (read : c.returns w (beginAt e bs) e.calls) : domain e L := by
  have ok := bounded e pass limit room
  have small := e.ctx.bounded_seed e.path pass.valid pass.dimensions
  refine ⟨?_,room.field⟩
  rw [Execution.inputs,dite_eq_left pass.dimensions]
  simp only [writable.merge]
  exact ⟨⟨⟨⟨Range.calls_ok read,Range.fork frame ok room.fork⟩,
    Range.directory _ pass.dimensions.valid e.request.fit (e.few pass.dimensions)⟩,
    auth_keys e pass limit room⟩,Range.closing e.path ok small _ room.close⟩

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
