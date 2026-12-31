module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadClosing

@[expose] public section
/-! Reduce the remaining range checks to the ordinary hash addresses and the lengths of the consumed-byte receipts. The challenge coordinates come from the executed schedule. -/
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

def domain (L : ℕ) :=
  writable L e.inputs ∧ ∀ q ∈ e.path.requests, fits L q.2

structure Within (L : ℕ) : Prop where
  fork : fits L e.forkKey
  close : fits L e.finishKey
  tape : inBounds L e.path.requests
  dirs : ∀ d, writable L (e.directory d)
  auth : writable L e.result.queries

theorem within (room : domain e L) (order : e.challenges = (List.ofFn addr).map (outer L)) :
    Within e L := by
  have all := room.1
  rw [Execution.inputs] at all
  simp only [writable.merge] at all
  refine ⟨all.1.1.1.2.length _ List.mem_cons_self,all.2.length _ List.mem_cons_self,
    ?_,?_,all.1.2⟩
  · intro q mem
    have hit : q.1 ∈ e.challenges :=
      List.mem_append_right _ (List.mem_map.mpr ⟨q,mem,rfl⟩)
    rw [order] at hit
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hit
    exact ⟨((on_outer _).mp ⟨x,eq⟩).1,room.2 q mem⟩
  intro d
  have ds := all.1.1.2
  rwa [dite_eq_left d] at ds

theorem resumed (accepted : e.accepts bs) : (e.path.closed e.result.state).1 = e.parent := by
  obtain ⟨b,_,finish⟩ := (Context.deferred_iff ..).mp accepted.2
  cases Context.unique b e.path
  exact congrArg Prod.fst finish

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
