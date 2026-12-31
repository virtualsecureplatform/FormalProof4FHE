module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadHistory

@[expose] public section
/-! For successful readers, byte domain membership for both roles is equivalent to elementary length checks on the transcript boundaries and field receipts. -/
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

namespace Range
variable {cfg : Suite m s} {e : Pair cfg a w} {r : Report L m s}
    {first : Side.Front L D m.r} {second : Side.Front L E s.r}

theorem domains (ok : e.Checked pk r claim xs bs bs')
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (left : first.returns w (Side.beginAt e.left bs) e.left.calls)
    (right : second.returns w (Side.beginAt e.right bs') e.right.calls) :
    Side.domain e.left L ∧ Side.domain e.right L ↔
      Side.Bounds e.left L ∧ Side.Bounds e.right L := by
  refine ⟨fun h => ⟨Side.of_domain _ h.1,Side.of_domain _ h.2⟩,?_⟩
  rintro ⟨len,other⟩
  let both := e.left.calls ++ e.left.forkKey :: e.left.finishKey :: e.right.calls
  let log := entire w both
  have init : current idBytes log (HayateFlow.start e.app e.profile) :=
    ⟨rfl,[],CircuitFlow.Regular.start _ _ ok.fit ok.main⟩
  have seen : CircuitFlow.Logged idBytes log w e.left.calls :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w e.right.calls :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have mid := Side.continued e.left ok.rotation limit len init seen
    (entry (List.mem_append_right _ List.mem_cons_self))
    (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact ⟨Side.domain_of _ ok.rotation limit len (Side.framed _ ok.rotation init seen) left,
    Side.domain_of _ ok.switching limit other (Side.framed _ ok.switching mid later) right⟩

end Range

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
