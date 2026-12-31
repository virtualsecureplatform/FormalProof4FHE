module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadSubmission

@[expose] public section
/-! Every successful submission determines all the data needed by the recorded theorem. No accepting log or challenge-address function is assumed. -/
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

variable {cfg : Suite m s}
namespace Submission
variable (b : Submission L m s D E) {e : Pair cfg a w}

variable {b} (ran : b.Ran e bs bs')
    (ok : e.Checked pk (shown L e []) claim xs bs bs')
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)

def actual (L : ℕ) (pk : HayateStatementWords.Key) (e : Pair cfg a w) :=
  shown L e (receipt w (keys L (e.inputs pk)))

include ran ok limit in
theorem Ran.all : writable L (e.inputs pk) := by
  rw [Pair.inputs,writable.merge,writable.merge]
  obtain ⟨a,b⟩ := (Range.domains ok limit ran.first ran.second).mpr ⟨ran.left,ran.right⟩
  exact ⟨⟨Range.public_keys _ _ _ _,a.1⟩,b.1⟩

theorem projected (log : TraceLog L) :
    (shown L e log).keys = log.map (fun q => q.1) := rfl

theorem rekey (L : ℕ) : (actual L pk e).keys = keys L (e.inputs pk) := by
  rw [actual,projected,receipt,List.map_map]
  exact List.map_id _

include ran ok limit in
theorem Ran.recorded : e.Recorded pk (actual L pk e) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [rekey]
    exact (capture_ok (ran.all ok limit) w).1
  rw [rekey]
  rfl

theorem same_check {r : Report L m s} (h : e.Checked pk r claim xs bs bs')
    (log : TraceLog L) : e.Checked pk (shown L e log) claim xs bs bs' := by
  refine ⟨h.fit,h.main,h.statement,h.repeated,h.bank,?_,?_⟩
  · have eq : (shown L e log).first = r.first := addresses_eq _ h.rotation.draws
    rw [eq]
    exact h.rotation
  have eq : (shown L e log).second = r.second := addresses_eq _ h.switching.draws
  rw [eq]
  exact h.switching

include ran ok limit in
theorem Ran.captured :
    Program.Gives (L := L)
      (finish (e.prepare (pk := pk)) (Side.output e.left) (Side.output e.right)) w
        (some (actual L pk e)) (e.inputs pk).length := by
  unfold finish
  exact Program.Gives.map _ (capture_ok (ran.all ok limit) w).2

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
