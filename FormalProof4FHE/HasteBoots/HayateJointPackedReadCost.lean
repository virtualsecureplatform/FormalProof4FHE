module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadOutput

@[expose] public section
/-! A bound for the complete post-measurement verifier, including the second pass over the hash addresses to materialize the log. -/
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

def allowed (e : Pair cfg a w) (pk : HayateStatementWords.Key) := price e pk ≤ 2^40

theorem price_eq (e : Pair cfg a w) (pk : HayateStatementWords.Key) :
    price e pk = e.left.calls.length + e.right.calls.length + 2*(e.inputs pk).length + 130 := by
  unfold price Side.priceOf
  rw [Pair.inputs,List.length_append,List.length_append,
    Pair.prepare,PublicRows.count_both]
  omega

theorem fits (cap : allowed e pk) : e.bounded := by
  unfold allowed at cap
  rw [price_eq,Pair.inputs,List.length_append,List.length_append,Pair.prepare,
    PublicRows.count_both] at cap
  unfold Execution.inputs at cap
  simp only [List.length_append,List.length_singleton] at cap
  unfold Pair.bounded
  omega

include ok

theorem estimate : price e pk ≤ 3*(e.left.calls.length + e.right.calls.length) + 19304748 := by
  rw [price_eq,Pair.inputs,List.length_append,List.length_append,Pair.prepare,PublicRows.count_both]
  have left := Side.call_price e.left ok.rotation
  have right := Side.call_price e.right ok.switching
  change _ ≤ _ + 4524251 at left
  change _ ≤ _ + 3014493 at right
  omega

theorem estimate_tokens :
    price e pk ≤ 6*(e.left.tokens.length + e.right.tokens.length) + 19304748 := by
  have one := Execution.side_bound ok.rotation.circuit
  have two := Execution.side_bound ok.switching.circuit
  have all := estimate ok
  omega

include ran limit

theorem Ran.exposed (cap : allowed e pk) (bad : wrong claim) :
    falseAcceptance cfg pk a w (actual L pk e) :=
  ⟨claim,xs,bs,bs',e,same_check ok _,ran.recorded ok limit,fits cap,bad⟩

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
