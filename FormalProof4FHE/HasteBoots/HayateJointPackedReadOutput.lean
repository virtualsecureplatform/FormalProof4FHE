module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadReceipt

@[expose] public section
/-! A single verifier tree produces the exact measured report after preparing the evaluation key, running both interpreters, verifying the projected openings, and collecting the receipt. -/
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

def price (e : Pair cfg a w) (pk : HayateStatementWords.Key) :=
  2113565 + (Side.priceOf e.left + (Side.priceOf e.right + (e.inputs pk).length))

include ran ok

theorem Ran.prepare :
    (Adaptive.prepare L a pk b.leftCtx b.rightCtx).Gives w
      (keyRoots e,e.prepare (pk := pk)) 2113565 := by
  rw [ran.primary,ran.secondary]
  have eq : keyRoots e = PublicRows.roots a (Single.Xof.hash w) pk
      e.header.x.1.2.1 e.header.x.1.2.2.1 := Prod.ext ok.bank.1 ok.bank.2
  rw [eq]
  exact prepare_ok (Range.public_keys _ _ _ _)

include limit

theorem Ran.pair :
    (b.pair a (keyRoots e) (e.prepare (pk := pk))).Gives w (some (actual L pk e))
      (Side.priceOf e.left + (Side.priceOf e.right + (e.inputs pk).length)) := by
  obtain ⟨left,right⟩ := (Range.domains ok limit ran.first ran.second).mpr ⟨ran.left,ran.right⟩
  rw [Submission.pair]
  refine then_ok (Side.execute_ok e.left ok.rotation left ran.first)
    (j := Side.priceOf e.right + (e.inputs pk).length) ?_
  exact then_ok (Side.execute_ok e.right ok.switching right ran.second) (ran.captured ok limit)

theorem Ran.result : (b.execute a pk).Gives w (actual L pk e) (price e pk) := by
  rw [execute,price]
  refine (ran.prepare ok).bind
    (j := Side.priceOf e.left + (Side.priceOf e.right + (e.inputs pk).length)) ?_
  exact Program.Gives.map _ (ran.pair ok limit)

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
