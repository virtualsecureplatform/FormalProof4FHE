module
public import FormalProof4FHE.HasteBoots.HayateJointPackedVerified

@[expose] public section
/-! Derive the chained bad event on the normalized input from failure on the actual public statement. -/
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

variable {cfg : Suite m s} {r : Report L m s}

variable (cfg : Suite m s) (key : Setup → HayateStatementWords.Key)
    (out : Setup → Output L R → Report L m s)
    (adv : Setup → Long L n R) (q : ℕ)

def wrong (claim : Circuit.Statement k) :=
  HayateSecurity.fails claim ∨ HayateExtractor.recover claim = none

theorem normal_iff (claim : Circuit.Statement k) :
    wrong (normal cfg.version claim) ↔ wrong claim := by
  rw [wrong,wrong,HayatePublicClaim.failure,HayatePublicClaim.recovered]

def falseAcceptance (pk : HayateStatementWords.Key) (a : Setup) (w : World) (r : Report L m s) :=
  ∃ (claim : Circuit.Statement k) (xs : Stream) (bs bs' : Bytes) (e : Pair cfg a w),
    e.Checked pk r claim xs bs bs' ∧ e.Recorded pk r ∧ e.bounded ∧ wrong claim

def failure : Event L R := fun a w z => falseAcceptance cfg (key a) a w (out a z)

def recorder (a : Setup) := cfg.record (key a) a (out a)

omit [Fintype R] [DecidableEq R] in
theorem included (limit : 2^27+L < TranscriptFrame.lengthLimit) (a : Setup) (w : World)
    (z : Output L R) (h : failure cfg key out a w z) :
    Chained.failure (recorder cfg key out) a w z := by
  obtain ⟨c,page,rot,sw,e,ok,log,budget,failed⟩ := h
  exact ⟨(out a z).keys,ok.cap log budget,log.authentic,
    .inr ⟨_,page,rot,sw,Pair.verified_of_pair limit ok log,(normal_iff cfg c).mpr failed⟩⟩

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
