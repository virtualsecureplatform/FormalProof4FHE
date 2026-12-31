module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadEvent

@[expose] public section
/-! All four instantiations for measured prover output followed by adaptive verification. The full input domain includes every byte string of length representable by u64. -/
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

variable (cfg : Suite m s) (key : Setup → HayateStatementWords.Key)
    (submit : Setup → Output L R → Submission L m s D E)
    (adv : Setup → Long L n R) (q : ℕ)

def full := 2^64 - 1 - 2^27

theorem full_limit : 2^27+full < TranscriptFrame.lengthLimit := by
  unfold full TranscriptFrame.lengthLimit
  decide +kernel

theorem full_domain (x : Bytes) :
    (∃ i, bytes full i = x) ↔ x.length < 2^64 := by
  rw [ByteOracle.covers,full]
  omega

theorem complete
    (data : Setup → Output full R → Submission full m s D E)
    (prover : Setup → Long full n R) (hq : q ≤ 2^64) :
    risk prover q (failure cfg key data) ≤ 1 / (2:ℝ)^128 :=
  sound cfg key data prover q full_limit hq

theorem protocol16 (batch : HayateNative.Batch) (g h : ℕ)
    (data : Setup → Output L R →
      Submission L (Spec.fused batch g) (Spec.switching batch h .fused) D E)
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    risk adv q (failure (Suite.protocol16 batch g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem protocol17 (batch : HayateNative.Batch) (g h : ℕ)
    (data : Setup → Output L R →
      Submission L (Spec.prefixed batch g) (Spec.switching batch h .prefixed) D E)
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    risk adv q (failure (Suite.protocol17 batch g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem one16 (g h : ℕ)
    (data : Setup → Output L R →
      Submission L (Spec.single16 g) (Spec.singleSwitch h .fused) D E)
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    risk adv q (failure (Suite.one16 g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem one17 (g h : ℕ)
    (data : Setup → Output L R →
      Submission L (Spec.single17 g) (Spec.singleSwitch h .prefixed) D E)
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    risk adv q (failure (Suite.one17 g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
