module
public import FormalProof4FHE.HasteBoots.HayateJointPackedFailure

@[expose] public section
/-! PQ128 with fixed role readers, one public key per setup, and the actual input pair for all four PBS schedules. -/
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

theorem envelope (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (failure cfg key out a w)
      (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,point,cost⟩ := Chained.envelope adv (recorder cfg key out) q limit
    cfg.left.independent cfg.right.independent hq
  exact ⟨u,meas,fun a w => (HayateWave.mono (included cfg key out limit a w) _).trans
    (point a w),cost⟩

theorem sound (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) : risk adv q (failure cfg key out) ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,point,cost⟩ := envelope cfg key out adv q limit hq
  refine le_trans (HayateAverage.mono ?_) cost
  exact fun a => integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => HayateWave.nonneg _) (meas a)
    (Filter.Eventually.of_forall (point a))

theorem protocol16 (b : HayateNative.Batch) (g h : ℕ)
    (data : Setup → Output L R → Report L (Spec.fused b g) (Spec.switching b h .fused))
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure (Suite.protocol16 b g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem protocol17 (b : HayateNative.Batch) (g h : ℕ)
    (data : Setup → Output L R → Report L (Spec.prefixed b g) (Spec.switching b h .prefixed))
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure (Suite.protocol17 b g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem one16 (g h : ℕ)
    (data : Setup → Output L R → Report L (Spec.single16 g) (Spec.singleSwitch h .fused))
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure (Suite.one16 g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

theorem one17 (g h : ℕ)
    (data : Setup → Output L R → Report L (Spec.single17 g) (Spec.singleSwitch h .prefixed))
    (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure (Suite.one17 g h) key data) ≤ 1 / (2:ℝ)^128 :=
  sound _ key data adv q limit hq

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
