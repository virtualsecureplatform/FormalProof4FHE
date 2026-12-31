module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterCoherent

@[expose] public section
/-! The submitted proof gets its own reversible query budget. Verification is adaptive and paid after measurement. -/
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

open HayateWide (Reads)
open Single (Extra)
open HayateDesign (Good checked_setup)
namespace After

variable (cfg : Suite m s) (key : Setup → HayateStatementWords.Key)

variable (check : Review L R m s) (adv : Setup → Long L n R) (q : ℕ)

theorem bound (hq : q ≤ 2^64) :
    (mean fun a => chance (adv a) q (test cfg key check a)) ≤ 1 / (2:ℝ)^128 := by
  rw [setup q adv (test cfg key check)]
  refine Single.Xof.int_le _ (Single.Xof.measurable_suffix L n)
    (fun u => mean fun a => probability (shorten (adv a) u) q (test cfg key check a u.2)) ?_
  intro u
  refine le_trans (Wire.Replay.average (checked_setup liveRoots liveHalf)
    (Experiment.nonneg (2*(q+2^40))) _ (fun a => Reversible.unit (shorten (adv a) u) _)
    (fun a ok => fixed cfg key check q a _ _ ok hq)) (Experiment.doubled (by omega))

variable {e : Event L R} (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64) (covers : ∀ a w z, e a w z → experiment cfg key check a w z)

include limit hq covers

theorem envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (e a w) (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  ⟨fun a => outcome (adv a) q (test cfg key check a),fun _ => integrable _ _ _,
    fun a w => HayateWave.mono (fun z h => included cfg key check limit a w z (covers a w z h)) _,
    bound cfg key check adv q hq⟩

theorem sound : risk adv q e ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,point,cost⟩ := envelope cfg key check adv q limit hq covers
  refine le_trans (HayateAverage.mono ?_) cost
  exact fun a => integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => HayateWave.nonneg _) (meas a)
    (Filter.Eventually.of_forall (point a))

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
