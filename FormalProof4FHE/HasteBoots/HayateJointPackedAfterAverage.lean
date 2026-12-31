module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterExtra

@[expose] public section
/-! Every fixed pair of suffix lengths has the same setup-averaged bound, irrespective of their overlap. -/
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

variable (checks : Readers L R m s) (adv : Setup → Long L n R) (q d : ℕ)

def averaged (a : Setup) (u : Both L n d) :=
  probability (shorten (adv a) u.1) q (test cfg key (checks d u.2) a u.1.2)

theorem integrate (a : Setup) :
    (∫ w, cover cfg key checks adv q d a w ∂law) =
      ∫ w, averaged cfg key checks adv q d a (both L n d w) ∂law := by
  rw [funext (conditioned cfg key checks adv q d a)]
  refine (disintegrate (L := L) _ (measurable_both L n d) (loss cfg key checks adv q d a)
    (both_eq L n d)).trans ?_
  apply congrArg (fun f : World → ℝ => ∫ w, f w ∂law)
  funext w
  unfold averaged probability
  exact sameAverage (fun _ => rfl)

theorem prefix_bound (hq : q ≤ 2^64) :
    (mean fun a => ∫ w, cover cfg key checks adv q d a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  simp only [integrate]
  rw [Single.Xof.average_int _ (measurable_both L n d) (averaged cfg key checks adv q d)]
  refine Single.Xof.int_le _ (measurable_both L n d)
    (fun u => mean fun a => averaged cfg key checks adv q d a u) ?_
  intro u
  refine le_trans (Wire.Replay.average (checked_setup liveRoots liveHalf)
    (Experiment.nonneg (2*(q+2^40))) _ (fun a => Reversible.unit (shorten (adv a) u.1) _)
    (fun a ok => fixed cfg key (checks d u.2) q a _ _ ok hq)) (Experiment.doubled (by omega))

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
