module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterBound
public import FormalProof4FHE.HasteBoots.HayateJointLimitMean

@[expose] public section
/-! Condition on both long answer lengths jointly. Overlapping suffix bytes remain identical for the verifier and the prover. -/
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

abbrev Both (L n d : ℕ) := Single.Xof.Tails L n × Single.Xof.Tails L d
abbrev Readers (L : ℕ) (R : Type) (m : Rotation k) (s : Key k) :=
  ∀ d, Single.Xof.Tails L d → Review L R m s

def both (L n d : ℕ) (w : World) : Both L n d :=
  (Single.Xof.suffix L n w,Single.Xof.suffix L d w)

theorem measurable_both (L n d : ℕ) : Measurable (both L n d) :=
  (Single.Xof.measurable_suffix L n).prodMk (Single.Xof.measurable_suffix L d)

theorem both_eq (L n d : ℕ) (w y : World) :
    both L n d (HayateSplice.splice Single.Xof.core (w,y)) = both L n d w :=
  Prod.ext (Single.Xof.suffix_eq L n w y) (Single.Xof.suffix_eq L d w y)

variable (checks : Readers L R m s) (adv : Setup → Long L n R) (q d : ℕ)

def loss (a : Setup) (v : Both L n d) (t : PrefixTable L) :=
  mass (cut (test cfg key (checks d v.2) a v.1.2 t)
    (HayateWide.Reversible.run (shorten (adv a) v.1) t q))

def cover (a : Setup) (w : World) :=
  outcome (adv a) q (test cfg key (checks d (Single.Xof.suffix L d w)) a) w

theorem conditioned (a : Setup) (w : World) :
    cover cfg key checks adv q d a w = loss cfg key checks adv q d a (both L n d w) (table L w) :=
  condition (adv a) q (test cfg key (checks d (Single.Xof.suffix L d w)) a) w

theorem joint_measurable {S T : Type} [Fintype S] [Fintype T] [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    {g : World → S} {h : World → T} (mg : Measurable g) (mh : Measurable h) (f : S → T → ℝ) :
    Measurable fun w => f (g w) (h w) :=
  (measurable_of_countable (Function.uncurry f)).comp (mg.prodMk mh)

theorem measured (a : Setup) : Measurable (cover cfg key checks adv q d a) := by
  rw [funext (conditioned cfg key checks adv q d a)]
  exact joint_measurable (measurable_both L n d) (Single.Xof.measurable_table L)
    (fun v t => loss cfg key checks adv q d a v ((permute L).symm t))

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
