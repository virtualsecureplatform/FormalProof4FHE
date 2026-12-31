module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterAverage

@[expose] public section
/-! Measure the limit using the total mass of the same reversible prover. The prefix length needed on a successful trace may depend on the entire measured output. -/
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

open Filter
def estimates : PrefixLimit.Estimates where
  test := cover cfg key checks adv q
  total a := outcome (adv a) q (fun _ _ _ => True)
  nonneg _ _ _ := HayateWave.nonneg _
  le _ _ _ := HayateWave.mono (fun _ _ => trivial) _
  measured d a := measured cfg key checks adv q d a
  integrable _ := integrable _ _ _

def covered (e : Event L R) :=
  ∀ a w z, e a w z → ∀ᶠ j in atTop,
    experiment cfg key (checks j (Single.Xof.suffix L j w)) a w z

theorem point {e : Event L R} (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (reads : covered cfg key checks e) (a : Setup) (w : World) :
    mass (cut (e a w) (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤
      (estimates cfg key checks adv q).value a w := by
  apply PrefixLimit.Estimates.eventually
  have all : ∀ᶠ j in atTop, ∀ z, e a w z →
      experiment cfg key (checks j (Single.Xof.suffix L j w)) a w z := by
    apply eventually_all.mpr
    intro z
    by_cases h : e a w z
    · exact (reads a w z h).mono fun _ p _ => p
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [all] with j ok
  exact HayateWave.mono (fun z h => included cfg key _ limit a w z (ok z h)) _

theorem unbounded_envelope {e : Event L R} (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64) (reads : covered cfg key checks e) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (e a w) (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  let v := estimates cfg key checks adv q
  ⟨v.value,v.value_integrable,point cfg key checks adv q limit reads,
    v.bound (fun j => prefix_bound cfg key checks adv q j hq)⟩

theorem unbounded {e : Event L R} (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64) (reads : covered cfg key checks e) :
    risk adv q e ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,major,cost⟩ := unbounded_envelope cfg key checks adv q limit hq reads
  refine le_trans (HayateAverage.mono ?_) cost
  exact fun a => integral_mono_of_nonneg
    (Eventually.of_forall fun _ => HayateWave.nonneg _) (meas a)
    (Eventually.of_forall (major a))

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
