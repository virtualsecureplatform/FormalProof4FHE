module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionGame

@[expose] public section
/-! Apply the same adaptive prefix bound to either reason for a verifier report, with one shared charge for both. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}
open ByteOracle.Xof.Deferred.Packed
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

open Wire (Bytes)
open ByteOracle (Outer on_outer)
open ByteOracle renaming outer → outerKey
open ByteOracle.Xof (response)
open HayateCallList (effective)
open HayateFramed (adjacent)
open HayateProfiles renaming Tape → DrawTape
open HayateQuantumFold (scalar)
open HayateRustAccess (page)
open HayateWide (Reads)
variable {xs ys : List Bytes} {x y : Bytes} {log : CallLog α}


namespace Game
namespace Screened

variable [Fintype R] [DecidableEq R]
theorem estimates {ev : Event L R}
    (reads : After.Readers L R l r) (adv : Setup → Long L n R) (q : ℕ) (hq : q ≤ 2^64)
    (covered : ∀ a w z, ev a w z → ∀ᶠ j in atTop, After.test cfg key
      (reads j (Wire.Replay.Single.Xof.suffix L j w))
        a (Wire.Replay.Single.Xof.extra w) (table L w) z) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (ev a w)
      (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  let v := After.estimates cfg key reads adv q
  refine ⟨v.value,v.value_integrable,?_,v.bound (fun j => After.prefix_bound cfg key reads adv q j hq)⟩
  intro a w
  apply PrefixLimit.Estimates.eventually
  have all : ∀ᶠ j in atTop, ∀ z, ev a w z →
      After.test cfg key (reads j (Wire.Replay.Single.Xof.suffix L j w))
        a (Wire.Replay.Single.Xof.extra w) (table L w) z := by
    apply eventually_all.mpr
    intro z
    by_cases h : ev a w z
    · exact (covered a w z h).mono fun _ p _ => p
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [all] with j ok
  exact HayateWave.mono (fun z h => ok z h) _

variable (proof : Screened cfg key obj event)
    (adv : Setup → Long full n R) (q : ℕ) (hq : q ≤ 2^64)
include proof hq

theorem envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (event a w)
      (HayateWide.Reversible.run (adv a) (oracle full n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨plan,covered⟩ := proof.compile
  exact estimates (cfg := cfg) (key := key) _ adv q hq covered

theorem sound : risk adv q event ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,major,cost⟩ := proof.envelope adv q hq
  refine le_trans (HayateAverage.mono ?_) cost
  exact fun a => integral_mono_of_nonneg
    (Eventually.of_forall fun _ => HayateWave.nonneg _) (meas a)
    (Eventually.of_forall (major a))

end Screened
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
