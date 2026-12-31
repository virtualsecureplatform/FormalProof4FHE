module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceObserved

@[expose] public section
/-! Compile a single verifier for each measured output from its local execution and log. No histories from different worlds need to be compared. -/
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

namespace Game
namespace Observed
variable (proof : Observed cfg key obj event)
include proof

theorem compile :
    ∃ plan : Setup → Output full R → Labels → VerifierRun α,
      After.covered cfg key (checks cfg key obj plan) event := by
  have select : ∀ a z y, ∃ run : VerifierRun α, ∀ w, derive (hash w) a = y → event a w z →
      Executes cfg obj a (key a) w y.bank run := by
    intro a z y
    by_cases wins : ∃ w, derive (hash w) a = y ∧ event a w z
    · exact proof a z y wins
    exact ⟨fun _ => Program.done none,fun w eq h => (wins ⟨w,eq,h⟩).elim⟩
  let plan := fun a z y => (select a z y).choose
  refine ⟨plan,?_⟩
  intro a w z win
  have pass := (select a z _).choose_spec w rfl win
  obtain ⟨report,read,seen⟩ := result (runner := plan a z) pass
  let total := fun x : Option (Report full l r) => x.getD (After.emptyReport full l r)
  filter_upwards [read.map total] with d success
  refine ⟨success.2,?_⟩
  change falseAcceptance cfg (key a) a w
    ((((verify cfg obj a (key a) (plan a z)).map total).eval w d).result (table full w))
  rw [success.1]
  exact seen

variable [Fintype R] [DecidableEq R] (adv : Setup → Long full n R) (q : ℕ) (hq : q ≤ 2^64)
include hq

theorem envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (event a w)
      (HayateWide.Reversible.run (adv a) (oracle full n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded_envelope cfg key _ adv q full_limit hq
    proof.compile.choose_spec

theorem sound : risk adv q event ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded cfg key _ adv q full_limit hq
    proof.compile.choose_spec

end Observed
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
