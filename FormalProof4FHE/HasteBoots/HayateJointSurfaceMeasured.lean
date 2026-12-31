module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSetup

@[expose] public section
/-! A public failure test may name just the accepted Rust inputs. Selecting a claim in one byte world suffices if it is fixed by the measurement. The same two verifier programs must cover every world with that measurement. -/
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

namespace Game
open Submission (full full_limit)
open ByteOracle.Xof (Event)
open ByteOracle.Xof.Deferred.Packed.After (covered)
variable {vms : Setup → World → Machine α S} {event : Event full R}

/-- For a fixed measurement, recovery of the application must be independent of
the oracle. The witness is needed only for outputs that can win somewhere. -/
def Covers (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (vms : Setup → World → Machine α S) (event : Event full R) :=
  ∀ a z, (∃ w, event a w z) → ∃ q : Application α k, ∃ env : Interface α S,
    env.Laws cfg (key a) obj a q (vms a) ∧ wrong q.claim ∧
    ∀ w, event a w z → q.success (vms a w)

namespace Covers
variable (proof : Covers cfg key obj vms event)
include proof

theorem compile :
    ∃ p : Setup → Output full R → ReaderPair α, covered cfg key
      (Submission.checks key fun a z => (p a z).submit cfg obj a) event := by
  have select : ∀ a z, ∃ p : ReaderPair α, ∀ w, event a w z →
      ∃ claim, (p.submit cfg obj a).accepts cfg (key a) a w claim ∧ wrong claim := by
    intro a z
    by_cases someRun : ∃ w, event a w z
    · obtain ⟨q,env,laws,bad,all⟩ := proof a z someRun
      exact ⟨env.drivers (key a) a (vms a) q full,fun w won =>
        ⟨q.claim,laws.accepts (all w won),bad⟩⟩
    exact ⟨inactive,fun w won => (someRun ⟨w,won⟩).elim⟩
  let p := fun a z => (select a z).choose
  refine ⟨p,?_⟩
  intro a w z win
  exact Submission.covered cfg key (fun a z => (p a z).submit cfg obj a) full_limit
    a w z ((select a z).choose_spec w win)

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

end Covers
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
