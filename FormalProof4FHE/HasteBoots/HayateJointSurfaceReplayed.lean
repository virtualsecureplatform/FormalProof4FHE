module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRecorded

@[expose] public section
/-! The public bound for replay of selected raw executions. Quantify over the reader pair before the world and recover the claim after the actual execution. -/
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

/-- The reader pair is chosen before the byte world. The claim is local
to a winning execution. No agreement on the witness of a bad output is
needed across worlds. -/
def Replayed (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (event : Event full R) :=
  ∀ a z, (∃ w, event a w z) → ∃ p : ReaderPair α, ∀ w, event a w z →
    ∃ claim, (p.submit cfg obj a).accepts cfg (key a) a w claim ∧ wrong claim

namespace Replayed
variable (proof : Replayed cfg key obj event)
include proof

theorem compile :
    ∃ p : Setup → Output full R → ReaderPair α, covered cfg key
      (Submission.checks key fun a z => (p a z).submit cfg obj a) event := by
  have select : ∀ a z, ∃ p : ReaderPair α, ∀ w, event a w z →
      ∃ claim, (p.submit cfg obj a).accepts cfg (key a) a w claim ∧ wrong claim := by
    intro a z
    by_cases wins : ∃ w, event a w z
    · exact proof a z wins
    exact ⟨inactive,fun w h => (wins ⟨w,h⟩).elim⟩
  let p := fun a z => (select a z).choose
  refine ⟨p,?_⟩
  intro a w z win
  exact Submission.covered cfg key (fun a z => (p a z).submit cfg obj a) full_limit
    a w z ((select a z).choose_spec w win)

theorem restrict {other : Event full R} (subset : ∀ a w z, other a w z → event a w z) :
    Replayed cfg key obj other := by
  rintro a z ⟨w,h⟩
  obtain ⟨p,hp⟩ := proof a z ⟨w,subset _ _ _ h⟩
  exact ⟨p,fun y ok => hp y (subset _ _ _ ok)⟩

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

end Replayed
end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
