module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSemantics

@[expose] public section
/-! A full-domain PBS bound without a supplied reader. The interpretation can depend on the measured output. Its determinism law compares runs in different byte worlds. -/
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
open Submission (full)
variable (g : Game full k α S R)

def Registered (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) :=
  ∀ a z q, g.decode a z = some q →
    ∃ env : Interface α S, env.Laws cfg (key a) obj a q (g.verifier a)

abbrev ReaderPair (α : Type) :=
  Drivers full α (Observations.Record α) (Observations.Record α)

def inactive : ReaderPair α where
  ctx := ⟨0,0⟩
  first := fun _ => Observations.reader full (fun _ => none)
  second := fun _ _ => Observations.reader full (fun _ => none)

variable {g} (reg : g.Registered cfg key obj)
include reg

theorem Registered.compile : ∃ p : Setup → Output full R → ReaderPair α, g.Models cfg key obj p := by
  have select : ∀ a z, ∃ p : ReaderPair α, ∀ w q, g.decode a z = some q →
      q.success (g.verifier a w) → Interpreted cfg (key a) obj a w p q (g.verifier a w) := by
    intro a z
    cases eq : g.decode a z with
    | none => exact ⟨inactive,by simp⟩
    | some q =>
      obtain ⟨env,laws⟩ := reg a z q eq
      refine ⟨env.drivers (key a) a (g.verifier a) q full,?_⟩
      intro w q' same accepted
      cases Option.some.inj same
      exact laws.interpreted accepted
  exact ⟨fun a z => (select a z).choose,fun a w z => (select a z).choose_spec w⟩

variable [Fintype R] [DecidableEq R] (adv : Setup → Long full n R) (q : ℕ) (hq : q ≤ 2^64)
include hq

theorem Registered.envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (g.failure a w)
      (HayateWide.Reversible.run (adv a) (oracle full n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  reg.compile.choose_spec.envelope Submission.full_limit adv q hq

theorem Registered.sound : risk adv q g.failure ≤ 1 / (2:ℝ)^128 :=
  reg.compile.choose_spec.full_domain adv q hq

end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
