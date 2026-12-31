module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSource

@[expose] public section
/-! Security for the event observed at the extracted public verifier roots. A partial decoder may reject arbitrary measured outputs. The two reader programs are functions of the setup and measured output alone. -/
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

structure Game (L k : ℕ) (α S R : Type) where
  decode : Setup → Output L R → Option (Application α k)
  verifier : Setup → World → Machine α S

namespace Game
variable (g : Game L k α S R)

def failure : ByteOracle.Xof.Event L R := fun a w z =>
  ∃ q, g.decode a z = some q ∧ q.success (g.verifier a w) ∧ wrong q.claim

def Models (cfg : Suite l r) (key : Setup → HayateStatementWords.Key)
    (obj : Setup → Bool → Value α) (program : Setup → Output L R → Drivers L α D E) :=
  ∀ a w z q, g.decode a z = some q → q.success (g.verifier a w) →
    Interpreted cfg (key a) obj a w (program a z) q (g.verifier a w)

variable {g} (ok : g.Models cfg key obj program)
    (limit : 2^27+L < lengthLimit)
include ok limit

theorem Models.covered :
    ByteOracle.Xof.Deferred.Packed.After.covered cfg key
      (Submission.checks key fun a z => (program a z).submit cfg obj a) g.failure := by
  intro a w z h
  obtain ⟨q,parsed,success,bad⟩ := h
  exact Submission.covered cfg key (fun a z => (program a z).submit cfg obj a) limit a w z
    ⟨q.claim,(ok a w z q parsed success).accepts limit success,bad⟩

variable [Fintype R] [DecidableEq R] (adv : Setup → Long L n R) (q : ℕ)
    (hq : q ≤ 2^64)
include hq

theorem Models.envelope :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (g.failure a w)
      (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded_envelope cfg key _ adv q limit hq
    (ok.covered limit)

theorem Models.sound : risk adv q g.failure ≤ 1 / (2:ℝ)^128 :=
  ByteOracle.Xof.Deferred.Packed.After.unbounded cfg key _ adv q limit hq (ok.covered limit)

end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
