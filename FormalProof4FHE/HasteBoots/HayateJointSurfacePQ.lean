module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSecurity

@[expose] public section
/-! The registered one-gate and multi-gate source bounds for the full u64 input domain. The version applies to the actual accepted caller, including the two public v17 wrappers. -/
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
variable [Fintype R] [DecidableEq R] {g : Game full k α S R}
    {drive : Setup → Output full R → Drivers full α D E}
    (adv : Setup → Long full n R) (q : ℕ)

theorem Models.full_domain (h : g.Models cfg key obj drive) (hq : q ≤ 2^64) :
    risk adv q g.failure ≤ 1 / (2:ℝ)^128 :=
  h.sound full_limit adv q hq

theorem one16 (d f : ℕ) {game : Game full 1 α S R}
    (h : game.Models (Suite.one16 d f) key obj drive) (hq : q ≤ 2^64) :
    risk adv q game.failure ≤ 1 / (2:ℝ)^128 :=
  h.full_domain adv q hq

theorem protocol16 (batch : HayateNative.Batch) (d f : ℕ) {game : Game full batch.gates α S R}
    (h : game.Models (Suite.protocol16 batch d f) key obj drive) (hq : q ≤ 2^64) :
    risk adv q game.failure ≤ 1 / (2:ℝ)^128 :=
  h.full_domain adv q hq

theorem one17 (d f : ℕ) {game : Game full 1 α S R}
    (h : game.Models (Suite.one17 d f) key obj drive) (hq : q ≤ 2^64) :
    risk adv q game.failure ≤ 1 / (2:ℝ)^128 :=
  h.full_domain adv q hq

theorem protocol17 (batch : HayateNative.Batch) (d f : ℕ) {game : Game full batch.gates α S R}
    (h : game.Models (Suite.protocol17 batch d f) key obj drive) (hq : q ≤ 2^64) :
    risk adv q game.failure ≤ 1 / (2:ℝ)^128 :=
  h.full_domain adv q hq

end Game

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
