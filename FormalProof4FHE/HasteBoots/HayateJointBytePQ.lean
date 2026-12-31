module
public import FormalProof4FHE.HasteBoots.HayateJointReversible
public import FormalProof4FHE.HasteBoots.HayateJointAddresses

@[expose] public section
/-! PQ128 for the registered joint PBS verifier with a single
bounded byte domain. Each query may use an arbitrary reversible action,
including XOR of a response prefix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire (Bytes)
open Wire.Registry (shakeInput)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame Valid encodeMany decodeAll)
open HayateWire (contents)
open NativeTranscript (utf8)
open Wire.Replay.Single (Other)
open HayateDesign (Setup)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace ByteOracle
variable {L : ℕ}

open Circuit.Replay (Judge Rotation Key Spec)
open Circuit.Replay.Reversible (Output)
open Wire.Replay (SetupTail)
open PublicCoin (Response)

variable {k : ℕ} {m : Rotation k} {s : Key k} {R : Type} [Fintype R] [DecidableEq R]

abbrev Prover (L : ℕ) (R : Type) [Fintype R] [DecidableEq R] :=
  HayateWide.Reversible.Circuit (Experiment.Address (Outer L)) (Hash L) Response R

abbrev Monitor (L : ℕ) (R : Type) (a : Setup) (m : Rotation k) (s : Key k) :=
  Judge (Outer L) (Hash L) (Output (Outer L) (Hash L) R) a m s

variable (adv : Setup → Prover L R) (tail : Setup → SetupTail)
    (out : ∀ a : Setup, Monitor L R a m s) (dense q : ℕ)

def failure := Circuit.Replay.Reversible.risk (enc L) tail out adv q dense
def extractionFailure := Circuit.Replay.Reversible.missing (enc L) tail out adv q dense

theorem pq128 (hq : q ≤ 2^64+2^40) :
    failure adv tail out dense q ≤ 1 / (2:ℝ)^128 ∧
    extractionFailure adv tail out dense q ≤ 1 / (2:ℝ)^128 :=
  Circuit.Replay.Reversible.pq128 (enc L) tail out adv q hq

theorem protocol16 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, Monitor L R a (Spec.fused b g) (Spec.switching b h .fused))
    (hq : q ≤ 2^64+2^40) :
    failure adv tail v dense q ≤ 1 / (2:ℝ)^128 ∧
    extractionFailure adv tail v dense q ≤ 1 / (2:ℝ)^128 := pq128 adv tail v dense q hq

theorem protocol17 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, Monitor L R a (Spec.prefixed b g) (Spec.switching b h .prefixed))
    (hq : q ≤ 2^64+2^40) :
    failure adv tail v dense q ≤ 1 / (2:ℝ)^128 ∧
    extractionFailure adv tail v dense q ≤ 1 / (2:ℝ)^128 := pq128 adv tail v dense q hq

theorem one16 (g h : ℕ)
    (v : ∀ a, Monitor L R a (Spec.single16 g) (Spec.singleSwitch h .fused))
    (hq : q ≤ 2^64+2^40) :
    failure adv tail v dense q ≤ 1 / (2:ℝ)^128 ∧
    extractionFailure adv tail v dense q ≤ 1 / (2:ℝ)^128 := pq128 adv tail v dense q hq

theorem one17 (g h : ℕ)
    (v : ∀ a, Monitor L R a (Spec.single17 g) (Spec.singleSwitch h .prefixed))
    (hq : q ≤ 2^64+2^40) :
    failure adv tail v dense q ≤ 1 / (2:ℝ)^128 ∧
    extractionFailure adv tail v dense q ≤ 1 / (2:ℝ)^128 := pq128 adv tail v dense q hq

end ByteOracle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
