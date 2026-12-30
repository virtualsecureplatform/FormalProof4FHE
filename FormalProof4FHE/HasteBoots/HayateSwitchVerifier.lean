module
public import FormalProof4FHE.HasteBoots.HayateSwitchTrueVerifier

@[expose] public section
/-! Receipt-based extraction for arbitrary accepted projected proofs at the
two live schedules. The true experiment runs the verifier with the
random function. All log and challenge counts for the returned receipt
are internal to the proof. The query budget includes the verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] (enc : X ↪ Bytes)
    (p : Setup → Joint X B) (tails : Setup → SetupTail)
    (output : Setup → Visible X B → Receipt)
    (choose : ∀ a : Setup, Coins → Visible X B → Instance a)


def realVerified (q : ℕ) :=
  mean fun a => chance (p a) q (realRun enc (tails a) (output a) (choose a))

def measuredRecovery (q : ℕ) :=
  mean fun a => HayateLogTransfer.observed (p a) q
    (recoverRun enc (tails a) (output a) (choose a))

theorem verifier_bound (hq : q ≤ 2 * (2^64+2^40)) :
    realVerified enc p tails output choose q ≤ measuredRecovery enc p tails output choose q +
      (6 / (2:ℝ)^268 + charge q) := by
  let test := fun a => recordedRun enc (tails a) (output a) (choose a)
  let out := fun a => book enc (output a)
  have same : realVerified enc p tails output choose q = realMass p out test q := by
    unfold realVerified realMass
    simp only [from_receipt]
    rfl
  rw [same]
  refine (extraction enc p tails out test hq).trans (add_le_add_left ?_ _)
  refine HayateAverage.mono fun a => HayateAverage.mono fun f => HayateWave.mono ?_ _
  exact fun _ h => from_measurement enc (tails a) (output a) (choose a) h

theorem verifier_pq (hq : q ≤ 2^64+2^40) :
    realVerified enc p tails output choose q ≤
      measuredRecovery enc p tails output choose q + 1 / (2:ℝ)^131 :=
  (verifier_bound enc p tails output choose (q := q) (by omega)).trans
    (add_le_add_right (ordinary hq) _)

theorem verifier_double (hq : q ≤ 2 * (2^64+2^40)) :
    realVerified enc p tails output choose q ≤
      measuredRecovery enc p tails output choose q + 1 / (2:ℝ)^129 :=
  (verifier_bound enc p tails output choose hq).trans (add_le_add_right (double hq) _)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
