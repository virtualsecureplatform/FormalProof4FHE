module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofChance

@[expose] public section
/-! Binding for the projected verifier in the input-indexed
infinite byte experiment. The measured output may choose its own
original table, role, proof, and commitment. -/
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
open HayateClean (Work)
open HayateWide (Reads)
open HayateWire (contents)

namespace Single

namespace Xof
open InputIndexedOracle (World Coordinate law shake)
open HayateSplice (splice)
open MeasureTheory
open HayateWave (mass cut)
open HayateTape (Word)
variable {L k : ℕ}

open HayateWide.Reversible (Circuit run probability)
variable {R : Type} [Fintype R] [DecidableEq R]

variable (p : Setup → Prover L k R) (tails : Setup → SetupTail)

open Honest
variable (submit : ∀ a, Output L R → Option (Case a))


def game (u : Tails L k) := fun a => short (p a) u

def falseOpening (q : ℕ) :=
  mean fun a => chance (p a) q (fun e => Binding.falseOpening (tails a) e (submit a))

theorem false_eq :
    falseOpening p tails submit q =
      ∫ w, Binding.risk (game p (suffix L k w)) tails (fun _ => extra w) submit q ∂law :=
  setup_eq q p (fun a e => Binding.falseOpening (tails a) e (submit a))

theorem binding_bound (size : ∀ a, Size.Proper (tails a)) (le : q + 4217913 ≤ 2^64+2^40) :
    falseOpening p tails submit q ≤ 6 / (2:ℝ)^268 + charge (2*(q+4217913)) := by
  rw [false_eq]
  exact int_le _ (measurable_suffix L k)
    (fun u => Binding.risk (game p u) tails (fun _ => u.2) submit q)
    (fun u => Binding.bound _ _ _ _ size le)

theorem binding_pq (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    falseOpening p tails submit q ≤ 1 / (2:ℝ)^129 :=
  (binding_bound p tails submit (q := q) size (by omega)).trans (double (by omega))


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
