module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofQuery
public import FormalProof4FHE.HasteBoots.HayateSwitchXofMean

@[expose] public section
/-! Disintegrate the real run into finite uniform games. The
verifier may use a continuation correlated with the prover's long query.
Both are determined by the same fixed tail in each game. -/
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


abbrev Test (L : ℕ) (R : Type) := Extra → Table L → Output L R → Prop

variable (p : Prover L k R) (q : ℕ) (test : Test L R)

def outcome (w : World) : ℝ :=
  mass (cut (test (extra w) (table L w)) (run p (oracle L k w) q))

def chance := ∫ w, outcome p q test w ∂law

def conditional (u : Tails L k) (t : Table L) : ℝ :=
  mass (cut (test u.2 t) (run (short p u) t q))

theorem outcome_eq (w : World) :
    outcome p q test w = conditional p q test (suffix L k w) (table L w) := by
  rw [conditional,run_eq]
  rfl

theorem integrable_outcome : Integrable (outcome p q test) law := by
  rw [funext (outcome_eq p q test)]
  exact integrable _ (measurable_suffix L k) _

theorem chance_eq :
    chance p q test =
      ∫ w, probability (short p (suffix L k w)) q (test (extra w)) ∂law := by
  rw [chance,funext (outcome_eq p q test)]
  exact disintegrate _ (measurable_suffix L k) (conditional p q test) (suffix_eq L k)

theorem setup_eq (p : Setup → Prover L k R) (test : Setup → Test L R) :
    (mean fun a => chance (p a) q (test a)) =
      ∫ w, mean (fun a => probability (short (p a) (suffix L k w)) q
        (test a (extra w))) ∂law := by
  simp only [chance_eq]
  exact average_int _ (measurable_suffix L k)
    (fun a u => probability (short (p a) u) q (test a u.2))


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
