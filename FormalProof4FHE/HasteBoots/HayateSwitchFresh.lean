module
public import FormalProof4FHE.HasteBoots.HayateSwitchIndependent
public import FormalProof4FHE.HasteBoots.HayateSwitchXofSecurity

@[expose] public section
/-! Generate the entire setup from an independent stream, disclose
it to the prover, then execute against the shared byte world. The measured
database experiment uses exactly the same setup distribution. -/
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

open Honest (Case)
open Parameters (generate)
variable (p : Setup → Prover L k R)


def fresh (event : Event L R) (q : ℕ) :=
  ∫ y, ∫ w, mass (cut (event (generate y) w)
    (run (p (generate y)) (oracle L k w) q)) ∂law ∂law

theorem fresh_eq (event : Event L R) (q : ℕ) : fresh p event q = play p event q :=
  Parameters.uniform (fun a => ∫ w, mass (cut (event a w)
    (run (p a) (oracle L k w) q)) ∂law)

theorem fresh_binding (send : ∀ a, Output L R → Option (Case a)) (le : q ≤ 2^64) :
    fresh p (wrong send) q ≤ 1 / (2:ℝ)^129 := by
  rw [fresh_eq]
  exact binding p send le

variable (send : ∀ a, Output L R → Option (Decoded a)) (test : Setup → Output L R → Prop)

def recover (q : ℕ) :=
  ∫ y, ∫ w, Extraction.extractAt q (Parameters.tail (generate y)) (extra w)
    (send (generate y)) (short (p (generate y)) (suffix L k w)) (test (generate y)) ∂law ∂law

theorem recover_eq (q : ℕ) :
    recover p send test q = extracted p Parameters.tail send test q := by
  let f := fun a (u : Tails L k) => Extraction.extractAt q (Parameters.tail a) u.2
    (send a) (short (p a) u) (test a)
  exact (Parameters.uniform (fun a => ∫ w, f a (suffix L k w) ∂law)).trans
    (average_int _ (measurable_suffix L k) f)

theorem fresh_extraction (le : q ≤ 2^64) :
    0 ≤ fresh p (selected send test) q - recover p send test q ∧
    fresh p (selected send test) q - recover p send test q ≤ 1 / (2:ℝ)^129 := by
  rw [fresh_eq,recover_eq]
  exact extraction p send test le


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
