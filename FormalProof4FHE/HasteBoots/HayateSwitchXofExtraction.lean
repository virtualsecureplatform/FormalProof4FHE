module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofBinding

@[expose] public section
/-! The experiment samples one shared byte world. The simulator
samples the same continuation law, then instruments the uniform table
game. Its decision procedure is independent of the selection predicate.
The missing mass is an explicit event on the measured database. -/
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
    (submit : ∀ a, Output L R → Option (Decoded a))
    (check : Setup → Output L R → Prop)


def accepted (q : ℕ) :=
  mean fun a => chance (p a) q (fun e t z =>
    Extraction.success (tails a) e (submit a) t z ∧ check a z)

def extracted (q : ℕ) :=
  ∫ w, Extraction.extracted (game p (suffix L k w)) tails (fun _ => extra w) submit check q ∂law

def missed (q : ℕ) :=
  ∫ w, Extraction.missed (game p (suffix L k w)) tails (fun _ => extra w) submit check q ∂law

theorem accepted_eq :
    accepted p tails submit check q =
      ∫ w, Extraction.accepted (game p (suffix L k w)) tails (fun _ => extra w) submit check q ∂law :=
  setup_eq q p (fun a e t z => Extraction.success (tails a) e (submit a) t z ∧ check a z)

theorem partition :
    accepted p tails submit check q - extracted p tails submit check q =
      missed p tails submit check q := by
  rw [accepted_eq,extracted,missed]
  refine (int_sub _ (measurable_suffix L k)
    (fun u => Extraction.accepted (game p u) tails (fun _ => u.2) submit check q)
    (fun u => Extraction.extracted (game p u) tails (fun _ => u.2) submit check q)).trans ?_
  simp only [Extraction.loss_eq]
  rfl

theorem below :
    extracted p tails submit check q ≤ accepted p tails submit check q := by
  rw [accepted_eq,extracted]
  exact integral_mono
    (int _ (measurable_suffix L k)
      (fun u => Extraction.extracted (game p u) tails (fun _ => u.2) submit check q))
    (int _ (measurable_suffix L k)
      (fun u => Extraction.accepted (game p u) tails (fun _ => u.2) submit check q))
    (fun w => Extraction.below _ _ _ _ _)

theorem extraction_bound (size : ∀ a, Size.Proper (tails a)) (le : q+23611 ≤ 2^64+2^40) :
    missed p tails submit check q ≤ 6 / (2:ℝ)^268 + charge (2*(q+23611)) :=
  int_le _ (measurable_suffix L k)
    (fun u => Extraction.missed (game p u) tails (fun _ => u.2) submit check q)
    (fun _ => Extraction.bound _ _ _ _ _ size le)

theorem extraction_pq (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    missed p tails submit check q ≤ 1 / (2:ℝ)^129 :=
  (extraction_bound p tails submit check (q := q) size (by omega)).trans (double (by omega))

theorem gap (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    0 ≤ accepted p tails submit check q - extracted p tails submit check q ∧
    accepted p tails submit check q - extracted p tails submit check q ≤ 1 / (2:ℝ)^129 :=
  ⟨sub_nonneg.mpr (below _ _ _ _), (partition p tails submit check).le.trans
    (extraction_pq p tails submit check size le)⟩


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
