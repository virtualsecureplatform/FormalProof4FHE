module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteLoss

@[expose] public section
/-! End-to-end decoded opening theorem against a reversible
single-oracle prover. The experiment starts with its measured output.
The prover supplies neither a receipt nor a first oracle word. The same
simulator works for every selected subset of the output distribution. -/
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

open HayateWide.Reversible (Circuit probability Realized)
variable {L : ℕ} {R : Type} [Fintype R] [DecidableEq R]

namespace Extraction
open HayateWave (Wave cut mass)

variable (p : Setup → Adversary L R) (tails : Setup → SetupTail)
    (extra : Setup → Extra) (submit : ∀ a, Output L R → Option (Decoded a))
    (check : Setup → Output L R → Prop)

def accepted (q : ℕ) :=
  mean fun a => acceptedAt (tails a) (extra a) (submit a) (p a) q (check a)

def extracted (q : ℕ) :=
  mean fun a => extractAt q (tails a) (extra a) (submit a) (p a) (check a)

def missed (q : ℕ) :=
  mean fun a => missedAt (tails a) (extra a) (submit a) (p a) q (check a)

theorem partition (q : ℕ) :
    accepted p tails extra submit check q =
      extracted p tails extra submit check q + missed p tails extra submit check q := by
  unfold accepted extracted missed
  rw [← HayateAverage.add]
  exact congrArg mean (funext fun _ => identity _ _ _ _ _ _)

theorem loss_eq :
    accepted p tails extra submit check q - extracted p tails extra submit check q =
      missed p tails extra submit check q := by
  rw [partition,add_sub_cancel_left]

theorem below :
    extracted p tails extra submit check q ≤ accepted p tails extra submit check q :=
  HayateAverage.mono fun a => extracts_le q (tails a) (extra a) (submit a) (p a) (check a)

theorem bound (size : ∀ a, Size.Proper (tails a)) (le : q+23611 ≤ 2^64+2^40) :
    missed p tails extra submit check q ≤ 6 / (2:ℝ)^268 + charge (2*(q+23611)) := by
  refine average (checked_setup liveRoots liveHalf)
    (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity) _ ?_ ?_
  · intro a
    have all : acceptedAt (tails a) (extra a) (submit a) (p a) q (check a) ≤ 1 :=
      Single.unit _ _
    rw [identity] at all
    exact (le_add_of_nonneg_left
      (nonneg (tails a) (extra a) (submit a) (p a) q (check a))).trans all
  intro a ok
  have h := loss (tails a) (extra a) (submit a) (p a) q (check a) (size a) ok le
  rwa [identity,add_sub_cancel_left] at h

theorem pq (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    missed p tails extra submit check q ≤ 1 / (2:ℝ)^129 :=
  (bound p tails extra submit check (q := q) size (by omega)).trans (double (by omega))

theorem gap (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    0 ≤ accepted p tails extra submit check q - extracted p tails extra submit check q ∧
    accepted p tails extra submit check q - extracted p tails extra submit check q ≤
      1 / (2:ℝ)^129 :=
  ⟨sub_nonneg.mpr (below _ _ _ _ _),loss_eq (q := q) p tails extra submit check |>.le.trans
    (pq p tails extra submit check size le)⟩


end Extraction

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
