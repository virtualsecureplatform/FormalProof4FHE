module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteSound

@[expose] public section
/-! Soundness with uniform independent projection weights, a
measured submission and one full-response reversible random oracle. All
the private gates and the choice of decoder may depend on the setup. -/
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


theorem unit (p : Adversary L R) (e : Table L → Output L R → Prop) :
    probability p q e ≤ 1 := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide]
  let _ := Binding.publicEq Digest (Other L) Response R
  exact HayateAverage.le fun _ => Replay.unit _ _

namespace Binding
open Honest

variable (p : Setup → Adversary L R) (tails : Setup → SetupTail)
    (extra : Setup → Extra) (submit : ∀ a, Output L R → Option (Case a))

def risk (q : ℕ) :=
  mean fun a => probability (p a) q (falseOpening (tails a) (extra a) (submit a))

theorem bound (size : ∀ a, Size.Proper (tails a)) (le : q + 4217913 ≤ 2^64+2^40) :
    risk p tails extra submit q ≤ 6 / (2:ℝ)^268 + charge (2*(q+4217913)) :=
  average (checked_setup liveRoots liveHalf)
    (by unfold charge searchCost HayateQueryCosts.mult overhead; positivity)
    _ (fun a => Single.unit (p a) _)
    (fun a ok => sound (tails a) (extra a) (submit a) (p a) ok (size a) le)

theorem pq (size : ∀ a, Size.Proper (tails a)) (le : q ≤ 2^64) :
    risk p tails extra submit q ≤ 1 / (2:ℝ)^129 :=
  (bound p tails extra submit (q := q) size (by omega)).trans (double (by omega))

end Binding

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
