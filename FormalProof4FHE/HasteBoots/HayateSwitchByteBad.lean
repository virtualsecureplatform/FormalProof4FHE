module
public import FormalProof4FHE.HasteBoots.HayateSwitchByteOracle

@[expose] public section
/-! Apply the joint-table theorem to an arbitrary reversible
single-oracle circuit. Condition on the unused suffixes of digest responses
and then average them back in the original experiment. -/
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

abbrev Adversary (L : ℕ) (R : Type) [Fintype R] [DecidableEq R] :=
  Circuit Digest (Other L) Response R
abbrev Output (L : ℕ) (R : Type) := Work Digest (Other L) R

namespace Binding
open Honest

variable (rest : SetupTail) (extra : Extra)

def bad (a : Setup) (t : Table L) (r : Receipt) :=
  let I := reader L extra
  ∃ c : Case a, executed (enc L) rest r (I.api t) (I.coins t) c ∧
    ¬c.correct (I.api t) (I.coins t) rest

def publicEq (D X Y R : Type) [DecidableEq D] [DecidableEq X] [DecidableEq Y] [DecidableEq R] :
    DecidableEq (HayateWide.Registers D X Y R) := inferInstance

theorem audited (p : Adversary L R) (output : Output L R → Receipt)
    (ok : Good liveRoots a) (le : q ≤ 2^64+2^40) :
    probability p q (fun t z => bad rest extra a t (output z)) ≤ charge (2*q) := by
  rw [HayateWide.Reversible.measure,HayateWide.measured _ divide]
  refine HayateAverage.le fun suffix => ?_
  let _ := publicEq Digest (Other L) Response R
  let view := fun z : HayateWide.State Digest (Other L) Response R =>
    output (HayateWide.Reversible.keep z.2)
  let sim := HayateWide.simulate (HayateWide.Reversible.simulate p) divide suffix
  refine le_trans ?_ (good_bound (enc L) rest view sim (q := 2*q) (by omega) ok)
  refine HayateLogTransfer.mono sim (2*q) ?_
  intro f h z b
  simp only [HayateWide.lift,bad,combined,combined_feed] at b
  obtain ⟨c,pass,fail⟩ := b
  exact ⟨c,continuation extra f,pass,fail⟩

end Binding


end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
