module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofExtraction
public import FormalProof4FHE.HasteBoots.HayateSwitchHonestAgain
public import FormalProof4FHE.HasteBoots.HayateSwitchParameters

@[expose] public section
/-! Define the verifier on the whole byte world without a length
test or an address partition. Prove both directions of the acceptance
correspondence with the finite table for each fixed world. -/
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

open Registry (shakeInput)
open Honest (Case)
open Parameters (proper)
variable (w : World) {s : Cursor}


def hash (w : World) : Hash := fun x => InputIndexedOracle.block w x 0 64

def feed (w : World) : Feed :=
  Packed.stream (tail w) (fun d => InputIndexedOracle.block w (shakeInput d) 0 (responseWords*8))

theorem feed_eq (L : ℕ) : feed w = coins L w := by
  change Packed.stream _ _ = Packed.stream (tail w) (draws (table L w))
  apply congrArg (Packed.stream (tail w))
  funext d j
  simp only [draws,table,inl,InputIndexedOracle.block,Nat.zero_add]

def api (L : ℕ) (w : World) := (reader L (extra w)).api (table L w)

theorem same (range : s.inRange (enc L)) :
    EqualOn (hash w) (api L w).hash s.queries := by
  intro k hk
  obtain ⟨x,rfl⟩ := range _ hk
  exact digest w x

theorem reverse (range : s.inRange (enc L)) :
    EqualOn (api L w).hash (hash w) s.queries :=
  fun k hk => (same w range k hk).symm

def accepts (pf : Decoded a) (s : Cursor) :=
  pf.verify (backend (hash w)) (feed w) (Parameters.tail a) = .done s

theorem accepts_iff (L : ℕ) (pf : Decoded a) (s : Cursor) :
    accepts w pf s ↔ pf.verify (api L w) (coins L w) (Parameters.tail a) = .done s := by
  rw [accepts,feed_eq w L]
  constructor
  · intro done
    exact Decoded.rerun done (same w (covered L (proper a) done))
  intro done
  exact Decoded.rerun done (reverse w (covered L (proper a) done))

def incorrect (c : Case a) (s : Cursor) :=
  accepts w c.proof s ∧ c.rooted (hash w) ∧
    ¬c.correct (backend (hash w)) (feed w) (Parameters.tail a)

theorem incorrect_iff (L : ℕ) (c : Case a) (s : Cursor) :
    incorrect w c s ↔
      c.proof.verify (api L w) (coins L w) (Parameters.tail a) = .done s ∧
      c.rooted (api L w).hash ∧ ¬c.correct (api L w) (coins L w) (Parameters.tail a) := by
  rw [incorrect,← accepts_iff]
  refine and_congr_right fun done => ?_
  have h := same w (full_range (c := c) L (proper a) done)
  have first := Case.correct_again (alt := api L w) (c := c) done h.left
  rw [Case.rooted_again (c := c) h.right,← feed_eq,first]


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
