module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofAll

@[expose] public section
/-! Full-world bounds for the projected schedules. No input-size,
receipt, collision-freeness, or setup-goodness premise remains.
The only numerical premise of the concrete statements is the query budget. -/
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
variable (p : Setup → Prover L k R)


abbrev Event (L : ℕ) (R : Type) := Setup → World → Output L R → Prop

def play (event : Event L R) (q : ℕ) :=
  mean fun a => ∫ w, mass (cut (event a w) (run (p a) (oracle L k w) q)) ∂law

def wrong (send : ∀ a, Output L R → Option (Case a)) : Event L R :=
  fun a w z => ∃ c s, send a z = some c ∧ incorrect w c s

theorem wrong_eq (send : ∀ a, Output L R → Option (Case a)) (q : ℕ) :
    play p (wrong send) q = falseOpening p Parameters.tail send q := by
  have eq : wrong send = fun a w =>
      Binding.falseOpening (Parameters.tail a) (extra w) (send a) (table L w) := by
    funext a w z
    simp only [wrong,incorrect_iff w L,Binding.falseOpening,api,coins]
    rfl
  rw [eq]
  rfl

theorem binding (send : ∀ a, Output L R → Option (Case a)) (le : q ≤ 2^64) :
    play p (wrong send) q ≤ 1 / (2:ℝ)^129 := by
  rw [wrong_eq]
  exact binding_pq _ _ _ Parameters.proper le

variable (send : ∀ a, Output L R → Option (Decoded a)) (test : Setup → Output L R → Prop)

def selected : Event L R :=
  fun a w z => (∃ pf s, send a z = some pf ∧ accepts w pf s) ∧ test a z

theorem selected_eq (q : ℕ) :
    play p (selected send test) q = accepted p Parameters.tail send test q := by
  have eq : selected send test = fun a w z =>
      Extraction.success (Parameters.tail a) (extra w) (send a) (table L w) z ∧ test a z := by
    funext a w z
    simp only [selected,accepts_iff w L,Extraction.success,api,coins]
  rw [eq]
  rfl

theorem measured (q : ℕ) :
    play p (selected send test) q - extracted p Parameters.tail send test q =
      missed p Parameters.tail send test q := by
  rw [selected_eq,partition]

theorem extraction (le : q ≤ 2^64) :
    0 ≤ play p (selected send test) q - extracted p Parameters.tail send test q ∧
    play p (selected send test) q - extracted p Parameters.tail send test q ≤
      1 / (2:ℝ)^129 := by
  rw [selected_eq]
  exact gap _ _ _ _ Parameters.proper le


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
