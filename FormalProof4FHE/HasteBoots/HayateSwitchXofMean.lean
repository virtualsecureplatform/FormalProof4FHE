module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofLaw

@[expose] public section
/-! Finite decisions on the continuation can be averaged in either
order with a public setup drawn independently of the byte oracle. -/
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


variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (g : World → S) (mg : Measurable g)

include mg in
theorem int (f : S → ℝ) : Integrable (fun w => f (g w)) law := by
  have h : Integrable f (law.map g) := Integrable.of_finite
  exact h.comp_measurable mg

include mg in
theorem average_int {A : Type} [Fintype A] (f : A → S → ℝ) :
    (mean fun a => ∫ w, f a (g w) ∂law) =
      ∫ w, mean (fun a => f a (g w)) ∂law := by
  unfold mean
  rw [integral_div,integral_finsetSum _ (f := fun a w => f a (g w)) (fun a _ => int g mg (f a))]

include mg in
theorem int_le (f : S → ℝ) {c : ℝ} (h : ∀ u, f u ≤ c) :
    (∫ w, f (g w) ∂law) ≤ c := by
  have le := integral_mono (int g mg f) (integrable_const c) (fun w => h (g w))
  simpa only [integral_const,probReal_univ,one_smul] using le

include mg in
theorem int_sub (f h : S → ℝ) :
    (∫ w, f (g w) ∂law) - (∫ w, h (g w) ∂law) =
      ∫ w, (f (g w) - h (g w)) ∂law :=
  (integral_sub (int g mg f) (int g mg h)).symm


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
