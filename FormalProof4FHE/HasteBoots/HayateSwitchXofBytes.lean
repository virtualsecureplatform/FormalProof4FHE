module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofFields

@[expose] public section
/-! The digest and the low-bit draws use literal prefixes of the same
byte-indexed oracle. Sorting and duplicate removal follow the native request. -/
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


open NativeIndexRequest (typedDraws ordered)
open Registry (shakeInput)

theorem digest (w : World) (x : Other L) :
    (reader L (extra w)).hash (table L w) (enc L x) = InputIndexedOracle.block w (enc L x) 0 64 := by
  rw [digest_at]
  funext i
  rw [Single.leading]
  simp only [table,inr,InputIndexedOracle.block,Nat.zero_add,Fin.val_castAdd]

variable (L : ℕ) (w : World) (d : Digest) (t n b : ℕ) (num : t ≤ responseWords)
    (eq : n = 2^b) (bits : b ≤ 64)

def indices : Fin t → Fin n :=
  fun j => Fin.cast eq.symm (typedDraws b t (InputIndexedOracle.block w (shakeInput d) 0 (t*8)) j)

theorem draw :
    (coins L w).get (drawSampler t n b num eq bits).read d =
      some (indices w d t n b eq) := by
  apply Feed.early
  rw [drawSampler_val]
  have h : HayateQuantumFold.firstBytes num ((coins L w).first d) =
      InputIndexedOracle.block w (shakeInput d) 0 (t*8) := by
    change HayateQuantumFold.firstBytes num (table L w (.inl d)) = _
    funext i
    simp only [HayateQuantumFold.firstBytes,table,inl,InputIndexedOracle.block,Nat.zero_add,Fin.val_castLE]
  rw [h]
  rfl

theorem sorted :
    Wire.positions (indices w d t n b eq) =
      NativeIndexRequest.distinct (ordered n t (InputIndexedOracle.bytes w (shakeInput d) 0 (t*8))) := by
  subst n
  rw [InputIndexedOracle.bytes,NativeIndexRequest.ordered_ofFn,
    NativeIndexRequest.distinct_eq_mergeSort]
  rfl


end Xof

end Single


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
