module
public import FormalProof4FHE.HasteBoots.HayateJointNativeKept

@[expose] public section
/-! The classical child starts with a zero-length extension
request. Its basis, request and receipt are part of the seed input,
even though it contributes no scalar challenge. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 finishField)
open HayateRustChannel (Reader reply prompted request)
open HayateReply (Available)
open HayateQuantumFold (scalar)
open NativeFieldVector (State)
open HayateRustBatch (channel gamma rho variableAt)
variable {W : World} {s t' : Transcript} {as : List Sextic}
    {xs : List Reader} {j : ℕ} {ps : List (Sextic × Sextic)}

open NativeTranscript (forkChild appendBytes absorb)
open HayateParent (decoded)
open HayateHistory (frames)
open HayateRustFrames (CleanLabel values)
open HayatePayload (fields message)
open HayateTypedInput (suffix)
open TranscriptFrame (Frame lengthLimit decodeAll)
variable {name : String} {old : List Bytes} {u : Input p}


def identified (W : World) (s : Transcript) :=
  let t := NativeExtensionRequest.prepare s 6 7
  let z := HayateFieldRequest.phase t HayateFlow.identity 0
  (finishField W z).run.1

theorem empty_read (W : World) (s : Transcript) :
    HayateStreamField.read W s HayateFlow.identity 0 =
      some (NativeFieldVector.initial (HayateFieldRequest.phase s HayateFlow.identity 0) 0) := by
  rw [HayateStreamField.complete]
  refine ⟨0,?_⟩
  rw [HayateFieldRequest.record,NativeFieldVector.request_zero]
  rfl

theorem tracks.identified (W : World) (h : tracks name old s) (ok : CleanLabel name) :
    tracks name old (NativeBatch.identified W s) := by
  obtain ⟨_,_,_,_,a,b⟩ := ok
  have left := h.other (by decide +kernel) (b := utf8 "extension vector") (by decide +kernel) a
  have prep : tracks name old (NativeExtensionRequest.prepare s 6 7) :=
    left.other (by decide +kernel) HayateTypedInput.validBasis.2 b
  let t := NativeExtensionRequest.prepare s 6 7
  have fit : HayateFlow.identity.length < lengthLimit := by decide +kernel
  have step := HayateParent.next prep.1 (HayateRustFrames.field_valid fit 0)
  have dec : decoded (HayateFieldRequest.phase t HayateFlow.identity 0).pending.input := step.1
  have endp := HayateParent.next (k := 5) (label := HayateFlow.identity)
    (value := (NativeTranscript.receipt W []).run.1) dec
    ⟨fit,by rw [NativeTranscript.receipt_length]; decide⟩
  exact ⟨endp.1,(HayateRustFrames.values_field prep.1 (empty_read W t) fit _).trans prep.2⟩

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
