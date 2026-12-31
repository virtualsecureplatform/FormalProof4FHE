module
public import FormalProof4FHE.HasteBoots.HayateJointNativePrefix

@[expose] public section
/-! Preserve the quoted seed and the exact sequence of local
challenges through the native deferred child's non-challenge frames. -/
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


open HayateDeferredBytes (statement layout ntt evaluations)
open NativePrefixCodec (fixed)
variable {parent : Transcript}

variable {coins : Fin (dim p+2) → HayateProfiles.Tape}

open HayateHistory (localKeys isChild scan cost Event)
open HayateChildren (effective)
open HayateRustFrames (Quoted)
open NativeChildSeedView (quote HasHeader)
open InputIndexedOracle (block)
variable {here : List Bytes} {prior : Transcript} {l : String} {z : State}

structure Lineage (W : World) (prior : Transcript) (here : List Bytes) (s : Transcript) : Prop where
  head : Quoted W prior (utf8 label) (utf8 contextLabel) s
  keys : localKeys s.input = here

namespace Lineage
variable (h : Lineage W prior here s)
include h

theorem quiet {k : Fin 9} {a b : Bytes}
    (fit : TranscriptFrame.Valid ⟨k,a,b⟩)
    (skip : effective ⟨k,a,b⟩ ≠ true) (other : k ≠ 7) :
    Lineage W prior here (absorb s k a b) := by
  refine ⟨HasHeader.absorb h.head _ _ _ fit,?_⟩
  rw [localKeys,(HayateParent.next h.head.decoded_input fit).2,HayateHistory.quiet _ _ skip other]
  exact h.keys

theorem message {a b : Bytes} (fit : a.length < lengthLimit) (len : b.length < lengthLimit) :
    Lineage W prior here (appendBytes s a b) :=
  h.quiet ⟨fit,len⟩ (by simp [effective]) (by decide)

theorem optional {b : Option Bytes}
    (fit : (utf8 l).length < lengthLimit) (len : small b) :
    Lineage W prior here (writeIf s l b) := by
  cases b with
  | none => exact h
  | some data => exact h.message fit (len data rfl)

theorem basis : Lineage W prior here (NativeExtensionRequest.prepare s 6 7) := by
  have m := h.message (a := utf8 "field challenge kind") (b := utf8 "extension vector")
    (by decide +kernel) (by decide +kernel)
  exact m.message HayateTypedInput.validBasis.1 HayateTypedInput.validBasis.2

theorem identity : Lineage W prior here (identified W s) := by
  have fit : HayateFlow.identity.length < lengthLimit := by decide +kernel
  have step := h.basis.quiet (HayateRustFrames.field_valid fit 0)
    (by simp [effective,HayateFlow.identity]) (by decide)
  exact step.quiet (k := 5) (a := HayateFlow.identity)
    (b := (NativeTranscript.receipt W []).run.1)
    ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩ (by simp [effective]) (by decide)

theorem typed : Lineage W prior here (HayateTypedInput.prepare s .extension) :=
  (h.message (a := utf8 "typed request kind") (b := utf8 "scalar")
    (by decide +kernel) (by decide +kernel)).basis

end Lineage

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
