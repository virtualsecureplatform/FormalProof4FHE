module
public import FormalProof4FHE.HasteBoots.HayateJointNativeFrames

@[expose] public section
/-! Frame labels for the layout, the virtual NTT and
the physical evaluations persist through every polynomial and variable. -/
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


theorem tracks.write (h : tracks name old s) {l : String} {b : Bytes}
    (fit : (utf8 l).length < lengthLimit) (len : b.length < lengthLimit) :
    tracks name (old ++ if utf8 l = utf8 name then [b] else [])
      (appendBytes s (utf8 l) b) := by
  refine ⟨(HayateParent.next (s := s) (k := 1) (label := utf8 l) (value := b)
    h.1 ⟨fit,len⟩).1,?_⟩
  rw [HayateRustFrames.values_append h.1 fit len,h.2]

theorem tracks.other (h : tracks name old s) {l : String} {b : Bytes}
    (fit : (utf8 l).length < lengthLimit) (len : b.length < lengthLimit)
    (ne : utf8 l ≠ utf8 name) : tracks name old (appendBytes s (utf8 l) b) := by
  have add := h.write fit len
  rwa [ite_eq_right ne,List.append_nil] at add

theorem keeps (run : HayateRustBatch.Batch W j s ps as t' xs)
    (h : tracks name old s) (ok : CleanLabel name)
    (ne : utf8 channel.post ≠ utf8 name) :
    tracks name old t' ∧ ∀ (k : ℕ) (x : Reader), xs[k]? = some x →
      decoded x.1 ∧ HayatePayload.fields name (frames x.1) = old := by
  induction run with
  | nil => exact ⟨h,by simp⟩
  | @cons i s ps as t xs p z read tail ih =>
    have written := h.other channel.title (channel.valid i p) ne
    have sent := draw_frames written ok channel.label
    have kept := received written ok channel.label read
    obtain ⟨final,each⟩ := ih kept
    refine ⟨final,?_⟩
    intro k x whereAt
    cases k with
    | zero =>
      cases Option.some.inj whereAt
      exact ⟨sent.1,sent.2.1⟩
    | succ k => exact each k x (by simpa using whereAt)

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
