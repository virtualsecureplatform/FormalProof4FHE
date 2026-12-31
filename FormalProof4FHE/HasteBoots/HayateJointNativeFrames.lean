module
public import FormalProof4FHE.HasteBoots.HayateJointNativeReplies
public import FormalProof4FHE.HasteBoots.HayateRustFrames

@[expose] public section
/-! Track the deferred metadata at each scalar request,
including the typed field descriptor and the receipt frame. -/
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


def tracks (name : String) (old : List Bytes) (s : Transcript) :=
  decoded s.input ∧ values name s = old

theorem fields_same (l : String) (ok : CleanLabel name) (fs : Stream) :
    fields name (fs ++ suffix (HayateDrawPlan.scalar l)) = fields name fs := by
  obtain ⟨_,_,_,a,b,c⟩ := ok
  simp [HayatePayload.fields,suffix,HayateDrawPlan.scalar,HayateTypedInput.pre,HayateTypedInput.typed,
    HayateTypedInput.marker,HayateTypedInput.basis,HayateTypedInput.last,
    HayateTypedInput.field,List.filterMap_append,a,b,c]

def address (s : Transcript) (l : String) :=
  HayateTypedInput.query s (HayateDrawPlan.scalar l)

def sample (W : World) (s : Transcript) (l : String) :=
  HayateStreamField.read W (HayateTypedInput.prepare s .extension) (utf8 l) 6

theorem draw_frames (h : tracks name old s) (ok : CleanLabel name)
    {l : String} (fit : (utf8 l).length < lengthLimit) :
    let x := address s l
    decoded x ∧ fields name (frames x) = old ∧
      HayateTypedInput.matchesDraw (HayateDrawPlan.scalar l) x := by
  let d := HayateDrawPlan.scalar l
  have sent : decodeAll (address s l) = some (frames s.input ++ suffix d) := by
    apply (TranscriptFrame.decodeAll_eq_some_iff ..).mpr
    constructor
    · intro f hf
      rcases List.mem_append.mp hf with past|now
      · exact (TranscriptFrame.decodeAll_sound _ _ h.1).1 f past
      rcases List.mem_append.mp now with pre|last
      · exact HayateTypedInput.validPre _ _ pre
      rw [List.mem_singleton.mp last]
      exact HayateTypedInput.validLast _ fit _
    rw [address,HayateTypedInput.encoded,Seed.encode_append,h.1.exact]
  obtain ⟨dec,e⟩ := decoded.of sent
  exact ⟨dec,by rw [e,fields_same l ok]; exact h.2,_,sent⟩

theorem received (h : tracks name old s) (ok : CleanLabel name)
    {l : String} (fit : (utf8 l).length < lengthLimit)
    {z : State} (read : sample W s l = some z) :
    tracks name old (finishField W z.phase).run.1 := by
  obtain ⟨dec,same,_⟩ := draw_frames h ok fit
  let a := HayateTypedInput.prepare s .extension
  let payload := (NativeTranscript.receipt W z.phase.consumed).run.1
  have valid : TranscriptFrame.Valid ⟨5,utf8 l,payload⟩ :=
    ⟨fit,by dsimp only [payload]; rw [NativeTranscript.receipt_length]; decide⟩
  rw [HayateRustFrames.received a (a := utf8 l) (n := 6) read]
  let y := (HayateFieldRequest.phase a (utf8 l) 6).pending
  have hy : decoded y.input := dec
  exact ⟨(HayateParent.next hy valid).1, (HayateRustFrames.values_skip hy valid
    (by decide) name).trans same⟩

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
