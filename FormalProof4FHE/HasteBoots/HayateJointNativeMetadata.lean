module
public import FormalProof4FHE.HasteBoots.HayateJointNativeIntro

@[expose] public section
/-! Recover each optional message separately and show
that the child contains no polynomial before the two batching draws. -/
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


def metadata (u : Input p) (pf : Vectors.Proof) (name : String) :=
  ((if utf8 Seed.layoutLabel = utf8 name then (layoutBytes u).toList else []) ++
    (if utf8 transformsLabel = utf8 name then (nttBytes u).toList else [])) ++
    (if utf8 physicalLabel = utf8 name then (rowBytes u pf).toList else [])

theorem current (W : World) (parent : Transcript) (ok : Fits u pf) (clean : CleanLabel name) :
    tracks name (metadata u pf name) (issued W u pf parent) := by
  have init := HayateRustFrames.initialized (a := utf8 label) (b := utf8 contextLabel)
    (by decide +kernel) (by decide +kernel) W (parentStep u parent)
  have before : tracks name [] (forkChild W (parentStep u parent)
      (utf8 label) (utf8 contextLabel)).run.1.2 := ⟨init.1.decoded_input,init.2 _ clean⟩
  have start : tracks name [] (beginAt W u parent).2 := before.identified W clean
  have lay := start.optional (l := Seed.layoutLabel) (by decide +kernel) ok.layouts
  have virt := lay.optional (l := transformsLabel) (by decide +kernel) ok.ntt
  have endp := virt.optional (l := physicalLabel) (by decide +kernel) ok.rows
  rwa [List.nil_append] at endp

theorem layouts : metadata u pf Seed.layoutLabel = (layoutBytes u).toList := by
  rw [metadata,ite_eq_left rfl,
    ite_eq_right (by decide +kernel : utf8 transformsLabel ≠ utf8 Seed.layoutLabel),
    ite_eq_right (by decide +kernel : utf8 physicalLabel ≠ utf8 Seed.layoutLabel),
    List.append_nil,List.append_nil]

theorem transforms : metadata u pf transformsLabel = (nttBytes u).toList := by
  rw [metadata,ite_eq_right (by decide +kernel : utf8 Seed.layoutLabel ≠ utf8 transformsLabel),
    ite_eq_left rfl,ite_eq_right (by decide +kernel : utf8 physicalLabel ≠ utf8 transformsLabel),
    List.nil_append,List.append_nil]

theorem rows : metadata u pf physicalLabel = (rowBytes u pf).toList := by
  rw [metadata,ite_eq_right (by decide +kernel : utf8 Seed.layoutLabel ≠ utf8 physicalLabel),
    ite_eq_right (by decide +kernel : utf8 transformsLabel ≠ utf8 physicalLabel),
    ite_eq_left rfl,List.nil_append,List.nil_append]

theorem fresh : metadata u pf channel.post = [] := by
  rw [metadata,ite_eq_right (by decide +kernel : utf8 Seed.layoutLabel ≠ utf8 channel.post),
    ite_eq_right (by decide +kernel : utf8 transformsLabel ≠ utf8 channel.post),
    ite_eq_right (by decide +kernel : utf8 physicalLabel ≠ utf8 channel.post)]
  rfl

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
