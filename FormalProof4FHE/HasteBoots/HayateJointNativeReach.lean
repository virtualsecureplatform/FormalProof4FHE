module
public import FormalProof4FHE.HasteBoots.HayateJointNativePath

@[expose] public section
/-! Uniform metadata through all the child draws, with
the same validity statement for the full prefix used to derive the seed. -/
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

namespace Path
variable (a : Path W u pf parent)


theorem gamma_fit : (utf8 gammaLabel).length < lengthLimit := by decide +kernel

theorem rho_fit (lift : Bool) : (utf8 (rhoLabel lift)).length < lengthLimit := by
  cases lift <;> decide +kernel

theorem through_rho (ok : Fits u pf) (clean : CleanLabel name) :
    tracks name (metadata u pf name) (resumeAt W a.h) :=
  received (received (current W parent ok clean) clean gamma_fit a.gs)
    clean (rho_fit _) a.rs

theorem reached (v : Valid u pf) (ok : Fits u pf) (clean : CleanLabel name)
    (ne : utf8 channel.post ≠ utf8 name) :
    tracks name (metadata u pf name) a.beforeSeed ∧
      ∀ k : Fin (dim p+2), decoded (a.callAt k).1 ∧
        HayatePayload.fields name (frames (a.callAt k).1) = metadata u pf name := by
  obtain ⟨last,each⟩ := keeps a.rounds (a.through_rho ok clean) clean ne
  refine ⟨last,?_⟩
  rintro ⟨(_|(_|j)),lt⟩
  · have h := draw_frames (current W parent ok clean) clean gamma_fit
    exact ⟨h.1,h.2.1⟩
  · have h := draw_frames (received (current W parent ok clean) clean gamma_fit a.gs)
      clean (rho_fit p.layout.lift)
    exact ⟨h.1,h.2.1⟩
  · exact each j _ (a.variable_call v ⟨j,by omega⟩)

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
