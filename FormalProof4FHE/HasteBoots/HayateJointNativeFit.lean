module
public import FormalProof4FHE.HasteBoots.HayateJointNativeFiltered

@[expose] public section
/-! Membership in the finite byte domain bounds the messages
framed before the fork and the first scalar. No separate bound on
each nested claims vector is needed. -/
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

open ByteOracle (Outer outer)
open TranscriptFrame (sized encode)

theorem write_size {data : Option Bytes} (limit : (writeIf s l data).input.length < lengthLimit) :
    s.input.length < lengthLimit ∧ small data := by
  cases data with
  | none => exact ⟨limit,by simp [small]⟩
  | some b =>
    simp only [writeIf,appendBytes,NativeTranscript.absorb,List.length_append,TranscriptFrame.encode,List.length_cons,sized] at limit
    exact ⟨by omega,by simp only [small,Option.mem_def,Option.some.injEq,forall_eq'];omega⟩

theorem before_fork (limit : (Path.forkKey u parent).input.length < lengthLimit) :
    ((statement p u.ctx).encode u.claim).length < lengthLimit := by
  simp only [Path.forkKey,HayateChild.seed,parentStep,appendBytes,NativeTranscript.absorb,List.length_append,
    TranscriptFrame.encode,List.length_cons,sized] at limit
  omega

namespace Path
variable (a : Path W u pf parent)

theorem fits (first : (forkKey u parent).input.length < lengthLimit)
    (second : a.gammaCall.1.length < lengthLimit) : Fits u pf := by
  change (address (issued W u pf parent) gammaLabel).length < _ at second
  rw [address,HayateTypedInput.encoded,List.length_append] at second
  have issued_lt : (issued W u pf parent).input.length < lengthLimit := by omega
  unfold issued prepare at issued_lt
  obtain ⟨step,row⟩ := write_size issued_lt
  obtain ⟨pre,trans⟩ := write_size step
  exact ⟨before_fork first,(write_size pre).2,trans,row⟩

theorem fits_logged {L : ℕ} (limit : 2^27 + L < lengthLimit)
    (fork : ∃ k, ByteOracle.enc L k = (forkKey u parent).input)
    (gamma : ∃ x, outer L x = a.gammaCall.1) : Fits u pf :=
  a.fits (((ByteOracle.on_hash _).mp fork).1.trans_lt limit)
    (((ByteOracle.on_outer _).mp gamma).1.trans_lt limit)

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
