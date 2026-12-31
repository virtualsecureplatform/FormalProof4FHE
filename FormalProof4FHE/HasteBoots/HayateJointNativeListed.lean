module
public import FormalProof4FHE.HasteBoots.HayateJointNativeLineage
public import FormalProof4FHE.HasteBoots.HayateJointAddresses

@[expose] public section
/-! Every successful scalar sample quotes the fork request and
appends exactly one challenge. The receipt itself adds none. -/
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

def seedKey (prior : Transcript) :=
  (HayateChild.seed prior (utf8 label) (utf8 contextLabel)).input

structure Listed (W : World) (prior : Transcript) (here : List Bytes) (x : Bytes) : Prop where
  child : isChild x
  quoted : quote x = some (block W (seedKey prior) 0 64)
  keys : localKeys x = here
  framed : ByteOracle.framed x

namespace Lineage
variable (h : Lineage W prior here s)
include h

theorem scalar (fit : (utf8 l).length < lengthLimit)
    (ordinary : utf8 l ≠ utf8 "typed extension identity")
    (read : sample W s l = some z) :
    Listed W prior (here ++ [address s l]) (address s l) ∧
    Lineage W prior (here ++ [address s l]) (resumeAt W z) := by
  let t := HayateTypedInput.prepare s .extension
  let f := HayateTypedInput.field (utf8 l) 6
  let q := (HayateFieldRequest.phase t (utf8 l) 6).pending
  have valid : TranscriptFrame.Valid f := HayateRustFrames.field_valid fit 6
  have draw : effective f = true := by simp [effective,f,HayateTypedInput.field,ordinary]
  have written := HayateParent.next (s := t) h.typed.head.decoded_input valid
  have next : Quoted W prior (utf8 label) (utf8 contextLabel) q :=
    HasHeader.absorb h.typed.head _ _ _ valid
  have keys : localKeys q.input = here ++ [q.input] := by
    have eq : frames q.input = frames t.input ++ [f] := written.2
    rw [localKeys,eq,HayateHistory.drawn _ _ draw,← eq,next.decoded_input.exact,
      List.filterMap_append,← h.typed.keys]
    rfl
  have first : q.input.head? = some 0 := by
    obtain ⟨_,_,eq⟩ := next
    rw [eq]
    rfl
  have frame : ByteOracle.framed q.input := by
    have last : (frames q.input).getLast? = some f := by
      rw [show frames q.input = frames t.input ++ [f] from written.2]
      simp
    change (_ ∧ (frames q.input).getLast?.map effective = _) ∧ (frames q.input).getLast? ≠ _
    rw [last]
    exact ⟨⟨first,congrArg some draw⟩,fun e => (by decide : (4 : Fin 9) ≠ 2)
      (congrArg Frame.kind (Option.some.inj e))⟩
  refine ⟨⟨(HayateChild.header next).2,HasHeader.quote next,keys,frame⟩,?_⟩
  have lineage : Lineage W prior (here ++ [q.input]) q := ⟨next,keys⟩
  unfold resumeAt
  rw [HayateRustFrames.received t (a := utf8 l) (n := 6) read]
  exact lineage.quiet (k := 5) (a := utf8 l)
    (b := (NativeTranscript.receipt W z.phase.consumed).run.1)
    ⟨fit,by rw [NativeTranscript.receipt_length];decide⟩ (by simp [effective]) (by decide)

end Lineage

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
