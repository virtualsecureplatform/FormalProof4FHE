module
public import FormalProof4FHE.HasteBoots.HayateJointNativeClosing
public import FormalProof4FHE.HasteBoots.HayateJointEngineSchedule

@[expose] public section
/-! Propagate the claim count to the second role and derive
the bound on the projected seed payload from accepted code verification. -/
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

open HayateConsistency (Log)
variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {es : List Event}
    {k : Fin (dim p+2)} {size : ℕ}

namespace Path
variable (a : Path W u pf parent)

theorem parent_next (ok : Fits u pf) (h : decoded parent.input) (result : Digest) :
    tracks parentLabel
      (values parentLabel parent ++ [(statement p u.ctx).encode u.claim]) (a.closed result).1 := by
  have pre := parent_messages ok h
  let val := block W (forkKey u parent).input 0 64
  have response : TranscriptFrame.Valid ⟨3,utf8 "classical child seed",List.ofFn val⟩ :=
    ⟨by change (utf8 "classical child seed").length < _;decide +kernel,
      by rw [List.length_ofFn];decide⟩
  have final : TranscriptFrame.Valid ⟨7,utf8 label,List.ofFn (block W (a.finishKey result) 0 64)⟩ :=
    ⟨by change (utf8 label).length < _;decide +kernel,by rw [List.length_ofFn];decide⟩
  have opened := HayateParent.next pre.1 response
  exact ⟨(HayateParent.next opened.1 final).1,
    (HayateRustFrames.values_skip opened.1 final (by decide) _).trans
      ((HayateRustFrames.values_skip pre.1 response (by decide) _).trans pre.2)⟩

theorem other_role {r' : ℕ} {p' : HayateReadRows.Plan r'}
    (ok : Fits u pf) (ready : parentReady p parent)
    (main : p.layout.lift = true) (key : p'.layout.lift = false) (result : Digest) :
    parentReady p' (a.closed result).1 := by
  have next := a.parent_next ok ready.1 result
  exact ⟨next.1,by simp [next.2,ready.2,main,key]⟩

end Path

open Engine

namespace Engine.Context
variable (c : Context p) (b : c.Process)

theorem bounded_seed (v : Valid c.u c.pf) (h : c.Dimensions) :
    (Seed.payload.encode b.data).length < lengthLimit := by
  have hd := Vectors.vector_size NativeByteCodec.digest c.pf.directory.trees 64 (fun x => by
    rw [NativeByteCodec.digest_encode,List.length_ofFn])
  have hs := Vectors.indices c.pf.directory.slots
  have hc := Vectors.indices c.pf.directory.sizes
  have ht := Vectors.scalars c.pf.targets
  have hx := Vectors.scalars b.supplied
  have point : b.supplied.val.length ≤ 18 := by
    rw [b.size v,dimension]
    split <;> decide
  have num := h.table_count
  have targets := h.targets.trans c.original.total
  rw [h.trees] at hd
  rw [h.slots] at hs
  rw [h.sizes] at hc
  simp only [Seed.payload,Path.data,NativePrefixCodec.product,List.length_append]
  apply lt_of_le_of_lt _ (show 2^18 < lengthLimit from by decide)
  omega

end Engine.Context

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
