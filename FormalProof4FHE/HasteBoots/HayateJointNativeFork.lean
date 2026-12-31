module
public import FormalProof4FHE.HasteBoots.HayateJointNativeJournal
public import FormalProof4FHE.HasteBoots.HayateJointNativeBinding
public import FormalProof4FHE.HasteBoots.HayateJointJournal

@[expose] public section
/-! Only the pre-response fork key needs a recorded digest.
The inherited event list and history cost survive all fork frames. -/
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

structure History (enc : X ↪ Bytes) (log : Log X) (s : Transcript)
    (es : List Event) (size : ℕ) : Prop where
  dec : decoded s.input
  links : List.Forall₂ (Journal.Link enc log) (scan (frames s.input)) es
  count : cost (scan (frames s.input)) = size

namespace History
variable (h : History enc log s es size)
include h

theorem quiet {k : Fin 9} {a b : Bytes} (fit : TranscriptFrame.Valid ⟨k,a,b⟩)
    (skip : effective ⟨k,a,b⟩ ≠ true) (other : k ≠ 7) :
    History enc log (absorb s k a b) es size := by
  have e := HayateParent.next h.dec fit
  refine ⟨e.1,?_,?_⟩
  · rw [e.2,HayateHistory.quiet _ _ skip other]
    exact h.links
  rw [e.2,HayateHistory.quiet _ _ skip other]
  exact h.count

theorem fork (ok : Fits u pf) : History enc log (Path.forkKey u s) es size := by
  have call : History enc log (parentStep u s) es size :=
    h.quiet ⟨by change (utf8 parentLabel).length < _;decide +kernel,ok.claims⟩ (by simp [effective]) (by decide)
  have pre := call.quiet (k := 6) (a := utf8 label) (b := utf8 contextLabel)
    ⟨by decide +kernel,by decide +kernel⟩ (by simp [effective]) (by decide)
  exact pre.quiet ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
    (by simp [effective,HayateSeeds.label]) (by decide)

theorem parked (W : World) (ok : Fits u pf) : History enc log (Path.owner W u s) es size := by
  let val := block W (Path.forkKey u s).input 0 64
  exact (h.fork ok).quiet (k := 3) (a := utf8 "classical child seed") (b := List.ofFn val)
    ⟨by change (utf8 "classical child seed").length < _;decide +kernel,by rw [List.length_ofFn];decide⟩ (by simp [effective]) (by decide)

end History

namespace Path
variable (a : Path W u pf parent)

theorem written (v : Valid u pf) (ok : Fits u pf)
    (h : History enc log parent es size) (bound : size ≤ 4)
    (hit : Journal.held enc log (forkKey u parent).input (block W (forkKey u parent).input 0 64))
    (k : Fin (dim p+2)) :
    Journal.Written enc log (a.callAt k).1 (a.page es k) := by
  have x := a.listed v ok k
  have pre := h.fork ok
  exact ⟨pre.links,pre.count.trans_le bound,.inr ⟨x.child,rfl,_,x.quoted,hit⟩⟩

theorem page_keys (v : Valid u pf) (ok : Fits u pf) (es : List Event) (k : Fin (dim p+2)) :
    (a.page es k).keys = es.flatMap HayateHistory.emit ++
      (a.requests.map Prod.fst).take (k.val+1) := by
  change _ ++ localKeys (a.callAt k).1 = _
  rw [(a.listed v ok k).keys,List.map_take]
  rfl

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
