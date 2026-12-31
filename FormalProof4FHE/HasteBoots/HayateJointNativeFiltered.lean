module
public import FormalProof4FHE.HasteBoots.HayateJointNativeClosing
public import FormalProof4FHE.HasteBoots.HayateJointScreen

@[expose] public section
/-! Filter the projected seed from the ordinary challenge
schedule. On actual outer addresses the filter inverts their byte encoding. -/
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

open Circuit.Replay.Screen (index at_key)
open ByteOracle (Outer outer)
variable {L : ℕ}

def drawLog (L : ℕ) (es : List Event) :=
  (es.flatMap HayateHistory.emit).filterMap (index (outer L))

theorem select_map (xs : List (Outer L)) :
    (xs.map (outer L)).filterMap (index (outer L)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.filterMap_cons,at_key,ih]

theorem select_none {x : Bytes} (h : ¬ByteOracle.framed x) :
    index (outer L) x = none := by
  unfold index
  apply dite_eq_right
  exact fun z => h ((ByteOracle.on_outer x).mp z).2

namespace Path
variable (a : Path W u pf parent)

theorem hidden (ok : Fits u pf) (small : (Seed.payload.encode a.data).length < lengthLimit) :
    ¬ByteOracle.framed a.key := by
  have first := (a.via ok).close.head.decoded_input
  have call : decoded (Link.prior a.beforeSeed a.data).input :=
    (HayateParent.next (k := 1) (label := utf8 Seed.claimsLabel)
      (value := Seed.payload.encode a.data) first
      ⟨by change (utf8 Seed.claimsLabel).length < _;decide +kernel,small⟩).1
  have valid : TranscriptFrame.Valid Seed.requestFrame := by unfold TranscriptFrame.Valid;decide +kernel
  have eq : frames a.key = frames (Link.prior a.beforeSeed a.data).input ++ [Seed.requestFrame] :=
    (HayateParent.next call valid).2
  intro h
  apply h.2
  change (frames a.key).getLast? = _
  rw [eq]
  simp

theorem filtered (ok : Fits u pf) (small : (Seed.payload.encode a.data).length < lengthLimit)
    (es : List Event) (result : Digest) (L : ℕ) :
    drawLog L (a.completed es result) = drawLog L es ++
      (a.requests.map Prod.fst).filterMap (index (outer L)) := by
  rw [drawLog,a.completed_keys ok small,List.filterMap_append,List.filterMap_append,
    List.filterMap_cons,select_none (a.hidden ok small)]
  simp [drawLog]

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
