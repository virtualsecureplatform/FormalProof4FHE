module
public import FormalProof4FHE.HasteBoots.HayateJointNativeFork

@[expose] public section
/-! The projected seed is the last request in the child.
Keep it in the history alongside BatchFold before filtering field addresses. -/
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

namespace Lineage
variable (h : Lineage W prior here s)

include h in
theorem seeded (data : Seed.Payload)
    (small : (Seed.payload.encode data).length < lengthLimit) :
    Lineage W prior (here ++ [Link.input s data]) (Link.seeded W s data) := by
  have appended : Lineage W prior here (Link.prior s data) :=
    h.message (by decide +kernel) small
  have fit : TranscriptFrame.Valid Seed.requestFrame := by unfold TranscriptFrame.Valid;decide +kernel
  have draw : effective Seed.requestFrame = true := by decide +kernel
  let q := absorb (Link.prior s data) 2 (utf8 Seed.seedLabel) (TranscriptFrame.littleEndian 8 64)
  have request : Lineage W prior (here ++ [Link.input s data]) q := by
    have e := HayateParent.next appended.head.decoded_input fit
    refine ⟨HasHeader.absorb appended.head _ _ _ fit,?_⟩
    have eq : frames q.input = frames (Link.prior s data).input ++ [Seed.requestFrame] := e.2
    have dec : decoded q.input := e.1
    rw [localKeys,eq,HayateHistory.drawn _ _ draw,← eq,dec.exact,List.filterMap_append,
        ← appended.keys]
    rfl
  let a := (NativeTranscript.challengeBytes W (Link.prior s data) (utf8 Seed.seedLabel) 64).run.1.1
  have len : a.length = 64 := NativeTranscript.challenge_length ..
  exact request.quiet (k := 3) (a := utf8 Seed.seedLabel) (b := a)
    ⟨by change (utf8 Seed.seedLabel).length < _;decide +kernel,by rw [len];decide⟩
    (by simp [effective]) (by decide)

include h in
theorem closing (result : Digest) : localKeys (Link.finishInput s result) = here := by
  have posted : Lineage W prior here (Link.posted s result) :=
    h.message (by decide +kernel) (by rw [List.length_ofFn];decide)
  exact (posted.quiet (k := 2) (a := utf8 "classical child finish")
    (b := TranscriptFrame.littleEndian 8 64)
    ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
    (by simp [effective]) (by decide)).keys

end Lineage

theorem append_link {ms : List HayateHistory.Mark} {x : Bytes} {d : Digest}
    (h : List.Forall₂ (Journal.Link enc log) ms es) (hit : Journal.held enc log x d) :
    List.Forall₂ (Journal.Link enc log) (ms ++ [.inr d]) (es ++ [.inr x]) := by
  induction h with
  | nil => exact .cons (.found hit) .nil
  | cons p _ ih => exact .cons p ih

theorem History.closed {x : Bytes} (h : History enc log s es size)
    (hit : Journal.held enc log x (block W x 0 64)) :
    History enc log (absorb s 7 (utf8 label) (List.ofFn (block W x 0 64)))
      (es ++ [.inr x]) (size+1) := by
  have fit : TranscriptFrame.Valid ⟨7,utf8 label,List.ofFn (block W x 0 64)⟩ :=
    ⟨by change (utf8 label).length < _;decide +kernel,by rw [List.length_ofFn];decide⟩
  have next := HayateParent.next h.dec fit
  refine ⟨next.1,?_,?_⟩
  · rw [next.2,HayateHistory.closed]
    exact append_link h.links hit
  rw [next.2,HayateHistory.closed,HayateHistory.add,h.count]
  rfl

namespace Path
variable (a : Path W u pf parent)

def finishKey (result : Digest) := Link.finishInput a.child result
def completed (es : List Event) (result : Digest) := es ++ [Sum.inr (a.finishKey result)]

theorem continued (ok : Fits u pf) (h : History enc log parent es size) (result : Digest)
    (hit : Journal.held enc log (a.finishKey result) (block W (a.finishKey result) 0 64)) :
    History enc log (a.closed result).1 (a.completed es result) (size+1) :=
  (h.parked W ok).closed hit

theorem completed_keys (ok : Fits u pf)
    (small : (Seed.payload.encode a.data).length < lengthLimit)
    (es : List Event) (result : Digest) :
    (a.completed es result).flatMap HayateHistory.emit =
      es.flatMap HayateHistory.emit ++ (a.requests.map Prod.fst ++ [a.key]) := by
  have h := ((a.via ok).close.seeded a.data small).closing result
  rw [completed,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (es.flatMap HayateHistory.emit ++ ·) h

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
