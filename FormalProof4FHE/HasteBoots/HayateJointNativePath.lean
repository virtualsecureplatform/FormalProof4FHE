module
public import FormalProof4FHE.HasteBoots.HayateJointNativeMetadata

@[expose] public section
/-! Child requests in program order. The witness of a
read is the field sampler state, including its consumed byte count. -/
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


def resumeAt (W : World) (z : State) := (finishField W z.phase).run.1

def ask (s : Transcript) (l : String) (z : State) : Reader :=
  (address s l,HayateFlow.receipt z)

structure Path (W : World) (u : Input p) (pf : Vectors.Proof) (parent : Transcript) where
  g : State
  h : State
  gs : sample W (issued W u pf parent) gammaLabel = some g
  rs : sample W (resumeAt W g) (rhoLabel p.layout.lift) = some h
  answers : List Sextic
  beforeSeed : Transcript
  calls : List Reader
  rounds : HayateRustBatch.Batch W 0 (resumeAt W h) pf.rounds.val answers beforeSeed calls

namespace Path

variable (a : Path W u pf parent)

def gammaCall := ask (issued W u pf parent) gammaLabel a.g
def rhoCall := ask (resumeAt W a.g) (rhoLabel p.layout.lift) a.h
def requests := a.gammaCall :: a.rhoCall :: a.calls

def callAt (j : Fin (dim p+2)) : Reader :=
  a.requests[j.val]?.getD ([],[])

theorem length (v : Valid u pf) : a.requests.length = dim p+2 := by
  rw [requests,List.length_cons,List.length_cons,← a.rounds.length.2,v.rounds]

theorem gamma_call : a.callAt ⟨0,by omega⟩ = a.gammaCall := rfl
theorem rho_call : a.callAt ⟨1,by omega⟩ = a.rhoCall := rfl

theorem variable_call (v : Valid u pf) (k : Fin (dim p)) :
    a.calls[k.val]? = some (a.callAt ⟨k.val+2,by omega⟩) := by
  have lt : k.val < a.calls.length := by rw [← a.rounds.length.2,v.rounds]; exact k.isLt
  change a.calls[k.val]? = some (a.calls[k.val]?.getD _)
  rw [List.getElem?_eq_getElem lt]
  rfl

def safe (coins : Fin (dim p+2) → HayateProfiles.Tape) :=
  ∀ j, Available W (a.callAt j).1 (coins j)

theorem point_bytes (v : Valid u pf) (ok : a.safe coins) :
    a.answers = (rawPoint v coins).val := by
  apply raw_answers v coins a.rounds
  intro k x hx
  cases Option.some.inj ((a.variable_call v k).symm.trans hx)
  exact ok _

theorem gamma_eq (v : Valid u pf) (ok : a.safe coins) :
    reply a.g.values = sextic (gamma ((batch v).trace coins)) :=
  reply_eq (s := HayateTypedInput.prepare (issued W u pf parent) .extension)
    (a := utf8 gammaLabel) (ok ⟨0,by omega⟩) a.gs

theorem rho_eq (v : Valid u pf) (ok : a.safe coins) :
    reply a.h.values = sextic (rho ((batch v).trace coins)) :=
  reply_eq (s := HayateTypedInput.prepare (resumeAt W a.g) .extension)
    (a := utf8 (rhoLabel p.layout.lift)) (ok ⟨1,by omega⟩) a.rs

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
