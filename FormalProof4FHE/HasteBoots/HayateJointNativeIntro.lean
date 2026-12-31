module
public import FormalProof4FHE.HasteBoots.HayateJointNativeIdentity

@[expose] public section
/-! Parent announcement, child fork and the three optional
messages sent by the two branches of the projected verifier. -/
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


abbrev label := "classical deferred multi-stage WHIR child v1"
abbrev contextLabel := "deferred multi-stage WHIR PCS"
abbrev parentLabel := "HasteBoots deferred multi-stage WHIR claims v1"
abbrev transformsLabel := "WHIR deferred stage virtual NTT v1"
abbrev physicalLabel := "LiftWHIR deferred row evals v1"
abbrev gammaLabel := "WHIR deferred batch gamma v1"
def rhoLabel (lift : Bool) :=
  if lift then "LiftWHIR sparse BatchFold row v1" else "WHIR plain sparse BatchFold table v1"

def parentStep (u : Input p) (parent : Transcript) :=
  appendBytes parent (utf8 parentLabel) ((statement p u.ctx).encode u.claim)

def beginAt (W : World) (u : Input p) (parent : Transcript) :=
  let pair := (forkChild W (parentStep u parent) (utf8 label) (utf8 contextLabel)).run.1
  (pair.1,identified W pair.2)

def layoutBytes (u : Input p) :=
  if u.explicit then u.layouts.map (NativePrefixCodec.fixed layout p.count p.fits).encode else none

def nttBytes (u : Input p) := u.transforms.map ntt.encode

def rowBytes (u : Input p) (pf : Vectors.Proof) :=
  if p.layout.lift then some (evaluations.encode (u.source pf).physical) else none

def writeIf (s : Transcript) (l : String) (b : Option Bytes) :=
  match b with
  | none => s
  | some data => appendBytes s (utf8 l) data

def prepare (u : Input p) (pf : Vectors.Proof) (s : Transcript) :=
  let a := writeIf s Seed.layoutLabel (layoutBytes u)
  let b := writeIf a transformsLabel (nttBytes u)
  writeIf b physicalLabel (rowBytes u pf)

def issued (W : World) (u : Input p) (pf : Vectors.Proof) (parent : Transcript) :=
  prepare u pf (beginAt W u parent).2

def small (b : Option Bytes) := ∀ x ∈ b, x.length < lengthLimit

structure Fits (u : Input p) (pf : Vectors.Proof) : Prop where
  claims : ((statement p u.ctx).encode u.claim).length < lengthLimit
  layouts : small (layoutBytes u)
  ntt : small (nttBytes u)
  rows : small (rowBytes u pf)

theorem announced (h : tracks parentLabel old parent) (ok : Fits u pf) :
    tracks parentLabel (old ++ [(statement p u.ctx).encode u.claim]) (parentStep u parent) := by
  have add := h.write (l := parentLabel) (by decide +kernel) ok.claims
  rwa [ite_eq_left rfl] at add

theorem tracks.optional (h : tracks name old s) {l : String} {b : Option Bytes}
    (fit : (utf8 l).length < lengthLimit) (len : small b) :
    tracks name (old ++ if utf8 l = utf8 name then b.toList else []) (writeIf s l b) := by
  cases b with
  | none => simpa [writeIf] using h
  | some data => exact h.write fit (len _ rfl)

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
