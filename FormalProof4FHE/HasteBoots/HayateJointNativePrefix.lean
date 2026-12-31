module
public import FormalProof4FHE.HasteBoots.HayateJointNativeRead

@[expose] public section
/-! A reader of the current page can reconstruct exactly
the sparse view in the security script without seeing the future
polynomials or final targets. -/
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

variable (es : List HayateHistory.Event) (k : Fin (dim p+2))


theorem entry_read (v : Valid u pf) (ok : Fits u pf) (ready : parentReady p parent)
    (explicit : p.layout.lift = true → u.explicit = true)
    {gates : ℕ} (size : (scenario v).total ≤ 320*gates+96) :
    HayateDeferredParser.readEntry p u.ctx p.layout.lift gates (a.page es k) =
      some ⟨(scenario v).size,(batch v).req⟩ :=
  (HayateDeferredParser.decoded ..).mpr
    ⟨u.source pf,a.source_read es k v ok ready explicit,v.layout,size,rfl⟩

abbrev Details (r d : ℕ) := Σ sz : Size, HayateReadOpening.Query r sz × (Fin d → K × K)

def read (p : HayateReadRows.Plan r) (ctx : Digest) (gates j : ℕ) (z : HayateHistory.Page) :
    Option (Details r (dim p)) := do
  let e ← HayateDeferredParser.readEntry p ctx p.layout.lift gates z
  let pairs ← HayateReadBatch.steps (HayatePayload.child z) (dim p) j
  return ⟨e.1,e.2,pairs⟩

theorem prefix_read (v : Valid u pf) (ok : Fits u pf) (ready : parentReady p parent)
    (explicit : p.layout.lift = true → u.explicit = true)
    {gates : ℕ} (size : (scenario v).total ≤ 320*gates+96) :
    read p u.ctx gates k.val (a.page es k) =
      some ⟨(scenario v).size,HayateBatchPrefix.visible (batch v) k.val⟩ := by
  have sent : HayateReadBatch.Sent (HayatePayload.child (a.page es k)) (batch v).sent k.val :=
    (a.polynomial_prefix v ok k).2
  rw [read,a.entry_read es k v ok ready explicit size]
  simp only [(HayateReadBatch.parsed ..).mpr sent]
  rfl

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
