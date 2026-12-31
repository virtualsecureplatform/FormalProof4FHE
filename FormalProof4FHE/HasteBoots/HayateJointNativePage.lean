module
public import FormalProof4FHE.HasteBoots.HayateJointNativeVisible

@[expose] public section
/-! The parent page contains the current claims in the
expected role slot. The three child metadata slots are recovered
from each current request with no future messages. -/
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


/-- The key hashed at the fork ends at the seed request. The parked
parent also contains its response and is used only when resuming. -/
def forkKey (u : Input p) (parent : Transcript) :=
  HayateChild.seed (parentStep u parent) (utf8 label) (utf8 contextLabel)

def page (es : List HayateHistory.Event) (k : Fin (dim p+2)) : HayateHistory.Page :=
  ⟨(forkKey u parent).input,es,some (a.callAt k).1⟩

def parentReady (p : HayateReadRows.Plan r) (parent : Transcript) :=
  decoded parent.input ∧
    (values parentLabel parent).length = if p.layout.lift then 0 else 1

theorem parent_messages (ok : Fits u pf) (h : decoded parent.input) :
    tracks parentLabel
      (values parentLabel parent ++ [(statement p u.ctx).encode u.claim])
      (forkKey u parent) := by
  have written := announced (u := u) (parent := parent) ⟨h,rfl⟩ ok
  have valid : TranscriptFrame.Valid ⟨6,utf8 label,utf8 contextLabel⟩ :=
    ⟨by decide +kernel,by decide +kernel⟩
  have step := HayateParent.next written.1 valid
  have request : TranscriptFrame.Valid
      ⟨2,utf8 "classical child seed",TranscriptFrame.littleEndian 8 64⟩ :=
    ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
  exact ⟨(HayateParent.next step.1 request).1,
    (HayateRustFrames.values_skip step.1 request (by decide) _).trans
      ((HayateRustFrames.values_skip written.1 valid (by decide) _).trans written.2)⟩

variable (es : List HayateHistory.Event) (k : Fin (dim p+2))

theorem claim_read (ok : Fits u pf) (ready : parentReady p parent) :
    HayateDeferredBytes.claims p u.ctx (if p.layout.lift then 0 else 1) (a.page es k) =
      some u.claim := by
  rw [HayateDeferredBytes.parent_claims,← ready.2]
  change (values parentLabel (forkKey u parent))[(values parentLabel parent).length]? = _
  rw [(parent_messages ok ready.1).2,List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

theorem child_messages (v : Valid u pf) (ok : Fits u pf) (clean : CleanLabel name)
    (ne : utf8 channel.post ≠ utf8 name) :
    HayatePayload.fields name (HayatePayload.child (a.page es k)) = metadata u pf name :=
  ((a.reached v ok clean ne).2 k).2

theorem ntt_read (v : Valid u pf) (ok : Fits u pf) :
    HayateDeferredBytes.virtual (a.page es k) = some u.transforms := by
  rw [HayateDeferredBytes.transforms,a.child_messages es k v ok
    (by unfold CleanLabel; decide +kernel) (by decide +kernel),transforms]
  rfl

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
