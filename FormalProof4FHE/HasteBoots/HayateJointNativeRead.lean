module
public import FormalProof4FHE.HasteBoots.HayateJointNativePage

@[expose] public section
/-! Parse lifted and switching statements during every
scalar draw. Explicit lifted maps are recovered before reading the
physical rows. Plain openings use the parent evaluations. -/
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


theorem row_read (v : Valid u pf) (ok : Fits u pf) (lift : p.layout.lift = true) :
    HayateDeferredBytes.rows (a.page es k) = some (u.source pf).physical := by
  rw [HayateDeferredBytes.physical,HayatePayload.atSlot,a.child_messages es k v ok
    (by unfold CleanLabel; decide +kernel) (by decide +kernel),rows,rowBytes,lift]
  rfl

theorem map_read (v : Valid u pf) (ok : Fits u pf)
    (maps : Fin p.count → HayateDeferredBytes.Layout)
    (present : u.layouts = some maps) (explicit : u.explicit = true) :
    HayateDeferredBytes.rowMaps p (a.page es k) = some maps := by
  erw [HayateDeferredBytes.layouts,HayatePayload.atSlot,a.child_messages es k v ok
    (by unfold CleanLabel; decide +kernel) (by decide +kernel),layouts,layoutBytes,explicit,present]
  rfl

theorem source_read (v : Valid u pf) (ok : Fits u pf) (ready : parentReady p parent)
    (explicit : p.layout.lift = true → u.explicit = true) :
    HayateDeferredLayout.readSource p u.ctx p.layout.lift (a.page es k) = some (u.source pf) := by
  have claim := a.claim_read es k ok ready
  have grouped : u.layouts.isSome = p.layout.lift := v.layout.grouped
  cases h : p.layout.lift with
  | false =>
    have absent : u.layouts = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (grouped.trans h))
    rw [h] at claim
    rw [Input.source,absent,h,ite_eq_right (by decide : ¬ false = true),
      HayateDeferredLayout.key]
    exact ⟨claim,a.ntt_read es k v ok⟩
  | true =>
    obtain ⟨maps,present⟩ := Option.isSome_iff_exists.mp (grouped.trans h)
    rw [h] at claim
    have source : u.source pf =
        ⟨u.claim,u.transforms,some maps,(u.source pf).physical⟩ := by
      rw [←present]
      rfl
    rw [source,HayateDeferredLayout.main]
    exact ⟨claim,a.ntt_read es k v ok,a.map_read es k v ok maps present (explicit h),
      a.row_read es k v ok h⟩

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
