module
public import FormalProof4FHE.HasteBoots.HayateJointNativePending

@[expose] public section
/-! The seed parser recovers every row count from the
announced layouts. If the announcement is omitted, the public
geometry must select the corresponding dense or plain dimensions. -/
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


def defaults (u : Input p) (dense : ℕ) :=
  layoutBytes u = none → ∀ j, p.layout.rows j = if p.layout.lift then dense else 1

theorem omitted (v : Valid u pf) (dense : ℕ) (uniform : defaults u dense)
    (h : layoutBytes u = none) (j : Fin p.count) :
    p.layout.rows j = if a.supplied.val.length = 11 then 1 else dense := by
  rw [a.size v,uniform h j,dimension]
  cases p.layout.lift <;> simp

theorem supplied_layout (v : Valid u pf) {b : Bytes} (h : layoutBytes u = some b) :
    ∃ maps : Fin p.count → HayateDeferredBytes.Layout,
      b = (NativePrefixCodec.fixed layout p.count p.fits).encode maps ∧
      ∀ j, (maps j).1.val = p.layout.rows j := by
  unfold layoutBytes at h
  split at h
  · obtain ⟨maps,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨maps,rfl,fun j => (v.layout.layout maps hm j).1⟩
  · contradiction

theorem registered (width : r = w.val+1) (v : Valid u pf) (ok : Fits u pf)
    {dense : ℕ} (uniform : defaults u dense) :
    Vectors.registered (a.pending width) pf dense := by
  have t := a.packet v ok
  refine ⟨(TranscriptFrame.decodeAll_sound _ _ t.1).1,?_⟩
  intro fit
  have h : HayatePayload.fields Seed.layoutLabel (a.pending width).pre =
      (layoutBytes u).toList := t.2
  cases e : layoutBytes u with
  | none => exact Or.inl ⟨by rw [h,e]; rfl,a.omitted v dense uniform e⟩
  | some b =>
    obtain ⟨maps,eq,rows⟩ := supplied_layout v e
    exact Or.inr ⟨maps,by rw [h,e,eq]; rfl,rows⟩

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
