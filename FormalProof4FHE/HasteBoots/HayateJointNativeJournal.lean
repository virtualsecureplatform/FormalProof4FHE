module
public import FormalProof4FHE.HasteBoots.HayateJointNativeListed

@[expose] public section
/-! Thread the quoted parent through gamma, rho and every
BatchFold coefficient pair. Recover the exact request prefix at each draw. -/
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

structure Streamed (W : World) (prior : Transcript) (here : List Bytes)
    (xs : List Reader) (s : Transcript) : Prop where
  close : Lineage W prior (here ++ xs.map Prod.fst) s
  current : ∀ j x, xs[j]? = some x →
    Listed W prior (here ++ (xs.take (j+1)).map Prod.fst) x.1

theorem Streamed.cons {x : Reader} (step : Listed W prior (here ++ [x.1]) x.1)
    (later : Streamed W prior (here ++ [x.1]) xs t') :
    Streamed W prior here (x::xs) t' := by
  constructor
  · simpa using later.close
  rintro (_|j) y hy
  · cases Option.some.inj hy
    exact step
  simpa only [List.take_succ_cons,List.map_cons,List.append_assoc,
    List.singleton_append] using later.current j y (by simpa using hy)

theorem rounds_listed (run : HayateRustBatch.Batch W j s ps as t' xs)
    (h : Lineage W prior here s) : Streamed W prior here xs t' := by
  induction run generalizing here with
  | nil => exact ⟨by simpa using h,by simp⟩
  | @cons i s ps as t xs p z read tail ih =>
    have written := h.message channel.title (channel.valid i p)
    obtain ⟨draw,step⟩ := written.scalar channel.label (by decide +kernel) (z := z) read
    exact Streamed.cons draw (ih step)

theorem lineage_start (W : World) (parent : Transcript) (ok : Fits u pf) :
    Lineage W (parentStep u parent) [] (issued W u pf parent) := by
  let b := parentStep u parent
  let a := utf8 label
  let c := utf8 contextLabel
  let d := block W (seedKey b) 0 64
  have fa : a.length < lengthLimit := by decide +kernel
  have fc : c.length < lengthLimit := by decide +kernel
  have init : Lineage W b [] (forkChild W b a c).run.1.2 := by
    refine ⟨(HayateRustFrames.initialized fa fc W b).1,?_⟩
    have eq : (forkChild W b a c).run.1.2.input =
        TranscriptFrame.encodeMany (NativeChildSeedView.seededFrames b.profile a c d) :=
      NativeChildSeedView.forkChild_input _ _ _ _
    rw [localKeys,frames,eq,TranscriptFrame.decodeAll_encodeMany _
      (NativeChildSeedView.seededFrames_valid b.profile a c d fa fc)]
    rfl
  have lay := init.identity.optional (l := Seed.layoutLabel) (by decide +kernel) ok.layouts
  have virt := lay.optional (l := transformsLabel) (by decide +kernel) ok.ntt
  exact virt.optional (l := physicalLabel) (by decide +kernel) ok.rows

namespace Path
variable (a : Path W u pf parent)

theorem via (ok : Fits u pf) : Streamed W (parentStep u parent) [] a.requests a.beforeSeed := by
  obtain ⟨draw,step⟩ := (lineage_start W parent ok).scalar gamma_fit (by decide +kernel) a.gs
  obtain ⟨draw',step'⟩ := step.scalar (rho_fit p.layout.lift)
    (by cases p.layout.lift <;> decide +kernel) a.rs
  exact Streamed.cons draw (Streamed.cons draw' (rounds_listed a.rounds step'))

theorem listed (v : Valid u pf) (ok : Fits u pf) (k : Fin (dim p+2)) :
    Listed W (parentStep u parent) ((a.requests.take (k.val+1)).map Prod.fst)
      (a.callAt k).1 := by
  have lt : k.val < a.requests.length := (a.length v).symm ▸ k.isLt
  apply (a.via ok).current
  rw [callAt,List.getElem?_eq_getElem lt]
  rfl

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
