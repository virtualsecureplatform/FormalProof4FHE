module
public import FormalProof4FHE.HasteBoots.HayateJointNativeReach

@[expose] public section
/-! Only the polynomial prefix up to the current
variable is read. The first two draws require no polynomial. -/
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


def askFor (lift : Bool) : ℕ → HayateDrawPlan.Draw
  | 0 => HayateDrawPlan.scalar gammaLabel true
  | 1 => HayateDrawPlan.scalar (rhoLabel lift)
  | _ => HayateRustBatch.draw

theorem draw_plan (lift : Bool) (n : ℕ) :
    List.ofFn (fun j : Fin (n+2) => askFor lift j.val) =
      HayateDrawPlan.batchFold (rhoLabel lift) n := by
  rw [List.ofFn_succ,List.ofFn_succ]
  simp only [Fin.val_succ,Fin.val_zero,askFor,List.ofFn_const]
  rfl

theorem clean_post : CleanLabel channel.post := by unfold CleanLabel; decide +kernel

theorem variable_prefix (v : Valid u pf) (ok : Fits u pf) (k : Fin (dim p)) :
    let x := (a.callAt ⟨k.val+2,by omega⟩).1
    HayateTypedInput.matchesDraw HayateRustBatch.draw x ∧
      HayateReadBatch.Sent (frames x) (batch v).sent (k.val+2) := by
  have h := a.through_rho ok clean_post
  rw [fresh] at h
  have run := a.rounds
  rw [← Rust.takeN_order (0,0) v.rounds] at run
  obtain ⟨typed,fs,hf,e⟩ := HayateRustBatch.parsed run h.1 h.2 k _ (a.variable_call v k)
  refine ⟨typed,?_⟩
  rw [(decoded.of hf).2]
  exact (HayateReadBatch.parsed _ _ _).mp e

theorem polynomial_prefix (v : Valid u pf) (ok : Fits u pf) (k : Fin (dim p+2)) :
    let x := (a.callAt k).1
    HayateTypedInput.matchesDraw (askFor p.layout.lift k.val) x ∧
      HayateReadBatch.Sent (frames x) (batch v).sent k.val := by
  have h := current W parent ok clean_post
  have c := clean_post
  rcases k with ⟨(_|(_|j)),lt⟩
  · refine ⟨(draw_frames h c gamma_fit).2.2,?_⟩
    intro j hj
    exact False.elim (by change j.val+2 ≤ 0 at hj; omega)
  · refine ⟨(draw_frames (received h c gamma_fit a.gs) c (rho_fit p.layout.lift)).2.2,?_⟩
    intro j hj
    exact False.elim (by change j.val+2 ≤ 1 at hj; omega)
  · exact a.variable_prefix v ok ⟨j,by omega⟩

end Path

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
