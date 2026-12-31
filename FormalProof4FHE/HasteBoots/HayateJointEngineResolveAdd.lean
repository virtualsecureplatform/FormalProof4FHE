module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveScan

@[expose] public section
/-! Trace checked_add, ok_or and the Result branch to a pushed prefix or to the overflow error. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

open HayateRustGroups (Packed)
namespace Outer
variable (x : Args) (out : Option Packed) (gs : Packed)
variable (ys : List ℕ) (i v : ℕ)

def inspect (z : Slot) : Site Item Unit :=
  ⟨49,(53,.ptr 35)::(57,z)::(scanning x gs ys i).keep,()⟩

theorem added :
    (code H x (some gs)).leads (fetched x gs ys i v) (inspect x gs ys i (add ys.sum v)) :=
  Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem extended (fit : ys.sum + v < 2^64) :
    (code H x (some gs)).leads (fetched x gs ys i v) (scanning x gs (ys ++ [v]) i) := by
  apply (added H x gs ys i v).trans
  have eq : integers (partials (ys ++ [v])) =
      (integers (partials ys)).snoc (.word (ys.sum+v)) := by
    rw [partials_snoc,integers,integers,ofList_snoc]
  rw [add,ite_eq_left fit]
  conv => rhs; unfold scanning state; rw [eq]
  exact Code.path 5 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem overflow (bad : 2^64 ≤ ys.sum + v) :
    (code H x (some gs)).agrees (fetched x gs ys i v) wrong () True := by
  apply (added H x gs ys i v).agree
  rw [add,ite_eq_right (Nat.not_lt.mpr bad)]
  refine (Code.ends (ans := wrong) (out := ()) 7 ?_).change (by simp)
  intro b
  change Progress.returned (Cell.data 1 _) () = Progress.returned (Cell.data 1 _) ()
  congr 2
  funext j
  match j with
  | 0 =>
    apply congrArg (Cell.data 0)
    funext k
    match k with
    | 0 | _+1 => rfl
  | _+1 => rfl

theorem advance (len : ys.length < 2^64) (lt : i < x.counts.len)
    (eq : x.counts.get i = .word v) (fit : ys.sum + v < 2^64) :
    (code H x (some gs)).leads (scanning x gs ys i) (scanning x gs (ys ++ [v]) (i+1)) :=
  (more H x gs ys i v lt eq).trans ((read_last H x gs ys (i+1) v len).trans
    (extended H x gs ys (i+1) v fit))

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
