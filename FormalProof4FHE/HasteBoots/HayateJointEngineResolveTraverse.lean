module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveAdd

@[expose] public section
/-! Carry the initialized offsets over an arbitrary physical row list. A bounded total prevents overflow at every prefix. -/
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

theorem piece (j : ℕ) : (ys.take j).sum ≤ ys.sum := by
  have eq := congrArg List.sum (List.take_append_drop j ys)
  rw [List.sum_append] at eq
  omega

theorem scanned (eq : x.counts = integers ys) (limit : ys.length < 2^64) (fit : ys.sum < 2^64)
    (le : i ≤ ys.length) :
    (code H x (some gs)).leads (scanning x gs [] 0) (scanning x gs (ys.take i) i) := by
  induction i with
  | zero =>
    rw [List.take_zero]
    exact Code.path 0 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  | succ i ih =>
    have lt : i < ys.length := le
    have read : x.counts.get i = .word ys[i] := by
      rw [eq,integers]
      exact ofList_get _ _ (List.getElem?_eq_getElem lt)
    have next : (ys.take i).sum + ys[i] < 2^64 := by
      have good := (piece ys (i+1)).trans_lt fit
      rw [List.take_succ_eq_append_getElem lt,List.sum_append,List.sum_singleton] at good
      exact good
    rw [List.take_succ_eq_append_getElem lt]
    apply (ih lt.le).trans
    exact advance H x gs _ _ _ (by rw [List.length_take]; omega) (by rw [eq]; exact lt) read next

theorem offsets (head : x.trees.len = x.roots.len) (same : x.roots.len = x.counts.len)
    (eq : x.counts = integers ys) (limit : ys.length < 2^64) (fit : ys.sum < 2^64) :
    (code H x (some gs)).leads x.entry (gathered x gs ys) := by
  have go := scanned H x gs ys ys.length eq limit fit le_rfl
  rw [List.take_length] at go
  have endp := done H x gs ys
  rw [show x.counts.len = ys.length by rw [eq]; rfl] at endp
  exact (enter H x gs head same).trans (go.trans endp)

def capture : Capture := ⟨x.counts,x.ctx,x.roots,integers (partials ys)⟩

def iterator : Site Item Unit :=
  ⟨46,[(65,.pair (capture x ys).cell (Index.list gs).cell)],()⟩

theorem closure_env (b : Bank Item) :
    ((code H x (some gs)).before (gathered x gs ys) b 1 44).slots 68 = (capture x ys).cell := by
  apply congrArg (Cell.data 0)
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem map :
    (code H x (some gs)).leads (gathered x gs ys) (iterator x gs ys) := by
  let mem := fun b => (code H x (some gs)).before (gathered x gs ys) b 1 44
  refine Code.hop 2 (m := fun b => (mem b).write 65
    (.pair (capture x ys).cell (Index.list gs).cell)) ?_ (fun _ => ⟨rfl,rfl,trivial⟩)
  intro b
  refine Code.call (id := 91) (args := [(Index.list gs).cell,(capture x ys).cell]) 1 44 rfl ?_ rfl
  rw [← closure_env H x gs ys b]
  rfl

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
