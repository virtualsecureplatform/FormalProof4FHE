module
public import FormalProof4FHE.HasteBoots.HayateJointNativeCheck
public import FormalProof4FHE.HasteBoots.HayateJointDeferredReturn

@[expose] public section
/-! The generated target slices give the global
coordinates in the sparse terminal, even if two stages reuse
a table in different positions. -/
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

open HayateSwitch.Source
open Library.Deferred (segments segment)
open WhirTableRows (offset)
variable {X : Type}

theorem advance (rows : Fin (n+1) → ℕ) (j : Fin n) :
    offset rows j.succ = rows 0 + offset (fun i => rows i.succ) j := by
  unfold offset
  erw [Fin.sum_univ_succ (n := j.val)]
  rfl

theorem segment_order (rows : Fin n → ℕ) (get : ℕ → Cell X) (start : ℕ) :
    segments get start (List.ofFn rows) =
      List.ofFn fun j => segment get (start + offset rows j) (rows j) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,segments,List.ofFn_succ,ih]
    have h : offset rows 0 = 0 := by simp [offset]
    simp only [h,add_zero,advance,add_assoc]

def splitTargets (p : HayateReadRows.Plan r) (get : ℕ → Cell X) :=
  ofList id (segments get 0 (List.ofFn p.layout.rows))

theorem ofFn_get (f : Fin n → Cell X) (j : Fin n) :
    (ofList id (List.ofFn f)).get j.val = f j := by
  change ((List.ofFn f)[j.val]?.map id).getD .empty = _
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
  rfl

theorem row_slice (p : HayateReadRows.Plan r) (get : ℕ → Cell X) (j : Fin p.count) :
    (splitTargets p get).get j.val =
      .vector (p.layout.rows j) (fun i => get (offset p.layout.rows j + i)) := by
  rw [splitTargets,segment_order]
  rw [ofFn_get,zero_add]
  rfl

theorem global_slice (p : HayateReadRows.Plan r) (get : ℕ → Cell X) (j : Fin p.count)
    (k : Fin (p.layout.rows j)) :
    get (offset p.layout.rows j + k.val) = get (p.global j k).val := by
  rw [p.offset]

theorem total_rows (p : HayateReadRows.Plan r) : (List.ofFn p.layout.rows).sum = r := by
  rw [List.sum_ofFn]
  exact p.size

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
