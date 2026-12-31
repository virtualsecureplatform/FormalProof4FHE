module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveResult

@[expose] public section
/-! Identify the offset array with Rust's scan of physical counts and the entries of the flattened variable-width row intervals. -/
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

def partials (xs : List ℕ) := xs.scanl (·+·) 0

theorem partials_length (xs : List ℕ) : (partials xs).length = xs.length + 1 :=
  List.length_scanl

theorem partials_snoc (xs : List ℕ) (n : ℕ) :
    partials (xs ++ [n]) = partials xs ++ [xs.sum+n] := by
  rw [partials,List.scanl_append,List.sum_eq_foldl]
  simp [partials,List.scanl_cons]

theorem left_sum (h : Fin t → ℕ) (s : Fin t) :
    ((List.ofFn h).take s.val).sum = WhirTableRows.offset h s := by
  have eq : (List.ofFn h).take s.val = List.ofFn (fun i : Fin s.val => h (Fin.castLE s.isLt.le i)) := by
    refine List.ext_getElem (by simp) ?_
    intro i _ _
    rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  rw [eq,List.sum_ofFn]
  rfl

theorem lower (h : Fin t → ℕ) (s : Fin t) :
    (partials (List.ofFn h))[s.val]? = some (WhirTableRows.offset h s) := by
  rw [partials,List.getElem?_scanl,List.length_ofFn,ite_eq_left s.isLt.le,
    ← List.sum_eq_foldl,left_sum]

theorem upper (h : Fin t → ℕ) (s : Fin t) :
    (partials (List.ofFn h))[s.val+1]? = some (WhirTableRows.offset h s + h s) := by
  have lt : s.val < (List.ofFn h).length := by simpa only [List.length_ofFn] using s.isLt
  rw [partials,List.getElem?_scanl,ite_eq_left (Nat.succ_le_of_lt lt),← List.sum_eq_foldl,
    List.take_succ_eq_append_getElem lt,List.sum_append,left_sum,List.getElem_ofFn,List.sum_singleton]

def blocks (l h : Fin t → ℕ) := List.ofFn fun s => List.range' (l s) (h s)

theorem block_length (l h : Fin t → ℕ) :
    (blocks l h).flatten.length = ∑ i, h i := by
  simp only [blocks,List.length_flatten,List.map_ofFn,Function.comp_def,
    List.length_range',List.sum_ofFn]

theorem block_offset (l h : Fin t → ℕ) (s : Fin t) :
    ((blocks l h).take s.val).flatten.length = WhirTableRows.offset h s := by
  simp only [blocks,List.length_flatten,List.map_take,List.map_ofFn,Function.comp_def,
    List.length_range',left_sum]

theorem block_get (l h : Fin t → ℕ) (s : Fin t) (k : Fin (h s)) :
    (blocks l h).flatten[(finSigmaFinEquiv (n := h) ⟨s,k⟩).val]? = some (l s + k.val) := by
  have lt : s.val < (blocks l h).length := by simpa only [blocks,List.length_ofFn] using s.isLt
  have eq : blocks l h = (blocks l h).take s.val ++
      List.range' (l s) (h s) :: (blocks l h).drop (s.val+1) := by
    have step := List.take_append_drop s.val (blocks l h)
    rw [List.drop_eq_getElem_cons lt] at step
    simpa only [blocks,List.getElem_ofFn] using step.symm
  have idx : (finSigmaFinEquiv (n := h) ⟨s,k⟩).val =
      ((blocks l h).take s.val).flatten.length + k.val := by
    rw [block_offset,finSigmaFinEquiv_apply]
    rfl
  rw [eq,List.flatten_append,List.flatten_cons,idx,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simp),
    List.getElem?_range' k.isLt,one_mul]

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
