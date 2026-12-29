module
public import FormalProof4FHE.HasteBoots.HayateScalarWeights
public import FormalProof4FHE.HasteBoots.HayateGeometryAnswers

@[expose] public section
/-!
# Scalar evaluation on a lifted physical row

First restrict the low variables inside a row. The remaining
three coordinates select the lifted block, including any
duplicated rows and the zero blocks at positions 3 and 7.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarRow

open HayateGoldSix (K)
open HayateAtomic (F)
open HayateCandidates (Row folds_same)
open HayateMatrix (Table)
open HayateBase (up)
open HayateDeferredWeights (point atWord)
open HayateDeferredBytes (Question)
open HayateDeferredEval (low)
open HayateScalarMatrix (vector)
open HayateScalarQuery (Broadcast After cube)
open HayateScalarWeights (prefix_eval)
open HayatePullback (shifted)
open WhirSharedSumcheck (folds)
open FlatMatrixFold (index)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {q : Question} {xs : List K} {d : ℕ}

theorem pure_low (form : Broadcast q xs) (min : 4 ≤ d) (bound : d ≤ xs.length) (a : ℕ → F) :
    low d false q a = vector (folds (xs.take d) (fun i => up (a i)) 0) := by
  rw [low,prefix_eval form min bound]
  congr 1
  apply folds_same (d := 0) (xs.take d) _ 0 (by decide)
  intro i hi
  rw [zero_add,List.length_take,min_eq_left bound] at hi
  simp only [atWord,hi,↓reduceDIte]

theorem suffix (form : Broadcast q xs) (min : 4 ≤ d) : After q (d-3) (xs.drop d) := by
  obtain ⟨l,x,ys,len,rfl,_,after⟩ := form
  intro i y h
  rw [List.getElem?_drop,List.getElem?_append_right (by omega),
    show d+i-l.length = d-4+i+1 by omega,List.getElem?_cons_succ] at h
  rw [show d-3+i = 1+(d-4+i) by omega]
  exact after _ _ h

theorem high (form : Broadcast q xs) (size : xs.length = 21) (t : Table 3) (src : Row)
    (each : ∀ b : Fin 8, t ((index 3).symm b) = vector (folds (xs.take 18) src b.val)) :
    (point q 3 15).fold t = vector (folds xs src 0) := by
  have ht : t = cube 3 (vector ∘ folds (xs.take 18) src) := by
    funext c
    simpa only [Equiv.symm_apply_apply,cube,Function.comp_apply] using each (index 3 c)
  have step := HayateScalarQuery.tail (suffix (d := 18) form (by decide))
    (folds (xs.take 18) src)
  rw [List.length_drop,size,← HayateCube.append,List.take_append_drop] at step
  rw [ht]
  exact step

theorem block (form : Broadcast q xs) (min : 4 ≤ d) (bound : d ≤ xs.length)
    (a : ℕ → F) (src : Row) (b : ℕ)
    (words : ∀ i < 2^d, src (2^d*b+i) = up (a i)) :
    low d false q a = vector (folds (xs.take d) src b) := by
  rw [pure_low form min bound]
  have shift := shifted (xs.take d) src b 0
  rw [add_zero,List.length_take,min_eq_left bound] at shift
  rw [← shift]
  congr 1
  apply folds_same (d := 0) (xs.take d) _ 0 (by decide)
  intro i hi
  rw [zero_add,List.length_take,min_eq_left bound] at hi
  exact (words i hi).symm

end
end FormalProof4FHE.HasteBoots.HayateScalarRow
