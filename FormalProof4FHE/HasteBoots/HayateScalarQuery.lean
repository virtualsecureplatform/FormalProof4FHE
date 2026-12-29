module
public import FormalProof4FHE.HasteBoots.HayateScalarMatrix

@[expose] public section
/-!
# From a scalar lookup query to the ordinary multilinear evaluation

At the first matrix pair, eight consecutive words form a lane
block. The low bits select that block's value. All subsequent
matrices multiply the six extension coefficients with zero padding.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarQuery

open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open HayateDeferredWeights (point pair)
open HayateDeferredBytes (Question)
open HayateScalarMatrix (initial later vector element mix select)
open HayateMatrix (Table)
open HayateCandidates (Row)
open HayateOpening (weights)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open WhirSharedSumcheck (fold folds)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 19000

def After (q : Question) (j : ℕ) (xs : List K) :=
  ∀ i x, xs[i]? = some x → pair q (j+i) = later x

def Broadcast (q : Question) (point : List K) :=
  ∃ (lanes : List K) (x : K) (xs : List K), lanes.length = 3 ∧
    point = lanes ++ (x :: xs) ∧ pair q 0 = initial lanes x ∧ After q 1 xs

def cube (m : ℕ) (v : ℕ → V) : Table m := fun c => v (index m c).val

def pack (a : ℕ → F) (i : ℕ) : V := fun j => a (8*i+j.val)

variable {q : Question} {j : ℕ} {xs lanes : List K} {x : K}

theorem head (h : After q j (x :: xs)) :
    pair q j = later x ∧ After q (j+1) xs := by
  refine ⟨h 0 x rfl,?_⟩
  intro i y e
  rw [show j+1+i = j+(i+1) by omega]
  exact h (i+1) y e

theorem take (h : After q j xs) (n : ℕ) : After q j (xs.take n) := by
  intro i y e
  rw [List.getElem?_take] at e
  split at e
  · exact h i y e
  contradiction

theorem selected (size : lanes.length = 3) (a : ℕ → F) (i : ℕ) :
    select lanes (pack a i) = folds lanes (fun j => up (a j)) i := by
  rw [select,HayateStack.at_block,size,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem advance (x : K) (n : ℕ) (a : Row) :
    foldFirst (later x) (cube (n+1) (vector ∘ a)) = cube n (vector ∘ fold a x) := by
  funext c
  simp only [foldFirst,cube,Fintype.sum_bool,index_succ_val,Function.comp_apply,later,
    HayateScalarMatrix.extension,HayateScalarMatrix.add,mix,ite_true,Bool.false_eq_true,
    ite_false,Nat.add_zero,fold]
  congr 1
  ring

theorem tail (h : After q j xs) (a : Row) :
    (point q xs.length j).fold (cube _ (vector ∘ a)) = vector (folds xs a 0) := by
  induction xs generalizing j a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e,h⟩ := head h
    change (point q xs.length (j+1)).fold (foldFirst (pair q j)
      (cube (xs.length+1) (vector ∘ a))) = _
    rw [e,advance]
    exact ih h _

theorem begin_fold (size : lanes.length = 3) (x : K) (n : ℕ) (a : ℕ → F) :
    foldFirst (initial lanes x) (cube (n+1) (pack a)) =
      cube n (vector ∘ fold (folds lanes (fun j => up (a j))) x) := by
  funext c
  simp only [foldFirst,cube,Fintype.sum_bool,index_succ_val,Function.comp_apply,
    HayateScalarMatrix.first,selected size,HayateScalarMatrix.add,mix,ite_true,
    Bool.false_eq_true,ite_false,Nat.add_zero,fold]
  congr 1
  ring

theorem evaluation (h : Broadcast q xs) (a : ℕ → F) :
    (point q (xs.length-3) 0).fold (cube _ (pack a)) =
      vector (folds xs (fun i => up (a i)) 0) := by
  obtain ⟨l,x,ys,len,rfl,init,rest⟩ := h
  rw [show (l ++ x :: ys).length - 3 = ys.length+1 by simp [len]]
  change (point q ys.length 1).fold (foldFirst (pair q 0) (cube (ys.length+1) (pack a))) = _
  rw [init,begin_fold len,tail rest,HayateCube.append,folds]

theorem scalar (h : Broadcast q xs) (a : ℕ → F) :
    element ((point q (xs.length-3) 0).fold (cube _ (pack a))) =
      folds xs (fun i => up (a i)) 0 := by
  rw [evaluation h,HayateScalarMatrix.read]

end
end FormalProof4FHE.HasteBoots.HayateScalarQuery
