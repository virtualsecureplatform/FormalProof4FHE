module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery
@[expose] public section

/-! One original source is folded through the recorded tail in native order.
Natural addresses avoid changing the source when the remaining dimension
decreases. Every semantic claim sums only its bounded Boolean cube. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldTailSource
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedMeaning (pairValue)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open scoped BigOperators Matrix
noncomputable section

def extend (width n : ℕ) (source : MatrixFold.Cube n → Fin width → Goldilocks) (position : ℕ) : Fin width → Goldilocks :=
  if bound : position < 2^n then source ((FlatMatrixFold.index n).symm ⟨position,bound⟩) else 0
theorem extend_index (width n : ℕ) (source : MatrixFold.Cube n → Fin width → Goldilocks) (cell : MatrixFold.Cube n) :
    extend width n source (FlatMatrixFold.index n cell).val = source cell := by
  rw [extend,dite_eq_left (FlatMatrixFold.index n cell).isLt]
  exact congrArg source ((FlatMatrixFold.index n).symm_apply_apply cell)

def step (width : ℕ) (pair : Pair) (source : ℕ → Fin width → Goldilocks) (position : ℕ) : Fin width → Goldilocks :=
  pairValue width pair false *ᵥ source (2*position) + pairValue width pair true *ᵥ source (2*position+1)
def fold (width : ℕ) : List Pair → (ℕ → Fin width → Goldilocks) → ℕ → Fin width → Goldilocks
  | [],source => source
  | pair::rest,source => fold width rest (step width pair source)
def tables {Factor : Type} (width : ℕ) (pairs : List Pair) (source : Factor → ℕ → Fin width → Goldilocks) :=
  fun factor => fold width pairs (source factor)
theorem fold_append (width : ℕ) (front back : List Pair) (source : ℕ → Fin width → Goldilocks) :
    fold width (front++back) source = fold width back (fold width front source) := by
  induction front generalizing source with
  | nil => rfl
  | cons pair rest ih => exact ih (step width pair source)
theorem tables_cons {Factor : Type} (width : ℕ) (pair : Pair) (rest : List Pair)
    (source : Factor → ℕ → Fin width → Goldilocks) :
    tables width (pair::rest) source = tables width rest (fun factor => step width pair (source factor)) := rfl
theorem tables_append {Factor : Type} (width : ℕ) (front back : List Pair) (source : Factor → ℕ → Fin width → Goldilocks) :
    tables width (front++back) source = tables width back (tables width front source) := by
  funext factor
  exact fold_append width front back (source factor)
theorem step_cube (width n : ℕ) (pair : Pair) (source : ℕ → Fin width → Goldilocks) :
    MatrixFold.foldFirst (pairValue width pair) (fun cell => source (FlatMatrixFold.index (n+1) cell).val) =
      fun cell => step width pair source (FlatMatrixFold.index n cell).val := by
  funext cell
  simp only [MatrixFold.foldFirst,Fintype.sum_bool,FlatMatrixFold.index_succ_val,step,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
  exact add_comm _ _
theorem fold_cube (width : ℕ) (pairs : List Pair) (source : ℕ → Fin width → Goldilocks) :
    MatrixFold.foldAll (pairs.map (pairValue width))
      (fun cell => source (FlatMatrixFold.index (pairs.map (pairValue width)).length cell).val) = fold width pairs source 0 := by
  induction pairs generalizing source with
  | nil => rfl
  | cons pair rest ih =>
      change MatrixFold.foldAll (rest.map (pairValue width))
        (MatrixFold.foldFirst (pairValue width pair) (fun cell => source (FlatMatrixFold.index ((rest.map (pairValue width)).length+1) cell).val)) = _
      rw [step_cube]
      exact ih (step width pair source)
theorem query_fold (width : ℕ) (pairs : List Pair) (source : ℕ → Fin width → Goldilocks) :
    (NativeGoldPackedFoldQuery.query width pairs).fold
      (fun cell => source (FlatMatrixFold.index pairs.length cell).val) = fold width pairs source 0 := by
  induction pairs generalizing source with
  | nil => rfl
  | cons pair rest ih =>
      change (NativeGoldPackedFoldQuery.query width rest).fold
        (MatrixFold.foldFirst (pairValue width pair) (fun cell => source (FlatMatrixFold.index (rest.length+1) cell).val)) = _
      rw [step_cube]
      exact ih (step width pair source)
theorem evaluation (table : NativeGoldPackedFold.Table) (pairs : List Pair) (result : List GoldWord)
    (computed : NativeGoldPackedFold.evaluate table pairs = some result) :
    result.map goldValue = List.ofFn (fold table.width pairs (NativeGoldPackedMeaning.value table) 0) :=
  (NativeGoldPackedFoldQuery.evaluation table pairs result computed).trans (congrArg List.ofFn (query_fold _ _ _))
theorem query_extend (width : ℕ) (pairs : List Pair) (source : MatrixFold.Cube pairs.length → Fin width → Goldilocks) :
    fold width pairs (extend width pairs.length source) 0 = (NativeGoldPackedFoldQuery.query width pairs).fold source := by
  have folded := query_fold width pairs (extend width pairs.length source)
  have same : (fun cell => extend width pairs.length source (FlatMatrixFold.index pairs.length cell).val) = source := by
    funext cell
    exact extend_index width pairs.length source cell
  rw [same] at folded
  exact folded.symm

variable {Factor Term : Type} [Fintype Term]
def sum (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width dimension : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) : Fin width → Goldilocks :=
  PackedSumcheckExecution.sum arity coefficient indices (fun factor cell => source factor (FlatMatrixFold.index dimension cell).val)
def Truth (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width dimension : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) (rows : List (List GoldWord)) : Prop :=
  rows.map (List.map goldValue) = [List.ofFn (sum arity coefficient indices width dimension source)]
def roundTables (width n : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) :
    Factor → Bool → MatrixFold.Cube n → Fin width → Goldilocks :=
  fun factor bit cell => source factor (2*(FlatMatrixFold.index n cell).val+(if bit then 1 else 0))
theorem truth_single (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width dimension : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) (row : List GoldWord) :
    Truth arity coefficient indices width dimension source [row] ↔
      row.map goldValue = List.ofFn (sum arity coefficient indices width dimension source) := by
  simp only [Truth,List.map_cons,List.map_nil,List.cons.injEq,and_true]
theorem sum_zero (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) :
    sum arity coefficient indices width 0 source =
      fun lane => PackedSumcheckRound.expression arity coefficient indices (fun factor => source factor 0 lane) := by
  funext lane
  change (∑ cell : Unit, PackedSumcheckRound.expression arity coefficient indices
    (fun factor => source factor (FlatMatrixFold.index 0 cell).val lane)) = _
  exact Fintype.sum_subsingleton (fun cell : Unit => PackedSumcheckRound.expression arity coefficient indices
    (fun factor => source factor (FlatMatrixFold.index 0 cell).val lane)) ()
theorem sum_succ (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width n : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) :
    sum arity coefficient indices width (n+1) source =
      PackedSumcheckRound.claim arity coefficient indices (roundTables width n source) := by
  funext lane
  change (∑ cell : Bool × MatrixFold.Cube n, PackedSumcheckRound.expression arity coefficient indices
    (fun factor => source factor (FlatMatrixFold.index (n+1) cell).val lane)) = _
  simp only [PackedSumcheckRound.claim,roundTables,Fintype.sum_prod_type,Fintype.sum_bool,
    FlatMatrixFold.index_succ_val,Finset.sum_add_distrib]
  exact add_comm _ _
theorem sum_step (arity : Term → ℕ) (coefficient : Term → Goldilocks) (indices : (term : Term) → Fin (arity term) → Factor)
    (width n : ℕ) (source : Factor → ℕ → Fin width → Goldilocks) (pair : Pair)
    (nodes : PackedSumcheckRound.Node width ↪ Goldilocks) (challenge : Fin width → Goldilocks)
    (paired : pairValue width pair = PackedSumcheckRound.challengePair nodes challenge) :
    sum arity coefficient indices width n (fun factor => step width pair (source factor)) =
      fun lane => (PackedSumcheckRound.polynomial nodes arity coefficient indices (roundTables width n source)).eval (challenge lane) := by
  funext lane
  rw [PackedSumcheckRound.polynomial_fold]
  simp only [sum,PackedSumcheckExecution.sum,roundTables,step,paired,Fintype.sum_bool,
    Bool.false_eq_true,ite_false,ite_true,zero_add,Finset.sum_apply,Pi.add_apply,add_comm]

end
end FormalProof4FHE.HasteBoots.NativeGoldTailSource
