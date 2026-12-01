module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire
public import FormalProof4FHE.HasteBoots.NativeGoldMatrixProduct
@[expose] public section

/-! Literal accumulator query maps. Carry products multiply on the left in
native order; no matrices are commuted. Every query update checks the actual
original vector index. All families refer to the same original sources. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries
open NativeGoldAccumulatorWire (Shape coefficientVariables rowVariables)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldMatrix (Matrix)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)

def zero (width : ℕ) : Option Matrix :=
  if width*width < 2^64 then NativeGoldMatrix.checked width (List.replicate (width*width) 0) else none
def identity (width : ℕ) : Option Matrix := NativeGoldMatrixWeights.start width
def selector (width : ℕ) (bit : Bool) (matrix : Matrix) : Option Pair :=
  (zero width).map (fun zeros => if bit then ⟨zeros,matrix⟩ else ⟨matrix,zeros⟩)
def matrixAdd (left right : Matrix) : Option Matrix :=
  NativeGoldMatrix.checked left.width ((left.values.zip right.values).map (fun pair => NativeGoldArithmetic.add pair.1 pair.2))
def replace (query : List Pair) (position : ℕ) (pair : Pair) : Option (List Pair) :=
  if position < query.length then some (query.set position pair) else none
def selectors (width c : ℕ) (bit : Bool) : ℕ → ℕ → List Pair → Option (List Pair)
  | 0,_,query => some query
  | count+1,position,query => (identity width).bind (fun unit => (selector width bit unit).bind (fun pair =>
      (replace query (c+position) pair).bind (selectors width c bit count (position+1))))
def selectBits (width c row : ℕ) : ℕ → ℕ → List Pair → Option (List Pair)
  | 0,_,query => some query
  | count+1,position,query => (identity width).bind (fun unit =>
      (selector width (decide ((row/2^position)%2 ≠ 0)) unit).bind (fun pair =>
        (replace query (c+position) pair).bind (selectBits width c row count (position+1))))
def selectRow (shape : Shape) (width : Usize) (base : List Pair) (row : ℕ) : Option (List Pair) :=
  (coefficientVariables shape width).bind (fun c => selectBits width.val c row (rowVariables shape) 0 base)
def carries (width c : ℕ) (base : List Pair) : ℕ → ℕ → Matrix → List (List Pair) → Option (List (List Pair) × Matrix)
  | 0,_,low,out => some (out,low)
  | count+1,position,low,out =>
      (selectors width c false position 0 base).bind (fun query =>
        (base[c+position]?).bind (fun pair =>
          (NativeGoldMatrixProduct.mul pair.zero low).bind (fun product =>
            (selector width true product).bind (fun selected =>
              (replace query (c+position) selected).bind (fun branch =>
                (NativeGoldMatrixProduct.mul pair.one low).bind (fun next =>
                  carries width c base count (position+1) next (out++[branch])))))))
def shiftQueries (shape : Shape) (width : Usize) (base : List Pair) : Option (List (List Pair)) :=
  (coefficientVariables shape width).bind (fun c =>
    let r := rowVariables shape
    if r = 0 then some [base] else
      (identity width.val).bind (fun low =>
        (carries width.val c base r 0 low []).bind (fun completed =>
          (selector width.val false completed.2).bind (fun selected =>
            (replace base c selected).bind (fun wrap =>
              (selectors width.val c false (r-1) 1 wrap).map (fun wrap => completed.1++[wrap]))))))
def halfQuery (width : Usize) (base : List Pair) (half : Bool) : Option (List Pair) :=
  base.getLast?.bind (fun last => (matrixAdd last.zero last.one).bind (fun sum =>
    (selector width.val half sum).bind (replace base (base.length-1))))
def families (shape : Shape) (width : Usize) (base : List Pair) : Option (List (List (List Pair))) :=
  (selectRow shape width base 0).bind (fun first =>
    (shiftQueries shape width base).bind (fun shifted =>
      (selectRow shape width base (shape.rounds.val-1)).bind (fun last =>
        (halfQuery width base false).bind (fun left =>
          (halfQuery width base true).map (fun right =>
            [base::first::shifted,[base],[base,left,right],[base,last],[base],[base],[base]])))))
def packFamily (family : List (List Pair)) : Option (Vector NativeGoldPcsWire.Query) :=
  (family.mapM NativeGoldPcsWire.fromPairs).bind NativeGoldNttRelationData.vector
def packed (families : List (List (List Pair))) : Option (Vector (Vector NativeGoldPcsWire.Query)) :=
  (families.mapM packFamily).bind NativeGoldNttRelationData.vector

theorem replace_length (query : List Pair) (position : ℕ) (pair : Pair) (out : List Pair)
    (computed : replace query position pair = some out) : out.length = query.length := by
  unfold replace at computed
  split at computed
  · cases Option.some.inj computed
    exact List.length_set
  · cases computed
theorem selectors_length (width c : ℕ) (bit : Bool) (count position : ℕ) (query out : List Pair)
    (computed : selectors width c bit count position query = some out) : out.length = query.length := by
  induction count generalizing position query with
  | zero => cases Option.some.inj computed; rfl
  | succ count ih =>
      obtain ⟨unit,_,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨pair,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨next,nextAt,rest⟩ := Option.bind_eq_some_iff.mp rest
      exact (ih _ _ rest).trans (replace_length _ _ _ _ nextAt)
theorem selectBits_length (width c row count position : ℕ) (query out : List Pair)
    (computed : selectBits width c row count position query = some out) : out.length = query.length := by
  induction count generalizing position query with
  | zero => cases Option.some.inj computed; rfl
  | succ count ih =>
      obtain ⟨unit,_,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨pair,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨next,nextAt,rest⟩ := Option.bind_eq_some_iff.mp rest
      exact (ih _ _ rest).trans (replace_length _ _ _ _ nextAt)
theorem selectRow_length (shape : Shape) (width : Usize) (base out : List Pair) (row : ℕ)
    (computed : selectRow shape width base row = some out) : out.length = base.length := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  exact selectBits_length _ _ _ _ _ _ _ rest
theorem carries_count (width c : ℕ) (base : List Pair) (count position : ℕ) (low : Matrix) (out : List (List Pair))
    (result : List (List Pair) × Matrix) (computed : carries width c base count position low out = some result) :
    result.1.length = out.length+count := by
  induction count generalizing position low out with
  | zero => cases Option.some.inj computed; rfl
  | succ count ih =>
      obtain ⟨query,_,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨pair,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨product,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨selected,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨branch,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨next,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      have length := ih _ _ _ rest
      simp only [List.length_append,List.length_singleton] at length
      omega
theorem shiftQueries_count (shape : Shape) (width : Usize) (base : List Pair) (out : List (List Pair))
    (computed : shiftQueries shape width base = some out) : out.length = rowVariables shape+1 := by
  obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  dsimp only at rest
  split at rest
  · rename_i zero
    cases Option.some.inj rest
    simp only [List.length_singleton,zero,Nat.zero_add]
  · obtain ⟨low,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨completed,completedAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨selected,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨wrap,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨last,_,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    have length := carries_count _ _ _ _ _ _ _ _ completedAt
    simp only [List.length_nil,Nat.zero_add] at length
    simp only [List.length_append,List.length_singleton,length]
theorem families_counts (shape : Shape) (width : Usize) (base : List Pair) (out : List (List (List Pair)))
    (computed : families shape width base = some out) :
    out.map List.length = [rowVariables shape+3,1,3,2,1,1,1] := by
  obtain ⟨first,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨shifted,shiftedAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨left,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨right,_,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,shiftQueries_count _ _ _ _ shiftedAt]
theorem packFamily_spec (family : List (List Pair)) (out : Vector NativeGoldPcsWire.Query) (computed : packFamily family = some out) :
    List.Forall₂ (fun raw query => query.models = raw) family out.val := by
  obtain ⟨queries,queriesAt,packedAt⟩ := Option.bind_eq_some_iff.mp computed
  rw [NativeGoldNttRelationData.vector_spec _ _ packedAt]
  exact (NativeGoldNttRelationData.mapM_related _ _ _ queriesAt).imp (fun _ _ computed => NativeGoldPcsWire.fromPairs_spec _ _ computed)
theorem packed_spec (families : List (List (List Pair))) (out : Vector (Vector NativeGoldPcsWire.Query)) (computed : packed families = some out) :
    List.Forall₂ (fun family queries => List.Forall₂ (fun raw query => query.models = raw) family queries.val) families out.val := by
  obtain ⟨queries,queriesAt,packedAt⟩ := Option.bind_eq_some_iff.mp computed
  rw [NativeGoldNttRelationData.vector_spec _ _ packedAt]
  exact (NativeGoldNttRelationData.mapM_related _ _ _ queriesAt).imp (fun _ _ computed => packFamily_spec _ _ computed)

end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries
