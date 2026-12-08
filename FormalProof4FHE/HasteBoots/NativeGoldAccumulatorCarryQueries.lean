module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCorrection
public import FormalProof4FHE.HasteBoots.AccumulatorShiftQueries
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCarryQueries
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldMatrix (Matrix)
open NativeGoldMatrixWeights (value)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldAccumulatorQueries (selectors carries selector)
open NativeGoldAccumulatorRowQuery (bitPair)
open NativeGoldPackedFoldQuery (query query_list)
open PackedSumcheckSubclaim (Query)
open NativeFields (Goldilocks)
noncomputable section

private theorem zero_value : value 4 ⟨4,List.replicate 16 0⟩ = 0 := by
  funext r c
  have inside := NativeGoldMatrixMeaning.address_bound 4 r c
  change NativeFieldRepresentation.goldValue ((List.replicate 16 (0 : NativeFieldRepresentation.GoldWord))[r.val*4+c.val]?.getD 0) = 0
  rw [List.getElem?_replicate,ite_eq_left inside]
  rfl

theorem selector_value (bit : Bool) (matrix : Matrix) (p : Pair) (ok : selector 4 bit matrix = some p) :
    pairValue 4 p = AccumulatorShiftQueries.selector bit (value 4 matrix) := by
  have z : NativeGoldAccumulatorQueries.zero 4 = some ⟨4,List.replicate 16 0⟩ := by decide +kernel
  rw [selector,z,Option.map_some] at ok
  cases Option.some.inj ok
  funext b
  cases bit <;> cases b <;> first | exact zero_value | rfl

theorem unit_value (bit : Bool) :
    pairValue 4 (bitPair bit) = AccumulatorShiftQueries.selector bit 1 := by
  rw [← NativeGoldMatrixWeights.identity_value 4]
  apply selector_value
  cases bit <;> decide +kernel

/-- The low selectors replace a contiguous run of row challenges by
identity/zero pairs and preserve the surrounding coefficient and half draws. -/
theorem selectors_eq (c position : ℕ) (front past back : List Pair) (bit : Bool)
    (length : front.length = c+position) :
    selectors 4 c bit past.length position (front++past++back) =
      some (front++List.replicate past.length (bitPair bit)++back) := by
  induction past generalizing position front with
  | nil => simp [selectors]
  | cons p rest ih =>
    have unit : NativeGoldAccumulatorQueries.identity 4 = some (NativeGoldMatrixWeights.identity 4) := by decide +kernel
    have sel : selector 4 bit (NativeGoldMatrixWeights.identity 4) = some (bitPair bit) := by cases bit <;> decide +kernel
    have replace : NativeGoldAccumulatorQueries.replace (front++(p::rest)++back) (c+position) (bitPair bit) =
        some ((front++[bitPair bit])++rest++back) := by
      simp [NativeGoldAccumulatorQueries.replace,←length,List.append_assoc]
    have next := ih (position+1) (front++[bitPair bit]) (by simp [length,Nat.add_assoc])
    rw [List.length_cons,selectors,unit,Option.bind_some,sel,Option.bind_some,replace,Option.bind_some,next]
    simp [List.replicate_succ,List.append_assoc]

def encodeBranch {n : ℕ} (front : List Pair) (used : ℕ) (back : List Pair) (branch : Query Goldilocks 4 n) :=
  front.map (pairValue 4) ++ List.replicate used (AccumulatorShiftQueries.selector false 1) ++
    branch.toList ++ back.map (pairValue 4)

private theorem query_nil : query 4 [] = .nil := rfl
private theorem query_cons (p : Pair) (rest : List Pair) :
    query 4 (p::rest) = .cons (pairValue 4 p) (query 4 rest) := rfl

/-- Actual non-wrap queries, in the order appended by the native loop, and
the accumulated all-ones matrix used by the wrap query. -/
theorem carries_value (front past middle back : List Pair) (low : Matrix) (out : List (List Pair))
    (result : List (List Pair) × Matrix) (width : low.width = 4)
    (ok : carries 4 front.length (front++past++middle++back) middle.length past.length low out = some result) :
    result.1.map (List.map (pairValue 4)) = out.map (List.map (pairValue 4)) ++
      (AccumulatorShiftQueries.carries (query 4 middle) (value 4 low)).map (encodeBranch front past.length back) ∧
    result.2.width = 4 ∧ value 4 result.2 = AccumulatorShiftQueries.ones (query 4 middle) (value 4 low) := by
  induction middle generalizing past low out with
  | nil =>
    cases Option.some.inj ok
    exact ⟨by simp [query_nil,AccumulatorShiftQueries.carries],width,rfl⟩
  | cons p rest ih =>
    obtain ⟨zeros,zeroAt,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pair,pairAt,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨prod,prodAt,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨selected,sel,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨branch,branchAt,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨nextLow,lowAt,tail⟩ := Option.bind_eq_some_iff.mp next
    have paired : pair = p := by
      have l : (front++past).length = front.length+past.length := List.length_append
      rw [←l,List.append_assoc (front++past),List.getElem?_append_right (by omega),Nat.sub_self] at pairAt
      exact (Option.some.inj pairAt).symm
    subst pair
    have zs := selectors_eq front.length 0 front past ((p::rest)++back) false (by simp)
    simp only [List.append_assoc] at zs zeroAt
    cases Option.some.inj (zs.symm.trans zeroAt)
    let initial := front ++ List.replicate past.length (bitPair false)
    have len : initial.length = front.length+past.length := by simp [initial]
    have setAt : NativeGoldAccumulatorQueries.replace (initial ++ (p::rest) ++ back) (front.length+past.length) selected =
      some (initial ++ selected::rest ++ back) := by simp [NativeGoldAccumulatorQueries.replace,←len,List.append_assoc]
    simp only [initial,List.append_assoc] at setAt
    cases Option.some.inj (setAt.symm.trans branchAt)
    have lo := NativeGoldAccumulatorCorrection.product _ _ _ width lowAt
    have prodVal := (NativeGoldAccumulatorCorrection.product _ _ _ width prodAt).2
    have tailEq := ih (past++[p]) nextLow (out++[front ++ List.replicate past.length (bitPair false) ++ ((selected::rest) ++ back)]) lo.1
      (by simpa only [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append] using tail)
    refine ⟨?_,tailEq.2.1,?_⟩
    · rw [tailEq.1,lo.2]
      simp only [query_cons,AccumulatorShiftQueries.carries,List.map_cons,List.map_append,List.map_nil,
        List.map_map,List.map_replicate,unit_value,selector_value true prod selected sel,prodVal,encodeBranch,
        Query.toList,query_list,List.length_append,List.length_singleton,List.append_assoc,List.nil_append,
        List.cons_append,Function.comp_def]
      congr 2
      apply List.map_congr_left
      intro q _
      simp [encodeBranch,List.replicate_add,List.append_assoc]
    · exact tailEq.2.2.trans (by rw [lo.2]; rfl)

private theorem zeros_list (n : ℕ) : (AccumulatorShiftQueries.zeros n : Query Goldilocks 4 n).toList =
    List.replicate n (AccumulatorShiftQueries.selector false 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AccumulatorShiftQueries.zeros,Query.toList,List.replicate_succ,ih]

/-- All native shifted queries, including the final wrap query, encode the
abstract cyclic shift with the original coefficient prefix and half suffix. -/
theorem shifted_value (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (four : width.val = 4) (front middle back : List Pair)
    (c : NativeGoldAccumulatorWire.coefficientVariables shape width = some front.length)
    (r : NativeGoldAccumulatorWire.rowVariables shape = middle.length) (branches : List (List Pair))
    (ok : NativeGoldAccumulatorQueries.shiftQueries shape width (front++middle++back) = some branches) :
    branches.map (List.map (pairValue 4)) =
      (AccumulatorShiftQueries.shifted (query 4 middle)).map (encodeBranch front 0 back) := by
  unfold NativeGoldAccumulatorQueries.shiftQueries at ok
  rw [c,Option.bind_some,r,four] at ok
  cases middle with
  | nil =>
    cases Option.some.inj ok
    simp [query_nil,AccumulatorShiftQueries.shifted,encodeBranch,Query.toList]
  | cons p rest =>
    have ident : NativeGoldAccumulatorQueries.identity 4 = some (NativeGoldMatrixWeights.identity 4) := by decide +kernel
    simp only [List.length_cons,Nat.add_one_ne_zero,ite_false,ident,Option.bind_some] at ok
    obtain ⟨result,carried,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨selected,sel,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨wrap,wrapAt,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨last,lastAt,eq⟩ := Option.map_eq_some_iff.mp next
    have meaning := carries_value front [] (p::rest) back (NativeGoldMatrixWeights.identity 4) [] result rfl
      (by simpa only [List.append_nil,List.length_nil,List.length_cons] using carried)
    have setAt : NativeGoldAccumulatorQueries.replace (front++(p::rest)++back) front.length selected =
        some ((front++[selected])++rest++back) := by simp [NativeGoldAccumulatorQueries.replace,List.append_assoc]
    cases Option.some.inj (setAt.symm.trans wrapAt)
    have zeros := selectors_eq front.length 1 (front++[selected]) rest back false (by simp)
    simp only [Nat.add_sub_cancel] at lastAt
    cases Option.some.inj (zeros.symm.trans lastAt)
    rw [←eq,List.map_append,meaning.1]
    simp only [query_cons,AccumulatorShiftQueries.shifted,List.map_append,List.map_cons,List.map_nil,List.nil_append,
      NativeGoldMatrixWeights.identity_value,encodeBranch,List.replicate_zero,List.append_nil,
      AccumulatorShiftQueries.wrap,Query.toList,zeros_list,selector_value false _ _ sel,meaning.2.2,
      List.map_replicate,unit_value,List.append_assoc,List.cons_append,List.length_nil]


end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCarryQueries
