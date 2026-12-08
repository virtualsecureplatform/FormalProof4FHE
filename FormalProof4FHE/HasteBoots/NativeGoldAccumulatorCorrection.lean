module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorEndpointValues
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCorrection
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldMatrix (Matrix validate)
open NativeGoldMatrixWeights (value)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldTailSource (step fold)
open NativeFields (Goldilocks)
open scoped Matrix
noncomputable section

/-- The native product in a row-weight computation acts on the accumulated
vector on the left, including when its words have lazy field representatives. -/
theorem product (left low out : Matrix) (width : low.width = 4)
    (success : NativeGoldMatrixProduct.mul left low = some out) :
    out.width = 4 ∧ value 4 out = value 4 left * value 4 low := by
  by_cases hl : validate left left.width = true
  · by_cases hr : validate low left.width = true
    · have same := ((NativeGoldMatrix.validate_iff low left.width).mp hr).2.1
      have four : left.width = 4 := same.symm.trans width
      rw [four] at hl hr
      rw [NativeGoldMatrixProduct.mul_success 4 left low hl hr] at success
      cases Option.some.inj success
      exact ⟨rfl,NativeGoldMatrixWeights.result_value 4 left low hl hr⟩
    · rw [NativeGoldMatrixProduct.mul_invalid_right _ _ hl hr] at success
      contradiction
  · rw [NativeGoldMatrixProduct.mul_invalid_left _ _ hl] at success
    contradiction

def spike (row : ℕ) (v : Fin 4 → Goldilocks) (cell : ℕ) := if cell = row then v else 0

theorem step_spike (p : Pair) (row : ℕ) (v : Fin 4 → Goldilocks) :
    step 4 p (spike row v) =
      spike (row/2) (pairValue 4 p (decide (row%2 ≠ 0)) *ᵥ v) := by
  funext j
  by_cases h : j = row/2
  · rcases Nat.mod_two_eq_zero_or_one row with even | odd
    · simp [step,spike,h,even,show 2*(row/2) = row by omega]
    · simp [step,spike,h,odd,show 2*(row/2) ≠ row by omega,show 2*(row/2)+1 = row by omega]
  · simp [step,spike,h,show 2*j ≠ row by omega,show 2*j+1 ≠ row by omega]

/-- A successful native row-weight loop folds a vector supported on the
selected row through exactly the matrices read by the loop. -/
theorem weightLoop (c row position : ℕ) (front middle back : List Pair) (low out : Matrix)
    (length : front.length = c+position) (width : low.width = 4)
    (success : NativeGoldAccumulatorChecks.weightLoop c row (front++middle++back) middle.length position low = some out)
    (v : Fin 4 → Goldilocks) :
    out.width = 4 ∧ fold 4 middle (spike (row/2^position) (value 4 low *ᵥ v)) =
      spike (row/2^(position+middle.length)) (value 4 out *ᵥ v) := by
  induction middle generalizing position front low with
  | nil =>
    cases Option.some.inj success
    exact ⟨width,by simp [fold]⟩
  | cons p rest ih =>
    have hit : (front++(p::rest)++back)[c+position]? = some p := by
      rw [List.append_assoc,←length,List.getElem?_append_right (by omega),Nat.sub_self]
      rfl
    simp only [List.length_cons,NativeGoldAccumulatorChecks.weightLoop,hit,Option.bind_some] at success
    obtain ⟨next,computed,continued⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨nextWidth,nextValue⟩ := product _ low next width computed
    have tailEq := ih (position+1) (front++[p]) next (by simp [length,Nat.add_assoc]) nextWidth
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using continued)
    refine ⟨tailEq.1,?_⟩
    rw [fold,step_spike,Nat.div_div_eq_div_mul,←pow_succ]
    rw [show position+(p::rest).length = position+1+rest.length by simp; omega,←tailEq.2]
    apply congrArg (fun x => fold 4 rest (spike (row/2^(position+1)) x))
    rw [nextValue,Matrix.mulVec_mulVec]
    rcases Nat.mod_two_eq_zero_or_one (row/2^position) with h | h <;> simp [pairValue,h]

theorem rowWeight (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (four : width.val = 4) (c : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8)
    (rows : NativeGoldAccumulatorWire.rowVariables shape = 10) (front middle : List Pair) (last : Pair)
    (size : front.length = 8) (rowSize : middle.length = 10) (row : ℕ) (small : row < 1024)
    (out : Matrix) (computed : NativeGoldAccumulatorChecks.rowWeight shape width (front++middle++[last]) row = some out) :
    out.width = 4 ∧ ∀ v : Fin 4 → Goldilocks, value 4 out *ᵥ v = fold 4 middle (spike row v) 0 := by
  unfold NativeGoldAccumulatorChecks.rowWeight at computed
  have unit : NativeGoldAccumulatorQueries.identity 4 = some (NativeGoldMatrixWeights.identity 4) := by decide +kernel
  rw [c,Option.bind_some,four,unit,Option.bind_some,rows,←rowSize] at computed
  have h := weightLoop 8 row 0 front middle [last] _ out size rfl computed
  refine ⟨(h 0).1,fun v => ?_⟩
  have eq := congrFun (h v).2 0
  simpa only [rowSize,pow_zero,Nat.div_one,Nat.zero_add,NativeGoldMatrixWeights.identity_value,Matrix.one_mulVec,
    show row/2^10 = 0 by omega,spike,ite_self,ite_true] using eq.symm

open NativeGoldAccumulatorEndpointValues (halfTable lanes)
open NativeFieldRepresentation (GoldWord)

/-- Evaluation of the public endpoint as a table supported at one padded row.
The half challenge acts after all ten row challenges. -/
def correction (front middle : List Pair) (last : Pair) (row : ℕ) (endpoint : NativeLookupRequestWire.Row) :=
  step 4 last (fun half => fold 4 middle (spike row (fold 4 front (halfTable endpoint half) 0)) 0) 0

/-- Full packed table with the public ciphertext in one padded row. -/
def correctionTable (row : ℕ) (ep : NativeLookupRequestWire.Row) (cell : ℕ) :=
  if cell/256%1024 = row then halfTable ep (cell/256/1024) (cell%256) else 0

private theorem fold_zero (pairs : List Pair) : fold 4 pairs 0 = 0 := by
  have h := NativeGoldNttCompressionRounds.fold_sub 4 pairs (0 : NativeGoldAccumulatorArithmeticMiss.Flat) 0
  simpa only [sub_self] using h

theorem fold_correctionTable (front middle : List Pair) (last : Pair) (row : ℕ)
    (ep : NativeLookupRequestWire.Row) (size : front.length = 8) (rowSize : middle.length = 10) :
    fold 4 (front++middle++[last]) (correctionTable row ep) 0 = correction front middle last row ep := by
  have coeff (block : ℕ) : fold 4 front (correctionTable row ep) block =
      if block%1024 = row then fold 4 front (halfTable ep (block/1024)) 0 else 0 := by
    have pack (j : ℕ) (bound : j < 256) : (256*block+j)/256 = block ∧ (256*block+j)%256 = j := by omega
    split
    · rename_i hit
      apply NativeGoldAccumulatorDuplicate.fold_block
      intro j bound
      rw [size] at bound ⊢
      change correctionTable row ep (256*block+j) = halfTable ep (block/1024) (256*0+j)
      simp only [correctionTable,(pack j bound).1,(pack j bound).2,hit,ite_true,Nat.mul_zero,Nat.zero_add]
    · rename_i miss
      rw [← show fold 4 front 0 0 = 0 by rw [fold_zero]; rfl]
      apply NativeGoldAccumulatorDuplicate.fold_block
      intro j bound
      rw [size] at bound ⊢
      change correctionTable row ep (256*block+j) = 0
      simp only [correctionTable,(pack j bound).1,ite_eq_right miss]
  have halves (half : ℕ) : fold 4 middle (fold 4 front (correctionTable row ep)) half =
      fold 4 middle (spike row (fold 4 front (halfTable ep half) 0)) 0 := by
    apply NativeGoldAccumulatorDuplicate.fold_block
    intro j bound
    rw [rowSize] at bound ⊢
    change fold 4 front (correctionTable row ep) (1024*half+j) = spike row _ (1024*0+j)
    rw [coeff,show (1024*half+j)%1024 = j by omega,show (1024*half+j)/1024 = half by omega]
    simp only [spike,Nat.mul_zero,Nat.zero_add]
  simp only [NativeGoldTailSource.fold_append,fold,correction,funext halves]

theorem prepared_corrections (shape : NativeGoldAccumulatorWire.Shape)
    (initial final : NativeLookupRequestWire.Row) (front middle : List Pair) (last : Pair)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Table) (expected : NativeGoldAccumulatorChecks.Expected)
    (computed : NativeGoldAccumulatorChecks.prepare shape initial final (front++middle++[last]) values = some expected)
    (four : expected.width.val = 4) (n : shape.polynomialSize.val = 1024)
    (padded : shape.paddedRounds.val = 1024) (rounds : shape.rounds.val ≤ 1024)
    (initialSize : initial.val.length = 2048) (finalSize : final.val.length = 2048)
    (size : front.length = 8) (rowSize : middle.length = 10) :
    lanes 4 expected.correctionInitial = correction front middle last (shape.paddedRounds.val-1) initial ∧
    lanes 4 expected.correctionFinal = correction front middle last (shape.rounds.val-1) final := by
  unfold NativeGoldAccumulatorChecks.prepare at computed
  obtain ⟨input,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨row,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨init,il,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨fin,fl,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨wrap,wrapAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,ma,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨endWeight,endAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,mb,eq⟩ := Option.map_eq_some_iff.mp rest
  subst expected
  let width : NativeUsizeMessage.Usize := ⟨row.val.length,row.property⟩
  change width.val = 4 at four
  have c : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8 := by
    unfold NativeGoldAccumulatorWire.coefficientVariables
    rw [four,n]
    decide +kernel
  have rows : NativeGoldAccumulatorWire.rowVariables shape = 10 := by
    rw [NativeGoldAccumulatorWire.rowVariables,padded]; decide
  let base := front++middle++[last]
  have take : base.take 8 = front := by dsimp [base]; rw [List.append_assoc,←size,List.take_left]
  have side (ep : NativeLookupRequestWire.Row) (len : ep.val.length = 2048) (halves : List (List GoldWord))
      (got : NativeGoldAccumulatorChecks.coefficientValues shape width base ep = some halves)
      (r : ℕ) (small : r < 1024) (weight : Matrix) (wr : NativeGoldAccumulatorChecks.rowWeight shape width base r = some weight)
      (v : List GoldWord) (mixed : NativeGoldAccumulatorChecks.mixHalves base halves weight = some v) :
      lanes 4 v = correction front middle last r ep := by
    obtain ⟨l,t,rfl,hl,ht⟩ := NativeGoldAccumulatorEndpointValues.coefficients shape width four c n base ep len halves got
    have weights := rowWeight shape width four c rows front middle last size rowSize r small weight wr
    rw [NativeGoldAccumulatorEndpointValues.mix base last (by simp [base]) l t v weight weights.1 mixed,
      hl,ht,take,weights.2,weights.2]
    rfl
  exact ⟨side initial initialSize init il _ (by omega) wrap wrapAt a ma,
    side final finalSize fin fl _ (by omega) endWeight endAt b mb⟩

open NativeFieldRepresentation (goldValue)
open NativeGoldAccumulatorChecks (shifted shiftedValue entry LaneFacts binary)

theorem shifted_sum (rows : List NativeLookupRequestWire.Row) (i : Fin 4) (start out : GoldWord)
    (computed : shifted rows i.val start = some out) :
    goldValue out = goldValue start + (rows.map fun row => lanes 4 row.val i).sum := by
  induction rows generalizing start with
  | nil => cases Option.some.inj computed; simp
  | cons row rest ih =>
    obtain ⟨v,atLane,tail⟩ := Option.bind_eq_some_iff.mp computed
    rw [ih _ tail,NativeGoldArithmetic.add_value,List.map_cons,List.sum_cons,add_assoc]
    simp only [lanes,atLane,Option.getD_some]

/-- The verifier compares a sum over all submitted carry and wrap answers
with the output opening and the two public correction vectors. -/
theorem continuity (expected : NativeGoldAccumulatorChecks.Expected)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Table)
    (input output : NativeLookupRequestWire.Table) (outputRow : NativeLookupRequestWire.Row)
    (atInput : values.val[0]? = some input) (atOutput : values.val[3]? = some output)
    (atRow : output.val[0]? = some outputRow) (facts : ∀ i : Fin 4, LaneFacts expected values i.val) :
    ((input.val.drop 2).map (fun row => lanes 4 row.val)).sum - lanes 4 outputRow.val =
      lanes 4 expected.correctionInitial - lanes 4 expected.correctionFinal := by
  funext i
  obtain ⟨l,r,left,right,eq⟩ := (facts i).continuity
  obtain ⟨sum,sumAt,rest⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨o,oAt,rfl⟩ := Option.map_eq_some_iff.mp rest
  obtain ⟨a,aAt,rest⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨b,bAt,rfl⟩ := Option.map_eq_some_iff.mp rest
  rw [shiftedValue,atInput,Option.bind_some] at sumAt
  rw [entry,atOutput,Option.bind_some,atRow,Option.bind_some] at oAt
  rw [NativeGoldArithmetic.sub_value,NativeGoldArithmetic.sub_value,shifted_sum _ i _ _ sumAt] at eq
  have evalSum (rs : List NativeLookupRequestWire.Row) :
      (rs.map (fun row => lanes 4 row.val)).sum i = (rs.map fun row => lanes 4 row.val i).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
  simpa only [Pi.sub_apply,evalSum,lanes,aAt,bAt,oAt,Option.getD_some,show goldValue 0 = 0 by rfl,zero_add] using eq

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorCorrection
