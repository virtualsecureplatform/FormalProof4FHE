module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
public import FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
@[expose] public section

/-! The actual key-switch prefix extends its parent through known-input
authentication, all original NTT links and the canonical key-product
relation. Source slots and original public-key objects retain native order. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
open NativeGoldKeySwitchWire (Input)
open NativeGoldKeySwitchPrefix (Context)
open NativeGoldKeySwitchProgram (Product)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem term_arities {indices : List ℕ} {terms : List NativeGoldPackedShape.Term}
    (related : List.Forall₂ (fun index term =>
      ((NativeGoldPbsValidation.checked (2*index)).bind (fun first =>
        (NativeGoldPbsValidation.checked (2*index+1)).map (fun last =>
          ((1,⟨[first,last],by change 2 < 2^64; decide⟩) : NativeGoldPackedShape.Term)))) = some term) indices terms) :
    ∀ term ∈ terms, term.2.val.length = 2 := by
  induction related with
  | nil => simp
  | @cons index term indices terms computed tail ih =>
      intro value member
      rcases List.mem_cons.mp member with same | later
      · subst value
        obtain ⟨first,_,rest⟩ := Option.bind_eq_some_iff.mp computed
        obtain ⟨last,_,same⟩ := Option.map_eq_some_iff.mp rest
        cases same
        rfl
      · exact ih value later

theorem shape_small (input : Input) (count : NativeUsizeMessage.Usize) (shape : NativeGoldPackedShape.Shape)
    (computed : NativeGoldKeySwitchWire.productShape input count = some shape)
    (digits : count.val ≤ 64) (width : (input.parameters 1).width.val ≤ 4) :
    NativeGoldSingleZeroFrameBounds.Small shape ∧ shape.numFactors.val ≤ 129 := by
  have factors := NativeGoldKeySwitchWire.productShape_count input count shape computed
  obtain ⟨factorWord,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms,termsAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  have related := NativeGoldNttRelationData.mapM_related _ _ _ termsAt
  have length : terms.length = count.val := by simpa only [List.length_range] using related.length_eq.symm
  have arities := term_arities related
  dsimp only at rest
  split at rest
  · cases Option.some.inj rest
    constructor
    · apply NativeGoldSingleZeroFrameBounds.of_bounds _ width
      · change (terms++[_]).length ≤ 2^21
        rw [List.length_append,List.length_singleton,length]
        omega
      · intro term member
        rcases List.mem_append.mp member with original | endpoint
        · have size := arities term original
          omega
        · cases List.mem_singleton.mp endpoint
          change 1 ≤ 1024
          decide +kernel
    · omega
  · cases rest

/-- Field view of the original factor at one lane and source position. -/
def factorValue (factors : List NativeLookupRequestWire.Row) (position lane : ℕ) : NativeFields.Goldilocks :=
  NativeFieldRepresentation.goldValue ((factors[position]?.bind (fun row => row.val[lane]?)).getD 0)

theorem factorValue_of_row (factors : List NativeLookupRequestWire.Row)
    (position lane : ℕ) (row : NativeLookupRequestWire.Row) (found : factors[position]? = some row) :
    factorValue factors position lane = NativeFieldRepresentation.goldValue (row.val[lane]?.getD 0) := by
  simp only [factorValue, found, Option.bind_some]

/-- The original product expression is the sum of digit/key products
minus the last factor, in the exact compiled source-slot order. -/
theorem expression_product (input : Input) (digits : NativeUsizeMessage.Usize)
    (shape : NativeGoldPackedShape.Shape) (computed : NativeGoldKeySwitchWire.productShape input digits = some shape)
    (factors : List NativeLookupRequestWire.Row) (admitted : NativeGoldPackedShape.Admitted shape)
    (count : factors.length = shape.numFactors.val)
    (widths : ∀ row ∈ factors, row.val.length = shape.width.val) (lane : Fin shape.width.val) :
    NativeGoldPackedExpressionMeaning.expression shape admitted factors count widths lane =
      ((List.range digits.val).map (fun index =>
        factorValue factors (2*index) lane.val * factorValue factors (2*index+1) lane.val)).sum -
        factorValue factors (2*digits.val) lane.val := by
  rw [NativeGoldPackedExpressionMeaning.expression_listed]
  let termAt (index : ℕ) :=
    (NativeGoldPbsValidation.checked (2*index)).bind (fun first =>
      (NativeGoldPbsValidation.checked (2*index+1)).map (fun last =>
        ((1,⟨[first,last],by change 2 < 2^64; decide⟩) : NativeGoldPackedShape.Term)))
  let multiply (index : ℕ) := factorValue factors (2*index) lane.val * factorValue factors (2*index+1) lane.val
  have termValue (index : ℕ) (term : NativeGoldPackedShape.Term) (built : termAt index = some term) :
      NativeGoldPackedExpressionMeaning.listedTermValue factors lane.val term = multiply index := by
    obtain ⟨first, checkedFirst, rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨last, checkedLast, equal⟩ := Option.map_eq_some_iff.mp rest
    subst term
    simp [NativeGoldPackedExpressionMeaning.listedTermValue, NativeGoldPackedExpression.read,
      multiply, factorValue, NativeGoldPbsValidation.checked_spec _ _ checkedFirst,
      NativeGoldPbsValidation.checked_spec _ _ checkedLast, NativeFieldRepresentation.goldValue]
  have sumTerms (indices : List ℕ) (terms : List NativeGoldPackedShape.Term)
      (related : List.Forall₂ (fun index term => termAt index = some term) indices terms) :
      (terms.map (NativeGoldPackedExpressionMeaning.listedTermValue factors lane.val)).sum =
        (indices.map multiply).sum := by
    induction related with
    | nil => rfl
    | cons built _ ih => simp only [List.map_cons, List.sum_cons, termValue _ _ built, ih]
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨terms, termsAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨last, checkedLast, rest⟩ := Option.bind_eq_some_iff.mp rest
  have termSum := sumTerms _ _ (NativeGoldNttRelationData.mapM_related _ _ _ termsAt)
  have lastIndex := NativeGoldPbsValidation.checked_spec _ _ checkedLast
  dsimp only at rest
  split at rest
  · have equal := Option.some.inj rest
    have original := congrArg (fun s : NativeGoldPackedShape.Shape => s.terms.val) equal
    rw [← original]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, termSum]
    have one : NativeFieldRepresentation.goldValue 1 = (1 : NativeFields.Goldilocks) := by
      simp [NativeFieldRepresentation.goldValue]
    simp [multiply, NativeGoldPackedExpressionMeaning.listedTermValue, NativeGoldPackedExpression.read,
      factorValue, lastIndex, NativeGoldArithmetic.neg_value, one, sub_eq_add_neg]
  · cases rest

/-- Every native accepted terminal lane satisfies the digit/key expression
with the original equality multiplier and subclaim target. -/
theorem accepted_product_lanes {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome) :
    ∃ (equalitySize : product.claim.equality.length = product.context.shape.width.val)
      (expectedSize : product.claim.expected.length = product.context.shape.width.val),
      ∀ lane : Fin product.context.shape.width.val,
        let factors := product.context.proof.values.val
        let digits := product.front.bound.digits.val
        (((List.range digits).map (fun index =>
          factorValue factors (2*index) lane.val * factorValue factors (2*index+1) lane.val)).sum -
            factorValue factors (2*digits) lane.val) *
          NativeFieldRepresentation.goldValue (product.claim.equality[lane.val]'(by rw [equalitySize]; exact lane.isLt)) =
          NativeFieldRepresentation.goldValue (product.claim.expected[lane.val]'(by rw [expectedSize]; exact lane.isLt)) := by
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world
    product.front product.ntt product.context _ executed
  have shape := (NativeGoldKeySwitchPrefix.productContext_spec ctx product.front product.ntt product.context origin.assembled).1
  have terminal := (NativeGoldRelationAccepted.algebra_contract product.context single product.ntt.memory world
    product.prepared product.machine product.claim product.query product.parent product.progress origin.verified).2.1
  obtain ⟨actual, evaluated, _, equalitySize, expectedSize, lanes⟩ :=
    NativeGoldPackedTerminal.lane_checked _ _ _ terminal
  obtain ⟨admitted, count, widths, _, meaning⟩ :=
    NativeGoldPackedExpressionMeaning.evaluate_value _ _ _ evaluated
  refine ⟨equalitySize, expectedSize, fun lane => ?_⟩
  have evaluatedLane := meaning lane
  rw [expression_product ctx.input product.front.bound.digits _ shape _ admitted count widths lane] at evaluatedLane
  have checked := lanes lane
  rw [evaluatedLane] at checked
  exact checked

/-- The last accepted factor is fixed lane by lane by the original product
subclaim when the equality weight is nonzero. A zero weight forces a zero
target in that lane. -/
theorem accepted_final_factor_lanes {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome) :
    ∃ (evaluation : NativeGoldNttRelationOpenings.Receipt Memory) (factor : NativeGoldRelationOpenings.Receipt Memory),
      evaluation.call.source = factor.call.source ∧ factor.call.index = 2 * product.front.bound.digits.val ∧
      NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel batch ctx.workerFuel world evaluation ∧
      NativeGoldRelationOpenings.Checked product.context.tables product.context.fieldFuel single
        product.context.workerFuel world factor ∧
      ∀ lane : Fin product.context.shape.width.val,
        let weight := NativeFieldRepresentation.goldValue (product.claim.equality[lane.val]?.getD 0)
        let target := NativeFieldRepresentation.goldValue (product.claim.expected[lane.val]?.getD 0)
        let value := NativeFieldRepresentation.goldValue (factor.call.value.val[lane.val]?.getD 0)
        let factors := product.context.proof.values.val
        let digits := product.front.bound.digits.val
        let products := ((List.range digits).map (fun index =>
          factorValue factors (2*index) lane.val * factorValue factors (2*index+1) lane.val)).sum
        (weight = 0 → target = 0) ∧ (weight ≠ 0 → value = products - target / weight) := by
  obtain ⟨_, evaluation, factor, _, _, _, _, _, index, row, source, evChecked, factorChecked, _, _⟩ :=
    NativeGoldKeySwitchNttHistory.final_evaluation_product_source ctx single batch memory world product executed
  obtain ⟨equalitySize, expectedSize, lanes⟩ :=
    accepted_product_lanes ctx single batch memory world product executed
  refine ⟨evaluation, factor, source, index, evChecked, factorChecked, fun lane => ?_⟩
  let weight := NativeFieldRepresentation.goldValue (product.claim.equality[lane.val]?.getD 0)
  let target := NativeFieldRepresentation.goldValue (product.claim.expected[lane.val]?.getD 0)
  let value := NativeFieldRepresentation.goldValue (factor.call.value.val[lane.val]?.getD 0)
  let factors := product.context.proof.values.val
  let digits := product.front.bound.digits.val
  let products := ((List.range digits).map (fun index =>
    factorValue factors (2*index) lane.val * factorValue factors (2*index+1) lane.val)).sum
  have equalityBound : lane.val < product.claim.equality.length := by rw [equalitySize]; exact lane.isLt
  have expectedBound : lane.val < product.claim.expected.length := by rw [expectedSize]; exact lane.isLt
  have factorAt := factorValue_of_row factors (2*digits) lane.val factor.call.value row
  have equation : (products - value) * weight = target := by
    unfold weight target value
    rw [List.getElem?_eq_getElem equalityBound, List.getElem?_eq_getElem expectedBound, Option.getD_some, Option.getD_some]
    rw [← factorAt]
    exact lanes lane
  change (weight = 0 → target = 0) ∧ (weight ≠ 0 → value = products - target / weight)
  constructor
  · intro zero
    simpa only [zero, mul_zero] using equation.symm
  · intro nonzero
    have divided : products - value = target / weight := (eq_div_iff nonzero).mpr equation
    linear_combination -divided

theorem program_lineage {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21) :
    Extends product.front.input.parent product.progress.parent ∧ Extends ctx.parent product.progress.parent ∧
      ∀ child ∈ product.ntt.receipts, Extends ctx.parent child.before := by
  have original := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world product.front product.ntt product.context _ executed
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.parent ctx.input world product.front.bound original.bound
  have bound := NativeGoldKeySwitchBindingFrames.binding ctx.parent ctx.input world product.front.bound original.bound accumulator output
  have table := NativeGoldKeySwitchTables.input_spec ctx.input product.front.table original.table
  have tableSize : product.front.table.values.length ≤ 2048 := by
    rw [table.2.1,List.length_append,List.length_map,List.length_take]
    omega
  have input := NativeGoldKeySwitchInputFrames.program (NativeGoldKeySwitchPrefix.inputContext ctx product.front.bound product.front.table)
    single memory world product.front.work product.front.input original.input tableSize (small 3)
  have linked := NativeGoldKeySwitchPrefix.links_origin ctx product.front.bound product.front.table product.front.work product.front.input world product.front original.links
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ product.front.shape linked.2.2.2.2.2
  have width : product.front.shape.width.val ≤ 4 := by rw [shape.2.1]; exact (small 0).1
  have n : product.front.shape.polynomialSize.val ≤ 1024 := by rw [shape.1]; omega
  have co : ∀ source ∈ (NativeGoldKeySwitchWire.sources ctx.input).val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 0
  have ev : ∀ source ∈ (NativeGoldKeySwitchWire.evaluations ctx.input).val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 1
  have items : ∀ item ∈ NativeGoldKeySwitchWire.nttItems ctx.input,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item member
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    exact ⟨co _ pair.1,ev _ pair.2⟩
  have ntt := NativeGoldNttFullExtension.trace_parents
    (NativeGoldPbsNttLoop.loop_trace ctx.tables product.front.shape ctx.fieldFuel batch ctx.workerFuel 0
      (NativeGoldKeySwitchWire.nttItems ctx.input) ⟨product.front.input.parent,product.front.input.memory,[]⟩ world)
    width n items product.ntt original.transformed
  have context := NativeGoldKeySwitchPrefix.productContext_spec ctx product.front product.ntt product.context original.assembled
  have shapeSmall := shape_small ctx.input product.front.bound.digits product.context.shape context.1 counts.1 (small 1).1
  have publicKey := (NativeGoldPbsParameters.public_origin _ _ _ world product.front.keys linked.2.2.2.2.1).2
  have keys : ∀ source ∈ product.front.keys.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [publicKey] at member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 2
  have sourcesAt := NativeGoldNttRelationData.vector_spec _ product.context.sources context.2.1
  have sources : ∀ source ∈ product.context.sources.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [sourcesAt] at member
    rcases List.mem_append.mp member with pair | endpoint
    · obtain ⟨pair,member,selected⟩ := List.mem_flatMap.mp pair
      have retained := List.of_mem_zip member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
      rcases selected with same | same
      · subst source
        exact ev _ (List.mem_of_mem_take retained.1)
      · subst source
        exact keys _ retained.2
    · exact ev _ (List.mem_of_mem_drop (List.mem_of_mem_take endpoint))
  have verified := NativeGoldRelationTranscriptExtension.program product.context single product.ntt.memory world product.prepared product.machine product.claim
    product.query product.parent product.progress original.verified shapeSmall.1 (shapeSmall.2.trans (by decide +kernel)) sources
  rw [context.2.2.1] at verified
  exact ⟨ntt.1.trans verified, bound.trans (input.trans (ntt.1.trans verified)),
    fun child member => bound.trans (input.trans (ntt.2 child member (by simp)))⟩

theorem program_parents {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21) :
    Extends ctx.parent product.progress.parent ∧
      ∀ child ∈ product.ntt.receipts, Extends ctx.parent child.before :=
  (program_lineage ctx single batch memory world product executed accumulator output small).2

theorem program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21) :
    Extends ctx.parent product.progress.parent :=
  (program_parents ctx single batch memory world product executed accumulator output small).1

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
