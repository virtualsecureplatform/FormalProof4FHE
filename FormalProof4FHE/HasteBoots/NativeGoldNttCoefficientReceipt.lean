module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedChecks
@[expose] public section

/-! The coefficient batch is the first original opening of an accepted NTT
child. Its receipt retains the original source, proof, query, parent, memory
and same-world subtrace. No independently authenticated call is an input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
open NativeGoldNttRelationProgram (Context)
open NativeGoldNttRelationSampling (Prepared)
open NativeGoldNttRelationOpenings (Receipt Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (prepared : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.1 = .verification prepared (.done progress)) :
    ∃ receipt : Receipt Memory, receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      receipt.call.source = ctx.coefficients ∧ receipt.call.query = prepared.obligations.queries ∧
      receipt.call.value = prepared.obligations.coefficients ∧ receipt.call.opening = ctx.proof.coefficientOpening ∧
      NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel batch ctx.workerFuel world receipt ∧
      (run (NativeGoldBatchPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) batch ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.2 := by
  have facts := NativeGoldNttRelationProgram.initialized ctx batch memory world prepared progress computed
  have present : (⟨0,ctx.coefficients,prepared.obligations.queries,prepared.obligations.coefficients,ctx.proof.coefficientOpening⟩ :
      NativeGoldNttRelationOpenings.Call) ∈ progress.receipts.map Receipt.call := by
    rw [facts.calls]
    exact List.mem_cons_self
  obtain ⟨receipt,member,same⟩ := List.mem_map.mp present
  exact ⟨receipt,member,congrArg NativeGoldNttRelationOpenings.Call.index same,congrArg NativeGoldNttRelationOpenings.Call.source same,
    congrArg NativeGoldNttRelationOpenings.Call.query same,congrArg NativeGoldNttRelationOpenings.Call.value same,
    congrArg NativeGoldNttRelationOpenings.Call.opening same,facts.receipts receipt member,facts.observed receipt member⟩

/-- Recover the second original opening and its subtrace from the same
completed NTT child that contains the coefficient receipt. -/
theorem initialized_evaluation {Memory : Type} (ctx : Context)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (prepared : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.1 = .verification prepared (.done progress)) :
    ∃ receipt : Receipt Memory, receipt ∈ progress.receipts ∧ receipt.call.index = 1 ∧
      receipt.call.source = ctx.evaluations ∧ receipt.call.query = prepared.obligations.queries ∧
      receipt.call.value = prepared.obligations.evaluations ∧ receipt.call.opening = ctx.proof.evaluationOpening ∧
      NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel batch ctx.workerFuel world receipt ∧
      (run (NativeGoldBatchPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
        batch ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.2 := by
  have facts := NativeGoldNttRelationProgram.initialized ctx batch memory world prepared progress computed
  have present : (⟨1, ctx.evaluations, prepared.obligations.queries, prepared.obligations.evaluations, ctx.proof.evaluationOpening⟩ :
      NativeGoldNttRelationOpenings.Call) ∈ progress.receipts.map Receipt.call := by
    rw [facts.calls]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨receipt, member, same⟩ := List.mem_map.mp present
  exact ⟨receipt, member, congrArg NativeGoldNttRelationOpenings.Call.index same,
    congrArg NativeGoldNttRelationOpenings.Call.source same, congrArg NativeGoldNttRelationOpenings.Call.query same,
    congrArg NativeGoldNttRelationOpenings.Call.value same, congrArg NativeGoldNttRelationOpenings.Call.opening same,
    facts.receipts receipt member, facts.observed receipt member⟩

private theorem related_at_left {A B : Type} {rel : A → B → Prop} {left : List A} {right : List B}
    (related : List.Forall₂ rel left right) (index : ℕ) (value : A) (found : left[index]? = some value) :
    ∃ other, right[index]? = some other ∧ rel value other := by
  induction related generalizing index with
  | nil => simp at found
  | @cons a b as bs relation rest ih =>
    cases index with
    | zero =>
      have equal : a = value := Option.some.inj found
      exact ⟨b, rfl, equal ▸ relation⟩
    | succ index => exact ih index found

/-- A coefficient claim in the original accepted NTT opening is the actual
compression of the corresponding checked transform input row. The output
row of that same transform is retained at the same original index. -/
theorem coefficient_claims {Memory : Type} (ctx : Context)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.1 = .verification work (.done progress))
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) (index : receipt.call.index = 0) :
    ∃ root : NativeGoldSolinas.Word,
      ctx.tables.load (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) = some root ∧
      let call := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
      ∀ query : NativeGoldBatchRectangularData.Query receipt.work,
        ∃ (row compressed evaluation : NativeLookupRequestWire.Row) (expected : List NativeFieldRepresentation.GoldWord),
          ctx.proof.coefficients.val[query.val]? = some row ∧
          NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs row = some compressed ∧
          ctx.proof.evaluations.val[query.val]? = some evaluation ∧
          NativeGoldNtt.forward (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) root row.val = some expected ∧
          expected.map NativeFieldRepresentation.goldCanonical = evaluation.val.map NativeFieldRepresentation.goldCanonical ∧
          ∀ lane, NativeGoldBatchRectangularData.claimed call receipt.work query lane =
            NativeFieldRepresentation.goldValue (compressed.val[lane.val]?.getD 0) := by
  have facts := NativeGoldNttRelationProgram.initialized ctx batch memory world work progress computed
  have checked := facts.receipts receipt member
  have original : receipt.call ∈ progress.receipts.map Receipt.call := List.mem_map.mpr ⟨receipt, member, rfl⟩
  rw [facts.calls] at original
  simp only [List.mem_cons, List.not_mem_nil, or_false] at original
  have originalCall : receipt.call =
      ⟨0, ctx.coefficients, work.obligations.queries, work.obligations.coefficients, ctx.proof.coefficientOpening⟩ := by
    rcases original with same | later
    · exact same
    · have impossible := congrArg NativeGoldNttRelationOpenings.Call.index later
      rw [index] at impossible
      cases impossible
  have queries := congrArg NativeGoldNttRelationOpenings.Call.query originalCall
  have values := congrArg NativeGoldNttRelationOpenings.Call.value originalCall
  obtain ⟨valid, root, loaded, rows⟩ := NativeGoldNttRelationData.check_spec ctx.tables ctx.shape ctx.proof facts.folded
  have compressedRows := (NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points
    work.compression.pairs work.obligations facts.obligations).2.1
  let call := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
  have prepared := (NativeGoldBatchPcsProgram.completed_origin call batch ctx.workerFuel receipt.memory
    world receipt.work receipt.completion checked.1).prepared
  have binding := (NativeGoldBatchPcsProgram.prepared_binding call world receipt.work prepared).2.2
  have queryEq : receipt.work.binding.queries = work.obligations.queries := binding.1.trans queries
  have count := NativeGoldNttCheckedFrames.query_count ctx batch memory world work (.done progress) computed
  have coefficientCount : ctx.proof.coefficients.val.length = ctx.shape.width.val := by
    simp only [NativeGoldNttRelationData.dimensions, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1
  refine ⟨root, loaded, ?_⟩
  dsimp only
  intro query
  have bound : query.val < ctx.proof.coefficients.val.length := by
    calc
      query.val < receipt.work.binding.queries.val.length := query.isLt
      _ = ctx.proof.coefficients.val.length := by rw [queryEq, count, coefficientCount]
  let row := ctx.proof.coefficients.val[query.val]'bound
  have found : ctx.proof.coefficients.val[query.val]? = some row := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
  obtain ⟨compressed, atClaim, compression⟩ := related_at_left compressedRows query.val row found
  obtain ⟨evaluation, atEvaluation, expected, transformed, canonical⟩ := related_at_left rows query.val row found
  refine ⟨row, compressed, evaluation, expected, found, compression, atEvaluation, transformed, canonical, ?_⟩
  intro lane
  unfold NativeGoldBatchRectangularData.claimed
  rw [binding.2]
  change NativeFieldRepresentation.goldValue
    ((((receipt.call.value.val[query.val]?).map (fun row => row.val)).getD [])[lane.val]?.getD 0) = _
  rw [values, atClaim]
  rfl

/-- Both original receipts use the same query vector. At each query index
their claims are the respective compressions of one checked NTT row pair. -/
theorem paired_claims {Memory : Type} (ctx : Context)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.1 = .verification work (.done progress))
    (coefficient evaluation : Receipt Memory)
    (coefficientMember : coefficient ∈ progress.receipts) (coefficientIndex : coefficient.call.index = 0)
    (evaluationMember : evaluation ∈ progress.receipts) (evaluationIndex : evaluation.call.index = 1) :
    coefficient.work.binding.queries = evaluation.work.binding.queries ∧
    ∃ root : NativeGoldSolinas.Word,
      ctx.tables.load (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) = some root ∧
      ∀ (coQuery : NativeGoldBatchRectangularData.Query coefficient.work)
        (evQuery : NativeGoldBatchRectangularData.Query evaluation.work), coQuery.val = evQuery.val →
        ∃ (coRow evRow coCompressed evCompressed : NativeLookupRequestWire.Row)
          (expected : List NativeFieldRepresentation.GoldWord),
          ctx.proof.coefficients.val[coQuery.val]? = some coRow ∧
          ctx.proof.evaluations.val[evQuery.val]? = some evRow ∧
          NativeGoldNtt.forward (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) root coRow.val = some expected ∧
          expected.map NativeFieldRepresentation.goldCanonical = evRow.val.map NativeFieldRepresentation.goldCanonical ∧
          NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs coRow = some coCompressed ∧
          NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs evRow = some evCompressed ∧
          (∀ lane, NativeGoldBatchRectangularData.claimed (coefficient.call.context ctx.tables ctx.fieldFuel coefficient.before)
            coefficient.work coQuery lane = NativeFieldRepresentation.goldValue (coCompressed.val[lane.val]?.getD 0)) ∧
          ∀ lane, NativeGoldBatchRectangularData.claimed (evaluation.call.context ctx.tables ctx.fieldFuel evaluation.before)
            evaluation.work evQuery lane = NativeFieldRepresentation.goldValue (evCompressed.val[lane.val]?.getD 0) := by
  have facts := NativeGoldNttRelationProgram.initialized ctx batch memory world work progress computed
  have query_origin (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
      receipt.call.query = work.obligations.queries := by
    have listed : receipt.call ∈ progress.receipts.map Receipt.call :=
      List.mem_map.mpr ⟨receipt, member, rfl⟩
    rw [facts.calls] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with same | same <;> exact congrArg NativeGoldNttRelationOpenings.Call.query same
  have evListed : evaluation.call ∈ progress.receipts.map Receipt.call := List.mem_map.mpr ⟨evaluation, evaluationMember, rfl⟩
  rw [facts.calls] at evListed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at evListed
  have evValues : evaluation.call.value = work.obligations.evaluations := by
    rcases evListed with early | same
    · have impossible := congrArg NativeGoldNttRelationOpenings.Call.index early
      rw [evaluationIndex] at impossible
      cases impossible
    · exact congrArg NativeGoldNttRelationOpenings.Call.value same
  have binding (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
      receipt.work.binding.queries = work.obligations.queries ∧ receipt.work.binding.values = receipt.call.value := by
    let call := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
    have prepared := (NativeGoldBatchPcsProgram.completed_origin call batch ctx.workerFuel receipt.memory world
      receipt.work receipt.completion (facts.receipts receipt member).1).prepared
    have data := (NativeGoldBatchPcsProgram.prepared_binding call world receipt.work prepared).2.2
    exact ⟨data.1.trans (query_origin receipt member), data.2⟩
  have coBound := binding coefficient coefficientMember
  have evBound := binding evaluation evaluationMember
  refine ⟨coBound.1.trans evBound.1.symm, ?_⟩
  obtain ⟨root, loaded, coClaims⟩ := coefficient_claims ctx batch memory world work progress computed
    coefficient coefficientMember coefficientIndex
  refine ⟨root, loaded, ?_⟩
  intro coQuery evQuery sameIndex
  obtain ⟨coRow, coCompressed, evRow, expected, coAt, coFold, evAt, transform, canonical, coClaim⟩ := coClaims coQuery
  have evAt' : ctx.proof.evaluations.val[evQuery.val]? = some evRow := by rw [← sameIndex]; exact evAt
  have evRows := (NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points
    work.compression.pairs work.obligations facts.obligations).2.2
  obtain ⟨evCompressed, atClaim, evFold⟩ := related_at_left evRows evQuery.val evRow evAt'
  refine ⟨coRow, evRow, coCompressed, evCompressed, expected, coAt, evAt', transform, canonical, coFold, evFold, coClaim, ?_⟩
  intro lane
  unfold NativeGoldBatchRectangularData.claimed
  rw [evBound.2, evValues, atClaim]
  rfl

/-- The actual coefficient opening in a native final-source NTT child
has a proper weight span, with at most four original queries. -/
theorem initialized_proper_span {Memory : Type} (ctx : Context)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx batch memory) world).run.1 =
      .verification work (.done progress))
    (width : ctx.coefficients.parameters.width.val = 4)
    (split : ctx.coefficients.parameters.leftVariables.val = 4)
    (rows : ctx.shape.width.val ≤ 4) :
    ∃ receipt : Receipt Memory, receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      let candidate := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
      ∃ prepared : (run (NativeGoldBatchPcsProgram.prepareProgram candidate) world).run.1 = .prepared receipt.work,
      Submodule.span NativeFields.Goldilocks
        (Set.range (NativeGoldBatchSelectedChecks.checkWeights candidate world receipt.work prepared)) ≠ ⊤ := by
  obtain ⟨receipt, member, index, source, queries, _, _, checked, _⟩ :=
    initialized ctx batch memory world work progress computed
  let candidate := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
  have prepared := (NativeGoldBatchPcsProgram.completed_origin candidate batch ctx.workerFuel receipt.memory
    world receipt.work receipt.completion checked.1).prepared
  refine ⟨receipt, member, index, prepared, NativeGoldBatchSelectedChecks.finalSource_span_proper
    candidate world receipt.work prepared ?_ ?_ ?_⟩
  · change receipt.call.source.parameters.width.val = 4
    rw [source]
    exact width
  · change receipt.call.source.parameters.leftVariables.val = 4
    rw [source]
    exact split
  · change receipt.call.query.val.length ≤ 4
    rw [queries, NativeGoldNttCheckedFrames.query_count ctx batch memory world work (.done progress) computed]
    exact rows

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
