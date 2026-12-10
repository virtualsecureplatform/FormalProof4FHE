namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

open NativeGoldNttRelationOpenings in
private def nttOpeningStep {M : Type}
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (world : InputIndexedOracle.World) (before : Progress M) (call : Call) : Option (Progress M) :=
  advance before call
    (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run.1

open NativeGoldNttRelationOpenings in
/-- Transport the live arrays from the NTT handoff to the prepared batch. -/
theorem ntt_prepared_batch_arrays_exact {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (before : Progress M) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening) :
    let batch := call.context ctx.tables ctx.fieldFuel before.parent
    ∀ (work : NativeGoldBatchPcsProgram.Prepared),
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared work →
      queries.val.map (batchLiveQueryModel target) = work.binding.queries.val ∧
      (alloc.vec.Vec.deref opening.evaluations).val.map (batchLiveRowModel target) = batch.opening.evaluations.val ∧
      values.val.map (batchLiveRowModel target) = work.binding.values.val := by
  intro batch work prepared
  have binding := NativeGoldBatchPcsProgram.prepared_binding batch world work prepared
  have queriesBound := queriesAt.trans (congrArg Subtype.val binding.2.2.1).symm
  have valuesBound := valuesAt.trans (congrArg Subtype.val binding.2.2.2).symm
  have responsesAt : (alloc.vec.Vec.deref opening.evaluations).val.map (batchLiveRowModel target) =
      batch.opening.evaluations.val := by
    change _ = call.opening.evaluations.val
    rw [← openingAt]
    simp only [wireBatchOpeningModel, wireOpeningModel, goldWireTable]
    apply List.map_congr_left
    intro row _
    rfl
  exact ⟨queriesBound, responsesAt, valuesBound⟩

open NativeGoldNttRelationOpenings in
/-- A batch worker return and its checked live arrays determine the verdict
at the NTT transcript handoff for any modeled worker schedule. -/
theorem ntt_grouped_batch_finish_step_exact {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (left : Std.Usize) (copy : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (leftAt : left.val = call.source.parameters.leftVariables.val)
    (widthAt : width.val = call.source.parameters.width.val)
    (colsAt : cols.val = 2 ^ (call.source.parameters.numVariables.val - call.source.parameters.leftVariables.val))
    (workers : core.result.Result Unit String) :
    let batch := call.context ctx.tables ctx.fieldFuel before.parent
    ∀ (work : NativeGoldBatchPcsProgram.Prepared),
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared work →
      ∀ (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length),
        (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
          (NativeGoldBatchPcsProgram.workers work) before.memory) world).run.1 = pool →
        (workers = .Ok () ↔ HashWorkerPool.allAccepted pool.workers = true) →
        ∃ returned, batchGroupedClaimFinish queries (alloc.vec.Vec.deref opening.evaluations)
          values left copy width cols workers = ok returned ∧
          (returned = .Ok () ↔ (nttOpeningStep ctx choose world before call).isSome = true) := by
  intro batch work prepared pool poolRan workerVerdict
  obtain ⟨queriesBound, responsesAt, valuesBound⟩ :=
    ntt_prepared_batch_arrays_exact target ctx world before call queries values opening queriesAt valuesAt openingAt
      work prepared
  have native := prepared_batch_grouped_claim_finish_return target batch world work prepared queries
    (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound
    left leftAt copy width cols widthAt colsAt workers
  have model : (OracleProgram.run (NativeGoldBatchPcsProgram.program batch choose ctx.workerFuel
      before.memory) world).run.1 = .completed work ⟨pool, NativeGoldBatchPcsProgram.status batch work pool⟩ := by
    simp only [NativeGoldBatchPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
      prepared, poolRan, OracleProgram.run, CanonicalTranscriptSampler.run_pure]
  refine ⟨_, native, ?_⟩
  change _ ↔ (advance before call (OracleProgram.run
    (NativeGoldBatchPcsProgram.program batch choose ctx.workerFuel before.memory) world).run.1).isSome = true
  rw [model]
  cases workers with
  | Err error =>
      have rejected : HashWorkerPool.allAccepted pool.workers ≠ true := by
        intro accepted
        cases workerVerdict.mpr accepted
      simp only [NativeGoldBatchPcsProgram.status, ite_eq_right rejected]
      split <;> simp [advance]
  | Ok result =>
      cases result
      have accepted := workerVerdict.mp rfl
      simp only [NativeGoldBatchPcsProgram.status, ite_eq_left accepted]
      cases NativeGoldBatchPcsProgram.finish batch.parameters work.binding batch.opening with
      | error reason => simp [advance]
      | ok value => cases value; simp [advance]

open NativeGoldNttRelationOpenings in
/-- Evidence for just the two calls made by the NTT verifier. The evaluation
call starts from the state returned by the coefficient call. -/
def NttTwoOpeningCalls {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (start : F)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (world : InputIndexedOracle.World) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) : Prop :=
  let first : Call := ⟨0, ctx.coefficients, work.obligations.queries,
    work.obligations.coefficients, ctx.proof.coefficientOpening⟩
  let second : Call := ⟨1, ctx.evaluations, work.obligations.queries,
    work.obligations.evaluations, ctx.proof.evaluationOpening⟩
  let firstStep := nttOpeningStep ctx choose world ⟨work.compression.parent, memory, []⟩ first
  ∃ result next,
    call.call_mut start 0#usize = ok (result, next) ∧
    (result = .Ok () ↔ firstStep.isSome = true) ∧
    ∀ after, firstStep = some after →
      ∃ result final, call.call_mut next 1#usize = ok (result, final) ∧
        (result = .Ok () ↔ (nttOpeningStep ctx choose world after second).isSome = true)

private def nttConvertBatchError {E : Type} (convert : String → E) :
    core.result.Result Unit String → core.result.Result Unit E
  | .Ok value => .Ok value
  | .Err error => .Err (convert error)

/-- A finish implementation whose return is verified against the grouped model. -/
structure NttBatchFinisher where
  run :
    Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
    Slice (alloc.vec.Vec Std.U64) → Slice (alloc.vec.Vec Std.U64) →
    Std.Usize → core.marker.Copy Std.U64 → Std.Usize → Std.Usize →
    core.result.Result Unit String → Result (core.result.Result Unit String)
  run_eq : run = batchGroupedClaimFinish

open NativeGoldNttRelationOpenings in
/-- The live batch callback either returns a preparation error or returns the
grouped finish after running the prepared worker pool. -/
inductive NttBatchCallbackEvidence {E F M : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (native : core.ops.function.FnMut F
      (Std.Usize × Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64) ×
        statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
      (core.result.Result Unit E))
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current updated : F) (returned : core.result.Result Unit E) : Prop where
  | rejected (failure : NativeGoldBatchPcsProgram.PrefixOutcome) (error : E)
      (modeled : (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run.1 =
          .prior failure)
      (called : native.call_mut current (index, queries, values, opening) = ok (returned, updated))
      (rejected : returned = .Err error)
  | finished
      (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
      (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
      (openingAt : wireBatchOpeningModel target opening = call.opening)
      (copy : core.marker.Copy Std.U64) (left width cols : Std.Usize)
      (leftAt : left.val = call.source.parameters.leftVariables.val)
      (widthAt : width.val = call.source.parameters.width.val)
      (colsAt : cols.val = 2 ^ (call.source.parameters.numVariables.val - call.source.parameters.leftVariables.val))
      (work : NativeGoldBatchPcsProgram.Prepared)
      (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
        (call.context ctx.tables ctx.fieldFuel before.parent)) world).run.1 = .prepared work)
      (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
      (poolRan : (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
        (NativeGoldBatchPcsProgram.workers work) before.memory) world).run.1 = pool)
      (workers result : core.result.Result Unit String) (convert : String → E)
      (workerVerdict : workers = .Ok () ↔ HashWorkerPool.allAccepted pool.workers = true)
      (finished : finisher.run queries (alloc.vec.Vec.deref opening.evaluations)
        values left copy width cols workers = ok result)
      (called : native.call_mut current (index, queries, values, opening) = ok (returned, updated))
      (returnedAt : returned = nttConvertBatchError convert result)
  | replayed (result : core.result.Result Unit String) (convert : String → E)
      (outcome : NativeGoldBatchPcsProgram.Outcome M) (log : List NativeTranscript.Observation)
      (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run =
          (outcome, log))
      (verdict : result = .Ok () ↔ (advance before call outcome).isSome = true)
      (called : native.call_mut current (index, queries, values, opening) = ok (returned, updated))
      (returnedAt : returned = nttConvertBatchError convert result)

open NativeGoldNttRelationOpenings in
theorem ntt_batch_callback_evidence_exact {E F M : Type}
    {finisher : NttBatchFinisher}
    {target : System.Platform.numBits = 64}
    {ctx : NativeGoldNttRelationProgram.Context} {world : InputIndexedOracle.World}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {before : Progress M} {call : Call}
    {native : core.ops.function.FnMut F
      (Std.Usize × Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64) ×
        statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
      (core.result.Result Unit E)}
    {queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))} {values : Slice (alloc.vec.Vec Std.U64)}
    {opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512}
    {index : Std.Usize} {current updated : F} {returned : core.result.Result Unit E}
    (evidence : NttBatchCallbackEvidence finisher target ctx world choose before call native queries values opening index current updated returned) :
    native.call_mut current (index, queries, values, opening) = ok (returned, updated) ∧
      (returned = .Ok () ↔ (nttOpeningStep ctx choose world before call).isSome = true) := by
  cases evidence with
  | rejected failure error modeled called rejected =>
      exact ⟨called, by simp [rejected, nttOpeningStep, modeled, advance]⟩
  | finished queriesAt valuesAt openingAt copy left width cols leftAt widthAt colsAt
      work prepared pool poolRan workers result convert workerVerdict finished called returnedAt =>
      obtain ⟨computed, ran, verdict⟩ := ntt_grouped_batch_finish_step_exact target ctx world choose before call
        queries values opening queriesAt valuesAt openingAt left copy width cols leftAt widthAt colsAt
        workers work prepared pool poolRan workerVerdict
      rw [finisher.run_eq] at finished
      have resultAt : result = computed := Result.ok.inj (finished.symm.trans ran)
      subst computed
      refine ⟨called, ?_⟩
      rw [returnedAt, ← verdict]
      cases result <;> simp [nttConvertBatchError]
  | replayed result convert outcome log executed verdict called returnedAt =>
      refine ⟨called, ?_⟩
      rw [returnedAt, nttOpeningStep, executed, ← verdict]
      cases result <;> simp [nttConvertBatchError]

open NativeGoldNttRelationOpenings in
/-- Batch evidence for the exact callback states reached by the two-opening dispatcher. -/
def NttBatchPairEvidence {E F M : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (native : core.ops.function.FnMut F
      (Std.Usize × Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64) ×
        statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
      (core.result.Result Unit E)) (start : F)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (coefficientValues evaluationValues : Slice (alloc.vec.Vec Std.U64))
    (coefficientOpening evaluationOpening : statement.WireBatchOpening
      statement.native_field.Goldilocks statement.Digest512)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (world : InputIndexedOracle.World) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) : Prop :=
    let before : Progress M := ⟨work.compression.parent, memory, []⟩
    let coefficient : Call := ⟨0, ctx.coefficients, work.obligations.queries,
      work.obligations.coefficients, ctx.proof.coefficientOpening⟩
    let evaluation : Call := ⟨1, ctx.evaluations, work.obligations.queries,
      work.obligations.evaluations, ctx.proof.evaluationOpening⟩
    ∃ result next,
      NttBatchCallbackEvidence finisher target ctx world choose before coefficient native
        queries coefficientValues coefficientOpening 0#usize start next result ∧
      ∀ after, nttOpeningStep ctx choose world before coefficient = some after →
        ∃ result final,
          NttBatchCallbackEvidence finisher target ctx world choose after evaluation native
            queries evaluationValues evaluationOpening 1#usize next final result

open NativeGoldNttRelationOpenings in
/-- Replay the native batch evidence at the coefficient call and at the
evaluation call reached from its returned state. -/
theorem ntt_two_opening_calls_of_batch_evidence {E F M : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (native : core.ops.function.FnMut F
      (Std.Usize × Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64) ×
        statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
      (core.result.Result Unit E)) (start : F)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (coefficientValues evaluationValues : Slice (alloc.vec.Vec Std.U64))
    (coefficientOpening evaluationOpening : statement.WireBatchOpening
      statement.native_field.Goldilocks statement.Digest512)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (world : InputIndexedOracle.World) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) :
    NttBatchPairEvidence finisher target native start queries coefficientValues evaluationValues
      coefficientOpening evaluationOpening ctx work world choose memory →
    NttTwoOpeningCalls (nttOpeningOperandCallback native queries coefficientValues evaluationValues
      coefficientOpening evaluationOpening) start ctx work world choose memory := by
  intro evidence
  obtain ⟨result, next, first, second⟩ := evidence
  have checked := ntt_batch_callback_evidence_exact first
  refine ⟨result, next, ?_, checked.2, ?_⟩
  · simpa [nttOpeningOperandCallback] using checked.1
  · intro after advanced
    obtain ⟨result, final, called⟩ := second after advanced
    have checkedEvaluation := ntt_batch_callback_evidence_exact called
    have evaluationSide : (1#usize : Std.Usize) ≠ 0#usize := by decide
    refine ⟨result, final, ?_, checkedEvaluation.2⟩
    simpa only [nttOpeningOperandCallback, ite_eq_right evaluationSide] using checkedEvaluation.1

open NativeGoldNttRelationOpenings in
theorem ntt_opening_tail_acceptance_from_two_calls {E F M : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (start : F)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (world : InputIndexedOracle.World) (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (calls : NttTwoOpeningCalls call start ctx work world choose memory) :
    statement.ntt_opening_tail call start = ok (.Ok ()) ↔
      ∃ after, (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
        .verification work (.done after) := by
  let first : Call := ⟨0, ctx.coefficients, work.obligations.queries,
    work.obligations.coefficients, ctx.proof.coefficientOpening⟩
  let second : Call := ⟨1, ctx.evaluations, work.obligations.queries,
    work.obligations.evaluations, ctx.proof.evaluationOpening⟩
  let before : Progress M := ⟨work.compression.parent, memory, []⟩
  let firstStep := nttOpeningStep ctx choose world before first
  have programAt :
      (∃ after, (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
        .verification work (.done after)) ↔
      ∃ middle final, firstStep = some middle ∧ nttOpeningStep ctx choose world middle second = some final := by
    simp only [NativeGoldNttRelationProgram.program, OracleProgram.run_bind,
      ObservationReplay.run_bind, sampled]
    cases firstAt : firstStep with
    | none =>
        have expanded := firstAt
        dsimp only [firstStep, nttOpeningStep, first, before] at expanded
        simp only [NativeGoldNttRelationProgram.openings, NativeGoldNttRelationProgram.items,
          NativeGoldNttRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, expanded]
        simp [OracleProgram.run, Pure.pure, WriterT.run]
    | some middle =>
        have expanded := firstAt
        dsimp only [firstStep, nttOpeningStep, first, before] at expanded
        simp only [NativeGoldNttRelationProgram.openings, NativeGoldNttRelationProgram.items,
          NativeGoldNttRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, expanded]
        cases secondAt : nttOpeningStep ctx choose world middle second with
        | none =>
            have expandedSecond := secondAt
            dsimp only [nttOpeningStep, second] at expandedSecond
            rw [expandedSecond]
            simp [OracleProgram.run, Pure.pure, WriterT.run, secondAt]
        | some final =>
            have expandedSecond := secondAt
            dsimp only [nttOpeningStep, second] at expandedSecond
            rw [expandedSecond]
            simp [OracleProgram.run, Pure.pure, WriterT.run, secondAt]
  rw [programAt]
  obtain ⟨result, next, firstCalled, firstVerdict, evaluate⟩ := calls
  change (result = .Ok () ↔ firstStep.isSome = true) at firstVerdict
  cases firstAt : firstStep with
  | none =>
      cases result with
      | Ok done =>
          cases done
          simp [firstAt] at firstVerdict
      | Err error =>
          have rejected : statement.ntt_opening_tail call start = ok (.Err error) := by
            simp only [statement.ntt_opening_tail, firstCalled, bind_tc_ok]
            rfl
          rw [rejected]
          simp
  | some middle =>
      have accepted := firstVerdict.mpr (by simp [firstAt])
      obtain ⟨result, final, secondCalled, secondVerdict⟩ := evaluate middle firstAt
      change (result = .Ok () ↔ (nttOpeningStep ctx choose world middle second).isSome = true) at secondVerdict
      have dispatched : statement.ntt_opening_tail call start = ok result := by
        cases result with
        | Err error =>
            simp only [statement.ntt_opening_tail, firstCalled, accepted, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, secondCalled]
            rfl
        | Ok done =>
            cases done
            simp only [statement.ntt_opening_tail, firstCalled, accepted, bind_tc_ok,
              core.result.Result.Insts.CoreOpsTry.branch, secondCalled]
      rw [dispatched, Result.ok.injEq, secondVerdict, Option.isSome_iff_exists]
      constructor
      · rintro ⟨final, found⟩
        exact ⟨middle, final, rfl, found⟩
      · rintro ⟨middle', final, same, found⟩
        cases same
        exact ⟨final, found⟩

/-- Use the entrypoint’s live child match to identify the proof rows and both
openings supplied to the NTT verifier tail. -/
theorem prepared_ntt_opening_tail_from_entry_child {E F M : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M)
    (copy : core.marker.Copy Std.U64) (width count chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (countAt : count.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (child : statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512))
    (rest : InputIndexedOracle.Input)
    (matched : statement.match_wire_ntt_child input start child = ok (.Ok stop))
    (decoded : NativeGoldNttRelationWire.proofCodec.read ((input.val.drop start.val).map wireByte) = some (ctx.proof, rest))
    (openBatch : core.ops.function.FnMut F
      (Std.Usize × Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64) ×
        statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
      (core.result.Result Unit E)) (openingStart : F) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest
      HasteBootsSamplerDiagnostic.shake256ReferenceSqueeze
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
    (batchOpeningOfNativeArrays target (alloc.vec.Vec.deref child.coefficient_opening.test)
      (wireBatchEvaluationView child.coefficient_opening) (wireBatchColumnView child.coefficient_opening) =
        ctx.proof.coefficientOpening →
    batchOpeningOfNativeArrays target (alloc.vec.Vec.deref child.evaluation_opening.test)
      (wireBatchEvaluationView child.evaluation_opening) (wireBatchColumnView child.evaluation_opening) =
        ctx.proof.evaluationOpening →
    ∀ queries coefficients evaluations,
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val →
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val →
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val →
      NttBatchPairEvidence finisher target openBatch openingStart (alloc.vec.Vec.deref queries)
        (alloc.vec.Vec.deref coefficients) (alloc.vec.Vec.deref evaluations)
        child.coefficient_opening child.evaluation_opening ctx work world choose memory) →
    let coefficientRows := alloc.vec.Vec.deref child.coefficients
    let evaluationRows := alloc.vec.Vec.deref child.evaluations
    wireNttChildModel target child = ctx.proof ∧ (input.val.drop stop.val).map wireByte = rest ∧
    ∃ (config : NativeNttSampler), ∃ row matrices points queries coefficients evaluations,
      hasteboots_sampler.CanonicalSampler.new 18446744069414584321#u128 = .ok config.sampler ∧
      runNativeNttVector digest config work.rows.request = ok (row, work.rows.after) ∧
      statement.ntt_collect_compression
        (nttCompressionDrawCallback (nativeNttCompressionSample digest config ctx.shape) copy width)
        count (NativeGoldNttRelationWire.folded work.rows.after ctx.proof) = ok (.Ok matrices) ∧
      nttRawPointBuffer width chunk (alloc.vec.Vec.deref row) = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref matrices
       let build := nttPackedClaimCallback copy count width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (statement.ntt_verify_opening_inputs openBatch (alloc.vec.Vec.deref queries)
        (alloc.vec.Vec.deref coefficients) (alloc.vec.Vec.deref evaluations)
        child.coefficient_opening child.evaluation_opening openingStart = ok (.Ok ()) ↔
         ∃ after coefficient evaluation,
           (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
             .verification work (.done after) ∧
           after.receipts = [coefficient, evaluation] ∧
           coefficient.call = ⟨0, ctx.coefficients, work.obligations.queries,
             work.obligations.coefficients, ctx.proof.coefficientOpening⟩ ∧
           evaluation.call = ⟨1, ctx.evaluations, work.obligations.queries,
             work.obligations.evaluations, ctx.proof.evaluationOpening⟩ ∧
           coefficient.before = work.compression.parent ∧ coefficient.memory = memory ∧
           evaluation.before = coefficient.after ∧ evaluation.memory = coefficient.completion.pool.memory ∧
           after.parent = evaluation.after ∧ after.memory = evaluation.completion.pool.memory ∧
           (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2 =
             (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++
               ((OracleProgram.run (NativeGoldBatchPcsProgram.program
                 (coefficient.call.context ctx.tables ctx.fieldFuel coefficient.before) choose ctx.workerFuel
                 coefficient.memory) world).run.2 ++
               (OracleProgram.run (NativeGoldBatchPcsProgram.program
                 (evaluation.call.context ctx.tables ctx.fieldFuel evaluation.before) choose ctx.workerFuel
                 evaluation.memory) world).run.2)) := by
  intro world sampled agreement coefficientRows evaluationRows
  have nativeSampled := sampled
  dsimp only [world] at nativeSampled
  rw [← shake256_ntt_world_eq_deployment digest] at nativeSampled
  have frame := match_wire_ntt_child_frame target input start stop child matched
  change (input.val.drop start.val).map wireByte =
    NativeGoldNttRelationWire.proofCodec.encode (wireNttChildModel target child) ++
      (input.val.drop stop.val).map wireByte at frame
  have matchedProof := decoded
  rw [frame, NativeGoldNttRelationWire.proofCodec.read_encode] at matchedProof
  obtain ⟨proofAt, restAt⟩ := Prod.mk.inj (Option.some.inj matchedProof)
  let tail := NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).coefficientOpening ++
    (NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).evaluationOpening ++ (input.val.drop stop.val).map wireByte)
  have prefixAt : (input.val.drop start.val).map wireByte =
      NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++ tail) := by
    rw [frame]
    change
      (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++
          (NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).coefficientOpening ++
            NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).evaluationOpening))) ++
        (input.val.drop stop.val).map wireByte = _
    simp only [tail, List.append_assoc]
  rw [prefixAt] at decoded
  obtain ⟨config, row, matrices, points, queries, coefficients, evaluations, constructed, rowRan,
    compressionRan, pointsAt, collected, queriesAt, coefficientsAt, evaluationsAt⟩ :=
    prepared_ntt_openings_from_compression_loop_exact target digest ctx work copy width count chunk widthAt
      countAt chunkAt positive fits coefficientRows evaluationRows tail rest decoded nativeSampled
  have coefficientOpeningAt := (wireBatchOpeningModel_arrays target child.coefficient_opening).trans
    (congrArg NativeGoldNttRelationWire.Proof.coefficientOpening proofAt)
  have evaluationOpeningAt := (wireBatchOpeningModel_arrays target child.evaluation_opening).trans
    (congrArg NativeGoldNttRelationWire.Proof.evaluationOpening proofAt)
  have calls := agreement coefficientOpeningAt evaluationOpeningAt
    queries coefficients evaluations queriesAt coefficientsAt evaluationsAt
  refine ⟨proofAt, restAt, config, row, matrices, points, queries, coefficients, evaluations, constructed, rowRan,
    compressionRan, pointsAt, collected, ?_⟩
  rw [ntt_verify_opening_inputs_exact]
  have verdict := ntt_opening_tail_acceptance_from_two_calls _ openingStart ctx work world choose memory
    sampled (ntt_two_opening_calls_of_batch_evidence finisher target openBatch openingStart
      (alloc.vec.Vec.deref queries) (alloc.vec.Vec.deref coefficients) (alloc.vec.Vec.deref evaluations)
      child.coefficient_opening child.evaluation_opening ctx work world choose memory calls)
  constructor
  · intro accepted
    obtain ⟨after, completed⟩ := verdict.mp accepted
    have childCompleted : (OracleProgram.run (calibratedNttChild target ctx choose memory) world).run.1 =
        .verification work (.done after) := by
      rw [calibrated_ntt_child_exact]
      exact completed
    obtain ⟨coefficient, evaluation, receiptsAt, _, _, coefficientBefore, coefficientMemory,
      evaluationBefore, evaluationMemory, afterAt, memoryAt⟩ :=
      accepted_ntt_batch_handoff target ctx choose memory world work after childCompleted
    have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work after completed
    have calls := facts.calls
    rw [receiptsAt] at calls
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at calls
    have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries
      ctx.fieldFuel choose ctx.workerFuel 0 (NativeGoldNttRelationProgram.items ctx work)
      ⟨work.compression.parent, memory, []⟩ world
    obtain ⟨added, addedAt, _, openingLog⟩ := completed_batch_receipt_chain trace after facts.origin.opened
    have ordered : added = [coefficient, evaluation] := by
      simpa only [List.nil_append, receiptsAt] using addedAt.symm
    rw [ordered] at openingLog
    refine ⟨after, coefficient, evaluation, completed, receiptsAt, calls.1, calls.2,
      coefficientBefore, coefficientMemory, evaluationBefore, evaluationMemory, afterAt, memoryAt, ?_⟩
    rw [facts.origin.log]
    simpa only [NativeGoldNttRelationProgram.openings, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      congrArg (fun log => (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++ log)
        openingLog
  · rintro ⟨after, _, _, completed, _⟩
    exact verdict.mpr ⟨after, completed⟩

end HasteBootsExtractedStatement
