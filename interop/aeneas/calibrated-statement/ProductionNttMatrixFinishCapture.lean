namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

open NativeGoldNttRelationOpenings in
/-- The matrix-backed finish agrees with the grouped model on the prepared NTT handoff. -/
theorem ntt_prepared_matrix_finish_eq {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (before : Progress M) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (numVars left : Std.Usize) (copy : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (copyStep : core.marker.Copy Unit)
    (numAt : numVars.val = call.source.parameters.numVariables.val)
    (leftAt : left.val = call.source.parameters.leftVariables.val)
    (widthAt : width.val = call.source.parameters.width.val)
    (colsAt : cols.val = 2 ^ (call.source.parameters.numVariables.val - call.source.parameters.leftVariables.val))
    (workers : core.result.Result Unit String) :
    let batch := call.context ctx.tables ctx.fieldFuel before.parent
    ∀ (work : NativeGoldBatchPcsProgram.Prepared),
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared work →
      productionGroupedMatrixFinish queries (alloc.vec.Vec.deref opening.evaluations)
        values numVars left width copy copyStep workers =
      batchGroupedClaimFinish queries (alloc.vec.Vec.deref opening.evaluations)
        values left copy width cols workers := by
  intro batch work prepared
  obtain ⟨queriesBound, responsesAt, valuesBound⟩ :=
    ntt_prepared_batch_arrays_exact target ctx world before call queries values opening queriesAt valuesAt openingAt
      work prepared
  have matrix := prepared_grouped_matrix_finish_exact target batch world work prepared queries
    (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound
    numVars left width numAt leftAt widthAt copy copyStep cols colsAt workers
  have grouped := prepared_batch_grouped_claim_finish_return target batch world work prepared queries
    (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound
    left leftAt copy width cols widthAt colsAt workers
  exact matrix.trans grouped.symm

open NativeGoldNttRelationOpenings in
/-- The matrix-backed finish returns the verdict used by the NTT handoff
for a prepared batch and its modeled worker outcome. -/
theorem ntt_grouped_matrix_finish_step_exact {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (numVars left : Std.Usize) (copy : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (copyStep : core.marker.Copy Unit)
    (numAt : numVars.val = call.source.parameters.numVariables.val)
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
        ∃ returned, productionGroupedMatrixFinish queries (alloc.vec.Vec.deref opening.evaluations)
          values numVars left width copy copyStep workers = ok returned ∧
          (returned = .Ok () ↔ (nttOpeningStep ctx choose world before call).isSome = true) := by
  intro batch work prepared pool poolRan workerVerdict
  have finishEq := ntt_prepared_matrix_finish_eq target ctx world before call
    queries values opening queriesAt valuesAt openingAt numVars left copy width cols copyStep
    numAt leftAt widthAt colsAt workers work prepared
  obtain ⟨returned, finished, verdict⟩ := ntt_grouped_batch_finish_step_exact target ctx world choose before call
    queries values opening queriesAt valuesAt openingAt left copy width cols leftAt widthAt colsAt
    workers work prepared pool poolRan workerVerdict
  exact ⟨returned, finishEq.trans finished, verdict⟩

open NativeGoldNttRelationOpenings in
/-- Supply the reached callback evidence using the matrix-backed finish. -/
theorem ntt_batch_callback_evidence_of_matrix_finish {E F M : Type}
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
    (index : Std.Usize) (current updated : F) (returned : core.result.Result Unit E)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (copy : core.marker.Copy Std.U64) (numVars left width cols : Std.Usize)
    (copyStep : core.marker.Copy Unit)
    (numAt : numVars.val = call.source.parameters.numVariables.val)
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
    (finished : productionGroupedMatrixFinish queries (alloc.vec.Vec.deref opening.evaluations)
      values numVars left width copy copyStep workers = ok result)
    (called : native.call_mut current (index, queries, values, opening) = ok (returned, updated))
    (returnedAt : returned = nttConvertBatchError convert result) :
    NttBatchCallbackEvidence finisher target ctx world choose before call native queries values opening
      index current updated returned := by
  have finishEq := ntt_prepared_matrix_finish_eq target ctx world before call
    queries values opening queriesAt valuesAt openingAt numVars left copy width cols copyStep
    numAt leftAt widthAt colsAt workers work prepared
  have ran : finisher.run queries (alloc.vec.Vec.deref opening.evaluations) values left copy width cols workers =
      ok result := by
    rw [finisher.run_eq, ← finishEq]
    exact finished
  exact .finished queriesAt valuesAt openingAt copy left width cols leftAt widthAt colsAt
    work prepared pool poolRan workers result convert workerVerdict ran called returnedAt

end HasteBootsExtractedStatement
