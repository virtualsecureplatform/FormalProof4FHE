namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

open NativeGoldNttRelationOpenings in
/-- Prove the reached NTT callback evidence from the selected PCS call
and error conversion, including the transcript carried to the next call. -/
theorem ntt_extracted_batch_callback_evidence_of_matrix_finish {E F M C K : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K)
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current updated : F)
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
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (called : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) = ok (result, updated)) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  have outer := ntt_extracted_batch_callback_return openBatch mapError mapStart convert converted
    coefficients evaluations queries values opening index current updated result called
  apply ntt_batch_callback_evidence_of_matrix_finish finisher target ctx world choose before call
    (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
    queries values opening index current updated (nttConvertBatchError convert result)
    queriesAt valuesAt openingAt copy numVars left width cols copyStep numAt leftAt widthAt colsAt
    work prepared pool poolRan workers result convert workerVerdict finished _ rfl
  cases result with
  | Ok value => cases value; exact outer
  | Err _ => exact outer

end HasteBootsExtractedStatement
