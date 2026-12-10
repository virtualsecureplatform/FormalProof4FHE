namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots NativeGoldNttRelationOpenings

/-- A replayed model verdict and the selected Rust driver's return supply
the NTT opening evidence at the actual callback state. -/
theorem ntt_batch_callback_evidence_of_driver {E F M C K T U P D V : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current afterPrepare updated : F)
    (prepare : core.ops.function.FnOnce P F (core.result.Result T String × F))
    (sample : core.ops.function.FnOnce D (F × T) (core.result.Result U String × F))
    (finish : core.ops.function.FnOnce V U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finishFn : V) (operands : T) (sampled : U)
    (result : core.result.Result Unit String)
    (prefixReturn : prepare.call_once preparation current = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, updated))
    (tailReturn : finish.call_once finishFn sampled = ok result)
    (selected : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) =
        statement.batch_verify_flow prepare sample finish current preparation sampler finishFn)
    (outcome : NativeGoldBatchPcsProgram.Outcome M) (log : List NativeTranscript.Observation)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run =
        (outcome, log))
    (verdict : result = .Ok () ↔ (advance before call outcome).isSome = true) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  have called := ntt_extracted_batch_callback_of_driver openBatch mapError mapStart convert converted
    coefficients evaluations queries values opening index prepare sample finish preparation sampler finishFn
    current afterPrepare updated operands sampled result prefixReturn sampleReturn tailReturn selected
  refine .replayed result convert outcome log executed verdict ?_ rfl
  cases result with
  | Ok value => cases value; exact called
  | Err _ => exact called

/-- A checked driver return and its acceptance equivalence give NTT callback
evidence without reconstructing the internal sampler and finisher calls. -/
theorem ntt_batch_callback_evidence_of_completed_return {E F M C K : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current updated : F)
    (result : core.result.Result Unit String)
    (returned : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) = ok (result, updated))
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (log : List NativeTranscript.Observation)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run =
        (.completed work completion, log))
    (driverVerdict : result = .Ok () ↔
      NativeGoldBatchPcsProgram.status (call.context ctx.tables ctx.fieldFuel before.parent)
        work completion.pool = .accepted work.sample.transcript) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  let pcs := call.context ctx.tables ctx.fieldFuel before.parent
  have origin := NativeGoldBatchPcsProgram.completed_origin pcs choose ctx.workerFuel before.memory
    world work completion (congrArg Prod.fst executed)
  have advanceAt : (advance before call (.completed work completion)).isSome = true ↔
      completion.status = .accepted work.sample.transcript := by
    cases statusAt : completion.status with
    | accepted parent =>
      have flags := (NativeGoldBatchPcsProgram.status_accepted pcs work completion.pool parent).mp
        (origin.status.symm.trans statusAt)
      simp only [advance, statusAt, Option.isSome_some, flags.2.2]
    | columns | claim _ | suspended =>
      simp [advance, statusAt]
  have verdict : result = .Ok () ↔ (advance before call (.completed work completion)).isSome = true := by
    rw [advanceAt, origin.status]
    exact driverVerdict
  have called := ntt_extracted_batch_callback_return openBatch mapError mapStart convert converted
    coefficients evaluations queries values opening index current updated result returned
  refine .replayed result convert (.completed work completion) log executed verdict ?_ rfl
  cases result with
  | Ok value => cases value; exact called
  | Err _ => exact called

/-- A driver acceptance theorem at the returned transcript can supply NTT
evidence directly from the prepared batch and completed worker run. -/
theorem ntt_batch_callback_evidence_of_prepared_return {E F M C K : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current updated : F)
    (result : core.result.Result Unit String)
    (returned : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) = ok (result, updated))
    (work : NativeGoldBatchPcsProgram.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (workerLog : List NativeTranscript.Observation)
    (prepared : (OracleProgram.run
      (NativeGoldBatchPcsProgram.prepareProgram (call.context ctx.tables ctx.fieldFuel before.parent))
      world).run.1 = .prepared work)
    (ranPool : (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
      (NativeGoldBatchPcsProgram.workers work) before.memory) world).run = (pool, workerLog))
    (driverAccepts :
      (openBatch queries values opening).call_mut current
        (if index = 0#usize then coefficients else evaluations) = ok (.Ok (), updated) ↔
      NativeGoldBatchPcsProgram.status (call.context ctx.tables ctx.fieldFuel before.parent)
        work pool = .accepted work.sample.transcript) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  have executed := NativeGoldBatchPcsProgram.run_program_of_prepared_pool
    (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory
    world work pool workerLog prepared ranPool
  have verdict : result = .Ok () ↔ NativeGoldBatchPcsProgram.status
      (call.context ctx.tables ctx.fieldFuel before.parent) work pool = .accepted work.sample.transcript := by
    simpa only [returned, Result.ok.injEq, Prod.mk.injEq, and_true] using driverAccepts
  exact ntt_batch_callback_evidence_of_completed_return finisher target ctx world choose before call
    openBatch mapError mapStart convert converted coefficients evaluations queries values opening
    index current updated result returned work _ _ executed verdict

/-- The transcript-aware batch-flow verdict supplies the two NTT callback
branches at the same native transcript that the driver returned. -/
theorem ntt_batch_callback_evidence_of_prepared_flow {E F M C K T U P D V : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current updated : F)
    (result : core.result.Result Unit String)
    (prepare : core.ops.function.FnOnce P F (core.result.Result T String × F))
    (sample : core.ops.function.FnOnce D (F × T) (core.result.Result U String × F))
    (finish : core.ops.function.FnOnce V U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finishFn : V)
    (selected : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) =
      statement.batch_verify_flow prepare sample finish current preparation sampler finishFn)
    (returned : statement.batch_verify_flow prepare sample finish current preparation sampler finishFn =
      ok (result, updated))
    (work : NativeGoldBatchPcsProgram.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (workerLog : List NativeTranscript.Observation)
    (prepared : (OracleProgram.run
      (NativeGoldBatchPcsProgram.prepareProgram (call.context ctx.tables ctx.fieldFuel before.parent))
      world).run.1 = .prepared work)
    (ranPool : (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
      (NativeGoldBatchPcsProgram.workers work) before.memory) world).run = (pool, workerLog))
    (represents : F → NativeTranscript.Transcript)
    (committed : represents updated = work.sample.transcript)
    (driverAccepts :
      statement.batch_verify_flow prepare sample finish current preparation sampler finishFn =
        ok (.Ok (), updated) ↔
      NativeGoldBatchPcsProgram.status (call.context ctx.tables ctx.fieldFuel before.parent)
        work pool = .accepted (represents updated)) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  apply ntt_batch_callback_evidence_of_prepared_return finisher target ctx world choose before call
    openBatch mapError mapStart convert converted coefficients evaluations queries values opening
    index current updated result (selected.trans returned) work pool workerLog prepared ranPool
  simpa only [selected, committed] using driverAccepts

/-- For a completed replay, the sampled tail verdict determines whether the
NTT opening advances. The accepting transcript is the one in the work. -/
theorem ntt_batch_callback_evidence_of_completed_driver {E F M C K T U P D V : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current afterPrepare updated : F)
    (prepare : core.ops.function.FnOnce P F (core.result.Result T String × F))
    (sample : core.ops.function.FnOnce D (F × T) (core.result.Result U String × F))
    (finish : core.ops.function.FnOnce V U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finishFn : V) (operands : T) (sampled : U)
    (result : core.result.Result Unit String)
    (prefixReturn : prepare.call_once preparation current = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, updated))
    (tailReturn : finish.call_once finishFn sampled = ok result)
    (selected : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) =
        statement.batch_verify_flow prepare sample finish current preparation sampler finishFn)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (log : List NativeTranscript.Observation)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory) world).run =
        (.completed work completion, log))
    (tailVerdict : finish.call_once finishFn sampled = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status (call.context ctx.tables ctx.fieldFuel before.parent)
        work completion.pool = .accepted work.sample.transcript) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  have returned := selected.trans (batch_verify_flow_return_of_sample prepare sample finish
    current afterPrepare updated preparation sampler finishFn operands sampled result
    prefixReturn sampleReturn tailReturn)
  have verdict : result = .Ok () ↔ NativeGoldBatchPcsProgram.status
      (call.context ctx.tables ctx.fieldFuel before.parent) work completion.pool =
        .accepted work.sample.transcript := by
    rw [← tailVerdict, tailReturn, Result.ok.injEq]
  exact ntt_batch_callback_evidence_of_completed_return finisher target ctx world choose before call
    openBatch mapError mapStart convert converted coefficients evaluations queries values opening
    index current updated result returned work completion log executed verdict

/-- Compose preparation and the worker replay before applying the completed
driver evidence. The observation log is the prefix log followed by worker observations. -/
theorem ntt_batch_callback_evidence_of_prepared_driver {E F M C K T U P D V : Type}
    (finisher : NttBatchFinisher)
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (openBatch : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      Slice (alloc.vec.Vec Std.U64) →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      core.ops.function.FnMut F C (core.result.Result Unit String))
    (mapError : core.ops.function.FnOnce K String E) (mapStart : K) (convert : String → E)
    (converted : ∀ error, mapError.call_once mapStart error = ok (convert error))
    (coefficients evaluations : C)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (index : Std.Usize) (current afterPrepare updated : F)
    (prepare : core.ops.function.FnOnce P F (core.result.Result T String × F))
    (sample : core.ops.function.FnOnce D (F × T) (core.result.Result U String × F))
    (finish : core.ops.function.FnOnce V U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finishFn : V) (operands : T) (sampled : U)
    (result : core.result.Result Unit String)
    (prefixReturn : prepare.call_once preparation current = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, updated))
    (tailReturn : finish.call_once finishFn sampled = ok result)
    (selected : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) =
        statement.batch_verify_flow prepare sample finish current preparation sampler finishFn)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (workerLog : List NativeTranscript.Observation)
    (prepared : (OracleProgram.run
      (NativeGoldBatchPcsProgram.prepareProgram (call.context ctx.tables ctx.fieldFuel before.parent))
      world).run.1 = .prepared work)
    (ranPool : (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
      (NativeGoldBatchPcsProgram.workers work) before.memory) world).run = (pool, workerLog))
    (tailVerdict : finish.call_once finishFn sampled = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status (call.context ctx.tables ctx.fieldFuel before.parent)
        work pool = .accepted work.sample.transcript) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (nttConvertBatchError convert result) := by
  have executed := NativeGoldBatchPcsProgram.run_program_of_prepared_pool
    (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory
    world work pool workerLog prepared ranPool
  exact ntt_batch_callback_evidence_of_completed_driver finisher target ctx world choose before call
    openBatch mapError mapStart convert converted coefficients evaluations queries values opening
    index current afterPrepare updated prepare sample finish preparation sampler finishFn operands sampled
    result prefixReturn sampleReturn tailReturn selected work _ _ executed tailVerdict

end HasteBootsExtractedStatement
