namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots NativeGoldNttRelationOpenings

/-- The selected driver can reject at binding or sampling. The NTT callback
converts the error and forwards the transcript returned by the rejecting stage. -/
theorem ntt_batch_callback_evidence_of_early_rejection {E F M C K T U P D V : Type}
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
    (preparation : P) (sampler : D) (finishFn : V) (operands : T)
    (error : String)
    (early :
      prepare.call_once preparation current = ok (.Err error, updated) ∨
      (prepare.call_once preparation current = ok (.Ok operands, afterPrepare) ∧
        sample.call_once sampler (afterPrepare, operands) = ok (.Err error, updated)))
    (selected : (openBatch queries values opening).call_mut current
      (if index = 0#usize then coefficients else evaluations) =
        statement.batch_verify_flow prepare sample finish current preparation sampler finishFn)
    (failure : NativeGoldBatchPcsProgram.PrefixOutcome)
    (preparedPrefix : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (call.context ctx.tables ctx.fieldFuel before.parent)) world).run.1 = failure)
    (unprepared : ∀ work, failure ≠ .prepared work) :
    NttBatchCallbackEvidence finisher target ctx world choose before call
      (nttExtractedBatchCallback openBatch mapError mapStart coefficients evaluations)
      queries values opening index current updated (.Err (convert error)) := by
  have returned : statement.batch_verify_flow prepare sample finish current preparation sampler finishFn =
      ok (.Err error, updated) := by
    rcases early with prefixReturn | ⟨prefixReturn, sampleReturn⟩
    · exact batch_verify_flow_prefix_rejection prepare sample finish current updated
        preparation sampler finishFn error prefixReturn
    · exact batch_verify_flow_sampler_rejection prepare sample finish current afterPrepare updated
        preparation sampler finishFn operands error prefixReturn sampleReturn
  have called := ntt_extracted_batch_callback_return openBatch mapError mapStart convert converted
    coefficients evaluations queries values opening index current updated (.Err error)
    (selected.trans returned)
  have modeled := NativeGoldBatchPcsProgram.run_program_of_unprepared
    (call.context ctx.tables ctx.fieldFuel before.parent) choose ctx.workerFuel before.memory
    world failure preparedPrefix unprepared
  exact .rejected failure (convert error) (congrArg Prod.fst modeled) called rfl

end HasteBootsExtractedStatement
