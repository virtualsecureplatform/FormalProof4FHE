namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Lift the packed sampler and the decoded operands of a prepared Rust batch
to driver acceptance. The closure body equation identifies the native sampler
with the extracted grouping-dependent draw. -/
theorem production_batch_flow_of_grouped_sampler {O S R I F B D T P A C M E : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (width leftVars block stride rows : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (field : core.ops.function.FnOnce F S (R × S)) (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (I × S))
    (fieldFn : F) (bindFn : B) (drawFn : D)
    (afterPrepare afterField afterResponses afterIndices : S)
    (random : R) (indices : I) (fieldValues : R → List Nat) (indexValues : I → List Nat)
    (represents : S → NativeTranscript.Transcript)
    (fieldReturn : field.call_once fieldFn afterPrepare = ok (random, afterField))
    (bindReturn : bind.call_once bindFn afterField = ok afterResponses)
    (drawReturn : draw.call_once drawFn afterResponses = ok (indices, afterIndices))
    (randomAt : fieldValues random = work.state.values)
    (indicesAt : indexValues indices = work.sample.indices)
    (transcriptAt : represents afterIndices = work.sample.transcript)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (preparation : P) (initial final : S) (operands : T)
    (prefixReturn : prepare.call_once preparation initial = ok (.Ok operands, afterPrepare))
    (sample : core.ops.function.FnOnce A (S × T) (core.result.Result
      (alloc.vec.Vec Std.Usize × Std.Usize × Std.Usize × Std.Usize × R ×
        alloc.vec.Vec (alloc.vec.Vec Std.U64) × I) E × S))
    (sampler : A) (structuredError : E)
    (finish : core.ops.function.FnOnce C
      (alloc.vec.Vec Std.Usize × Std.Usize × Std.Usize × Std.Usize × R ×
        alloc.vec.Vec (alloc.vec.Vec Std.U64) × I) (core.result.Result Unit E))
    (finisher : C) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    (∀ representatives groups, statement.batch_group_queries eq queries leftVars = ok (representatives, groups) →
      sample.call_once sampler (afterPrepare, operands) = (do
        let (packed, transcript) ← (do
          let (samples, transcript) ← statement.batch_draw_samples field
            (batchGoldWeightPreparation copy copyOp zero oneCall one width leftVars
              queries (alloc.vec.Vec.deref representatives)) bind draw afterPrepare fieldFn () bindFn drawFn
          have packed := match samples with
            | .Ok (challenge, weights, selected) =>
              core.result.Result.Ok (groups, block, stride, rows, challenge, weights, selected)
            | .Err error => core.result.Result.Err error
          ok (packed, transcript))
        match packed with
        | .Ok value => ok (.Ok value, transcript)
        | .Err _ => ok (.Err structuredError, transcript))) →
    (∀ (groups : alloc.vec.Vec Std.Usize) (structured : alloc.vec.Vec (alloc.vec.Vec Std.U64)),
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2 →
      fieldValues random = work.state.values →
      structured.val.map (fun row => row.val.map (fun word => word.bv.toFin)) = work.weights →
      indexValues indices = work.jobs.map NativeGoldColumnWorker.Job.index →
      (finish.call_once finisher (groups, block, stride, rows, random, structured, indices) = ok (.Ok ()) ↔
        NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript)) →
    (statement.batch_verify_flow prepare sample finish initial preparation sampler finisher =
      ok (.Ok (), final) ↔
      final = afterIndices ∧
        NativeGoldBatchPcsProgram.status ctx work pool = .accepted (represents final)) := by
  intro eq sampleBody tail
  obtain ⟨representatives, groups, structured, grouped, groupsAt, packed,
    fieldAt, weightsAt, selectedAt, committed⟩ :=
    prepared_batch_grouped_sampler_return target copy copyOp cloneZero zero zeroAt oneCall one oneAt
      ctx world work prepared width leftVars block stride rows widthAt leftAt queries queriesAt
      field bind draw fieldFn bindFn drawFn afterPrepare afterField afterResponses afterIndices
      random indices fieldValues indexValues represents fieldReturn bindReturn drawReturn randomAt indicesAt transcriptAt
  have jobsAt := selectedAt.trans (NativeGoldBatchPcsProgram.prepared_jobs ctx world work prepared).1.symm
  have sampleReturn :
      sample.call_once sampler (afterPrepare, operands) =
        ok (.Ok (groups, block, stride, rows, random, structured, indices), afterIndices) := by
    rw [sampleBody representatives groups grouped, packed, bind_tc_ok]
  exact production_batch_flow_verdict ctx work pool prepare sample finish preparation sampler finisher
    initial afterPrepare afterIndices operands (groups, block, stride, rows, random, structured, indices)
    represents prefixReturn sampleReturn committed
    (tail groups structured groupsAt fieldAt weightsAt jobsAt) final

end HasteBootsExtractedStatement
