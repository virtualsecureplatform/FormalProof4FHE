namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- A prepared batch supplies the native representative grouping and the
packed weight vectors consumed by the sampler and the finisher. -/
theorem prepared_batch_grouped_sampler_return {O S R I F B D : Type}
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
    (start afterField afterResponses afterIndices : S)
    (random : R) (indices : I) (fieldValues : R → List Nat) (indexValues : I → List Nat)
    (represents : S → NativeTranscript.Transcript)
    (fieldReturn : field.call_once fieldFn start = ok (random, afterField))
    (bindReturn : bind.call_once bindFn afterField = ok afterResponses)
    (drawReturn : draw.call_once drawFn afterResponses = ok (indices, afterIndices))
    (randomAt : fieldValues random = work.state.values)
    (indicesAt : indexValues indices = work.sample.indices)
    (transcriptAt : represents afterIndices = work.sample.transcript) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups structured,
      statement.batch_group_queries eq queries leftVars = ok (representatives, groups) ∧
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2 ∧
      (do
        let (samples, transcript) ← statement.batch_draw_samples field
          (batchGoldWeightPreparation copy copyOp zero oneCall one width leftVars
            queries (alloc.vec.Vec.deref representatives)) bind draw start fieldFn () bindFn drawFn
        have packed := match samples with
          | .Ok (challenge, weights, selected) =>
            core.result.Result.Ok (groups, block, stride, rows, challenge, weights, selected)
          | .Err error => core.result.Result.Err error
        ok (packed, transcript)) =
          ok (.Ok (groups, block, stride, rows, random, structured, indices), afterIndices) ∧
      fieldValues random = work.state.values ∧
      structured.val.map (fun row => row.val.map (fun word => word.bv.toFin)) = work.weights ∧
      indexValues indices = work.sample.indices ∧ represents afterIndices = work.sample.transcript := by
  intro eq
  obtain ⟨parent, prelude, _⟩ := NativeGoldBatchPcsProgram.prepared_sampler_origin ctx world work prepared
  obtain ⟨geometryAt, bindingAt, _, _⟩ := NativeGoldBatchPrelude.sampling_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world work.geometry work.binding (.finished work.state parent) prelude
  have shape := NativeBrakedownParameters.build_spec _ _ _ geometryAt
  obtain ⟨representatives, groups, grouped, _, groupsAt, positions⟩ :=
    bound_batch_groups_exact target ctx world work.binding bindingAt queries queriesAt leftVars leftAt shape.basic.2.1
  obtain ⟨structured, collected, weightsAt⟩ := prepared_batch_structured_weights_return
    target copy copyOp cloneZero zero zeroAt oneCall one oneAt ctx world work prepared width leftVars
    widthAt leftAt queries queriesAt (alloc.vec.Vec.deref representatives) positions
  refine ⟨representatives, groups, structured, grouped, groupsAt, ?_,
    randomAt, weightsAt, indicesAt, transcriptAt⟩
  have preparationReturn :
      (batchGoldWeightPreparation copy copyOp zero oneCall one width leftVars queries
        (alloc.vec.Vec.deref representatives)).call_once () () = ok (.Ok structured) := collected
  simp only [batch_draw_samples_exact, fieldReturn, preparationReturn, bindReturn, drawReturn, bind_tc_ok]

end HasteBootsExtractedStatement
