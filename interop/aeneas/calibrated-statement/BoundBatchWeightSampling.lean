namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def batchGoldWeightPreparation {O : Type}
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (width leftVars : Std.Usize)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (representatives : Slice Std.Usize) :
    core.ops.function.FnOnce Unit Unit (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64)) Unit) :=
  ⟨fun _ _ => statement.batch_collect_structured
    (batchGoldStructuredAt copy copyOp zero oneCall one width leftVars queries) representatives ()⟩

/-- The extracted sample stage passes the actual packed weight vectors
to the verifier, with the modeled challenge and column draws in order. -/
theorem bound_batch_weight_sampling_exact {O S R I F B D : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (bound : NativeGoldBatchBinding.Bound) (geometry : NativeBrakedownParameters.Geometry)
    (geometryAt : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some geometry)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (width leftVars : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = bound.queries.val)
    (representatives : Slice Std.Usize)
    (positionsAt : representatives.val.map UScalar.val =
      batchRepresentativePositions ctx.parameters.leftVariables.val bound.queries)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (field : core.ops.function.FnOnce F S (R × S)) (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (I × S))
    (fieldFn : F) (bindFn : B) (drawFn : D)
    (transcript afterField afterResponses : S) (represents : S → NativeTranscript.Transcript)
    (random : R) (fieldValues : R → List Nat) (indexValues : I → List Nat)
    (fieldStep : field.call_once fieldFn transcript = ok (random, afterField))
    (fieldAt : represents afterField = next)
    (randomAt : fieldValues random = state.values)
    (bindStep : bind.call_once bindFn afterField = ok afterResponses)
    (responsesAt : represents afterResponses =
      NativeGoldBatchOpening.bindResponses (represents afterField) ctx.opening)
    (drawStep : ∀ actual,
      (OracleProgram.run (NativeIndexRequest.request
        (represents afterResponses) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      ∃ indices afterIndices, draw.call_once drawFn afterResponses = ok (indices, afterIndices) ∧
        indexValues indices = actual.indices ∧ represents afterIndices = actual.transcript)
    (columns : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
      ctx.parameters ctx.opening geometry bound (.finished state next)) world).run.1 =
        .columns geometry bound state weights sample) :
    ∃ structured indices afterIndices,
      statement.batch_draw_samples field (batchGoldWeightPreparation copy copyOp zero oneCall one width leftVars
          queries representatives) bind draw transcript fieldFn () bindFn drawFn =
        ok (.Ok (random, structured, indices), afterIndices) ∧
      fieldValues random = state.values ∧
      structured.val.map (fun row => row.val.map (fun word => word.bv.toFin)) = weights ∧
      indexValues indices = sample.indices ∧ represents afterIndices = sample.transcript := by
  obtain ⟨returned, collected, modelAt⟩ := bound_batch_structured_weights_exact target copy copyOp cloneZero
    zero zeroAt oneCall one oneAt ctx world bound geometry geometryAt binding width leftVars widthAt leftAt
    queries queriesAt representatives positionsAt
  rw [NativeGoldBatchColumns.run_afterField] at columns
  cases computed : NativeGoldBatchColumns.structured ctx.parameters bound.queries with
  | none => simp only [computed] at columns; contradiction
  | some actualWeights =>
    simp only [computed] at columns
    cases drawn : (OracleProgram.run (NativeIndexRequest.request
        (NativeGoldBatchOpening.bindResponses next ctx.opening) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 with
    | none => simp only [drawn] at columns; contradiction
    | some actual =>
      simp only [drawn] at columns
      split at columns
      next _ =>
        obtain ⟨_, _, _, rfl, rfl⟩ := NativeGoldBatchColumns.Outcome.columns.inj columns
        obtain ⟨indices, afterIndices, drew, indicesAt, transcriptAt⟩ := drawStep _ (by rwa [responsesAt, fieldAt])
        cases returned with
        | Err error => rw [computed] at modelAt; contradiction
        | Ok structured =>
          have weightsAt := Option.some.inj (modelAt.trans computed)
          refine ⟨structured, indices, afterIndices, ?_, randomAt, weightsAt, indicesAt, transcriptAt⟩
          simp only [batch_draw_samples_exact, fieldStep, bind_tc_ok, batchGoldWeightPreparation, collected,
            bindStep, drew]
      next _ => contradiction

/-- The native grouping result determines the representative weights, and
the pinned response frame is bound before drawing the batch columns. -/
theorem bound_batch_grouped_weight_sampling_exact {O S R I F B D : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (bound : NativeGoldBatchBinding.Bound) (geometry : NativeBrakedownParameters.Geometry)
    (geometryAt : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some geometry)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (width leftVars : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = bound.queries.val)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (field : core.ops.function.FnOnce F S (R × S)) (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (I × S))
    (fieldFn : F) (bindFn : B) (drawFn : D)
    (transcript afterField afterResponses : S) (represents : S → NativeTranscript.Transcript)
    (random : R) (fieldValues : R → List Nat) (indexValues : I → List Nat)
    (fieldStep : field.call_once fieldFn transcript = ok (random, afterField))
    (fieldAt : represents afterField = next)
    (randomAt : fieldValues random = state.values)
    (bindStep : bind.call_once bindFn afterField = ok afterResponses)
    (writesAt : represents afterResponses =
      { represents afterField with input :=
        (represents afterField).input ++ (compiledBatchResponseWrites ctx.opening).flatten })
    (drawStep : ∀ actual,
      (OracleProgram.run (NativeIndexRequest.request
        (represents afterResponses) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      ∃ indices afterIndices, draw.call_once drawFn afterResponses = ok (indices, afterIndices) ∧
        indexValues indices = actual.indices ∧ represents afterIndices = actual.transcript)
    (columns : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
      ctx.parameters ctx.opening geometry bound (.finished state next)) world).run.1 =
        .columns geometry bound state weights sample) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups structured indices afterIndices,
      statement.batch_group_queries eq queries leftVars = ok (representatives, groups) ∧
      representatives.len.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries ∧
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val bound.queries)).2 ∧
      statement.batch_draw_samples field (batchGoldWeightPreparation copy copyOp zero oneCall one width leftVars
          queries (alloc.vec.Vec.deref representatives)) bind draw transcript fieldFn () bindFn drawFn =
        ok (.Ok (random, structured, indices), afterIndices) ∧
      fieldValues random = state.values ∧
      structured.val.map (fun row => row.val.map (fun word => word.bv.toFin)) = weights ∧
      indexValues indices = sample.indices ∧ represents afterIndices = sample.transcript := by
  intro eq
  have shape := NativeBrakedownParameters.build_spec _ _ _ geometryAt
  obtain ⟨representatives, groups, grouped, countAt, groupsAt, positions⟩ :=
    bound_batch_groups_exact target ctx world bound binding queries queriesAt leftVars leftAt shape.basic.2.1
  have responsesAt : represents afterResponses =
      NativeGoldBatchOpening.bindResponses (represents afterField) ctx.opening := by
    rw [writesAt, compiled_batch_response_writes_exact]
  obtain ⟨structured, indices, afterIndices, ran, fieldWords, weightWords, indexWords, transcriptAt⟩ :=
    bound_batch_weight_sampling_exact target copy copyOp cloneZero zero zeroAt oneCall one oneAt
      ctx world bound geometry geometryAt binding width leftVars widthAt leftAt queries queriesAt
      (alloc.vec.Vec.deref representatives) positions state next weights sample field bind draw fieldFn bindFn drawFn
      transcript afterField afterResponses represents random fieldValues indexValues fieldStep fieldAt randomAt
      bindStep responsesAt drawStep columns
  exact ⟨representatives, groups, structured, indices, afterIndices, grouped, countAt, groupsAt,
    ran, fieldWords, weightWords, indexWords, transcriptAt⟩

end HasteBootsExtractedStatement
