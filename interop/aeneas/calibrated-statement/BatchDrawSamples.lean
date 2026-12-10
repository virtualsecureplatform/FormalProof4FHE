namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live sampler returns the exact challenge, weights and indices from the
ordered callbacks. A structured-query rejection preserves the transcript
after the field draw. -/
theorem batch_draw_samples_exact {S R W I E F P B D : Type}
    (field : core.ops.function.FnOnce F S (R × S))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result W E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (I × S))
    (transcript : S) (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D) :
    statement.batch_draw_samples field prepare bind draw transcript fieldFn prepareFn bindFn drawFn =
      (do
        let (random, afterField) ← field.call_once fieldFn transcript
        let structured ← prepare.call_once prepareFn ()
        match structured with
        | .Err error => ok (.Err error, afterField)
        | .Ok weights =>
          let afterResponses ← bind.call_once bindFn afterField
          let (indices, afterIndices) ← draw.call_once drawFn afterResponses
          ok (.Ok (random, weights, indices), afterIndices)) := by
  unfold statement.batch_draw_samples
  apply congrArg (fun next => field.call_once fieldFn transcript >>= next)
  funext first
  apply congrArg (fun next => prepare.call_once prepareFn () >>= next)
  funext structured
  cases structured <;> rfl

/-- Compose the four observed callback returns at their shared states to
obtain the exact tuple and transcript passed to the verifier tail. -/
theorem batch_draw_samples_pack_of_returns {S R W I E F P B D G : Type}
    (field : core.ops.function.FnOnce F S (R × S))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result W E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (I × S))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (start afterField afterResponses afterIndices : S)
    (random : R) (weights : W) (indices : I) (groups : G) (block stride rows : Std.Usize)
    (fieldReturn : field.call_once fieldFn start = ok (random, afterField))
    (structuredReturn : prepare.call_once prepareFn () = ok (.Ok weights))
    (bindReturn : bind.call_once bindFn afterField = ok afterResponses)
    (columnReturn : draw.call_once drawFn afterResponses = ok (indices, afterIndices)) :
    (do
      let (samples, transcript) ← statement.batch_draw_samples field prepare bind draw
        start fieldFn prepareFn bindFn drawFn
      let packed := match samples with
        | .Ok (challenge, structured, selected) =>
          core.result.Result.Ok (groups, block, stride, rows, challenge, structured, selected)
        | .Err error => core.result.Result.Err error
      ok (packed, transcript)) =
        ok (.Ok (groups, block, stride, rows, random, weights, indices), afterIndices) := by
  simp only [batch_draw_samples_exact, fieldReturn, structuredReturn, bindReturn, columnReturn, bind_tc_ok]

open FormalProof4FHE.HasteBoots in
/-- The serialized response frame relates the state handed to the column
callback to the modeled index request. The returned challenge, weights,
indices and transcript then agree with the modeled column stage. -/
theorem batch_draw_samples_of_columns {S F P B D E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (field : core.ops.function.FnOnce F S (List Nat × S))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result
      (List (List NativeFieldRepresentation.GoldWord)) E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (List Nat × S))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (transcript afterField afterResponses : S) (represents : S → NativeTranscript.Transcript)
    (fieldStep : field.call_once fieldFn transcript = ok (state.values, afterField))
    (fieldAt : represents afterField = next)
    (prepareStep : ∀ actual,
      NativeGoldBatchColumns.structured ctx.parameters binding.queries = some actual →
      prepare.call_once prepareFn () = ok (.Ok actual))
    (bindStep : bind.call_once bindFn afterField = ok afterResponses)
    (writesAt : represents afterResponses =
      { represents afterField with input :=
        (represents afterField).input ++ (compiledBatchResponseWrites ctx.opening).flatten })
    (drawStep : ∀ actual,
      represents afterResponses = NativeGoldBatchOpening.bindResponses next ctx.opening →
      (OracleProgram.run (NativeIndexRequest.request
        (represents afterResponses) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      ∃ afterIndices, draw.call_once drawFn afterResponses = ok (actual.indices, afterIndices) ∧
        represents afterIndices = actual.transcript)
    (columns : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
      ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 =
        .columns geometry binding state weights sample) :
    ∃ afterIndices, statement.batch_draw_samples field prepare bind draw transcript fieldFn prepareFn bindFn drawFn =
      ok (.Ok (state.values, weights, sample.indices), afterIndices) ∧
        represents afterIndices = sample.transcript := by
  have responsesAt : represents afterResponses = NativeGoldBatchOpening.bindResponses next ctx.opening := by
    rw [writesAt, fieldAt, compiled_batch_response_writes_exact]
  rw [NativeGoldBatchColumns.run_afterField] at columns
  cases computed : NativeGoldBatchColumns.structured ctx.parameters binding.queries with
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
        obtain ⟨afterIndices, ran, resultAt⟩ := drawStep _ responsesAt (by rw [responsesAt]; exact drawn)
        refine ⟨afterIndices, ?_, resultAt⟩
        simp only [batch_draw_samples_exact, fieldStep, bind_tc_ok, prepareStep _ computed, bindStep, ran]
      next _ => contradiction

open FormalProof4FHE.HasteBoots in
/-- The verifier's sampling adapter places the prefix operands and the
modeled challenge, weights and worklist in the tuple consumed by the tail. -/
theorem batch_draw_samples_with_operands_of_columns {S F P B D E G : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (field : core.ops.function.FnOnce F S (List Nat × S))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result
      (List (List NativeFieldRepresentation.GoldWord)) E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (List Nat × S))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (transcript afterField afterResponses : S) (represents : S → NativeTranscript.Transcript)
    (fieldStep : field.call_once fieldFn transcript = ok (state.values, afterField))
    (fieldAt : represents afterField = next)
    (prepareStep : ∀ actual,
      NativeGoldBatchColumns.structured ctx.parameters binding.queries = some actual →
      prepare.call_once prepareFn () = ok (.Ok actual))
    (bindStep : bind.call_once bindFn afterField = ok afterResponses)
    (writesAt : represents afterResponses =
      { represents afterField with input :=
        (represents afterField).input ++ (compiledBatchResponseWrites ctx.opening).flatten })
    (drawStep : ∀ actual,
      represents afterResponses = NativeGoldBatchOpening.bindResponses next ctx.opening →
      (OracleProgram.run (NativeIndexRequest.request
        (represents afterResponses) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      ∃ afterIndices, draw.call_once drawFn afterResponses = ok (actual.indices, afterIndices) ∧
        represents afterIndices = actual.transcript)
    (columns : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
      ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 =
        .columns geometry binding state weights sample)
    (groups : G) (block stride rows : Std.Usize) :
    ∃ afterIndices,
      (do
        let (samples, transcript) ← statement.batch_draw_samples field prepare bind draw
          transcript fieldFn prepareFn bindFn drawFn
        let packed := match samples with
          | .Ok (random, structured, indices) =>
            core.result.Result.Ok (groups, block, stride, rows, random, structured, indices)
          | .Err error => core.result.Result.Err error
        ok (packed, transcript)) =
          ok (.Ok (groups, block, stride, rows, state.values, weights, sample.indices), afterIndices) ∧
      represents afterIndices = sample.transcript := by
  obtain ⟨afterIndices, sampled, transcriptAt⟩ :=
    batch_draw_samples_of_columns ctx world geometry binding state next weights sample field prepare bind
      draw fieldFn prepareFn bindFn drawFn transcript afterField afterResponses represents fieldStep
      fieldAt prepareStep bindStep writesAt drawStep columns
  exact ⟨afterIndices, by simp only [sampled, bind_tc_ok], transcriptAt⟩

open FormalProof4FHE.HasteBoots in
/-- The sampler handoff uses the field state, weights, and column sample
of the same prepared batch that drives the worker pool. -/
theorem batch_draw_samples_with_operands_of_prepared {S F P B D E G : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (field : core.ops.function.FnOnce F S (List Nat × S))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result
      (List (List NativeFieldRepresentation.GoldWord)) E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (List Nat × S))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (transcript afterField afterResponses : S) (represents : S → NativeTranscript.Transcript)
    (fieldStep : field.call_once fieldFn transcript = ok (work.state.values, afterField))
    (fieldAt : ∀ next,
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
          .sampling work.geometry work.binding (.finished work.state next) →
        represents afterField = next)
    (prepareStep : ∀ actual,
      NativeGoldBatchColumns.structured ctx.parameters work.binding.queries = some actual →
      prepare.call_once prepareFn () = ok (.Ok actual))
    (bindStep : bind.call_once bindFn afterField = ok afterResponses)
    (writesAt : represents afterResponses =
      { represents afterField with input :=
        (represents afterField).input ++ (compiledBatchResponseWrites ctx.opening).flatten })
    (drawStep : ∀ actual,
      represents afterResponses = NativeGoldBatchOpening.bindResponses (represents afterField) ctx.opening →
      (OracleProgram.run (NativeIndexRequest.request
        (represents afterResponses) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      ∃ afterIndices, draw.call_once drawFn afterResponses = ok (actual.indices, afterIndices) ∧
        represents afterIndices = actual.transcript)
    (groups : G) (block stride rows : Std.Usize) :
    ∃ afterIndices,
      (do
        let (samples, transcript) ← statement.batch_draw_samples field prepare bind draw
          transcript fieldFn prepareFn bindFn drawFn
        let packed := match samples with
          | .Ok (random, structured, indices) =>
            core.result.Result.Ok (groups, block, stride, rows, random, structured, indices)
          | .Err error => core.result.Result.Err error
        ok (packed, transcript)) =
          ok (.Ok (groups, block, stride, rows, work.state.values, work.weights, work.sample.indices), afterIndices) ∧
      represents afterIndices = work.sample.transcript := by
  obtain ⟨next, prelude, columns⟩ := NativeGoldBatchPcsProgram.prepared_sampler_origin ctx world work prepared
  have afterFieldAt := fieldAt next prelude
  apply batch_draw_samples_with_operands_of_columns ctx world work.geometry work.binding
    work.state next work.weights work.sample field prepare bind draw fieldFn prepareFn bindFn drawFn
    transcript afterField afterResponses represents fieldStep afterFieldAt prepareStep bindStep writesAt
    _ columns groups block stride rows
  intro actual bound requested
  apply drawStep actual _ requested
  rw [afterFieldAt]
  exact bound

end HasteBootsExtractedStatement
