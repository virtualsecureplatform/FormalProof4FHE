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

open FormalProof4FHE.HasteBoots in
/-- Once the callbacks implement the modeled draws and response binding, an
opening that reaches the column stage obtains those very same values from the
live sampler. -/
theorem batch_draw_samples_of_columns {F P B D E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next transcript : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (field : core.ops.function.FnOnce F NativeTranscript.Transcript
      (List Nat × NativeTranscript.Transcript))
    (prepare : core.ops.function.FnOnce P Unit (core.result.Result
      (List (List NativeFieldRepresentation.GoldWord)) E))
    (bind : core.ops.function.FnOnce B NativeTranscript.Transcript NativeTranscript.Transcript)
    (draw : core.ops.function.FnOnce D NativeTranscript.Transcript
      (List Nat × NativeTranscript.Transcript))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (fieldStep : field.call_once fieldFn transcript = ok (state.values, next))
    (prepareStep : ∀ actual,
      NativeGoldBatchColumns.structured ctx.parameters binding.queries = some actual →
      prepare.call_once prepareFn () = ok (.Ok actual))
    (bindStep : bind.call_once bindFn next = ok (NativeGoldBatchOpening.bindResponses next ctx.opening))
    (drawStep : ∀ actual,
      (OracleProgram.run (NativeIndexRequest.request
        (NativeGoldBatchOpening.bindResponses next ctx.opening) NativeGoldBatchColumns.label
        (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries)
        world).run.1 = some actual →
      draw.call_once drawFn (NativeGoldBatchOpening.bindResponses next ctx.opening) =
        ok (actual.indices, actual.transcript))
    (columns : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
      ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 =
        .columns geometry binding state weights sample) :
    statement.batch_draw_samples field prepare bind draw transcript fieldFn prepareFn bindFn drawFn =
      ok (.Ok (state.values, weights, sample.indices), sample.transcript) := by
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
        simp only [batch_draw_samples_exact, fieldStep, bind_tc_ok, prepareStep _ computed,
          bindStep, drawStep _ drawn]
      next _ => contradiction

end HasteBootsExtractedStatement
