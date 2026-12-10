namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Assemble the extracted sampler's tail operands from the field receipt,
the response frame and the native column callback for one prepared batch. -/
theorem production_prepared_batch_sampler_return {S F P B D E G : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (field : core.ops.function.FnOnce F S (List Nat × S))
    (prepare : core.ops.function.FnOnce P Unit
      (core.result.Result (List (List NativeFieldRepresentation.GoldWord)) E))
    (bind : core.ops.function.FnOnce B S S)
    (draw : core.ops.function.FnOnce D S (List Nat × S))
    (fieldFn : F) (prepareFn : P) (bindFn : B) (drawFn : D)
    (start afterField afterResponses afterIndices : S) (represents : S → NativeTranscript.Transcript)
    (fieldReturn : field.call_once fieldFn start = ok (work.state.values, afterField))
    (fieldAt : ∀ parent,
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
          .sampling work.geometry work.binding (.finished work.state parent) →
        represents afterField = parent)
    (structuredReturn : prepare.call_once prepareFn () = ok (.Ok work.weights))
    (bindReturn : bind.call_once bindFn afterField = ok afterResponses)
    (writesAt : represents afterResponses =
      { represents afterField with input :=
        (represents afterField).input ++ (compiledBatchResponseWrites ctx.opening).flatten })
    (selected : alloc.vec.Vec Std.Usize)
    (drawReturn : draw.call_once drawFn afterResponses = ok (selected.val.map UScalar.val, afterIndices))
    (groups : G) (block stride rows : Std.Usize) :
    let domain := NativeGoldBlockCode.description.row.blocks ctx.parameters.code
    let label := NativeGoldBatchColumns.label
    let count := ctx.parameters.queries.val * 8
    let bound := NativeIndexRequest.prepare (represents afterResponses) domain
    let key := NativeTranscript.requestInput bound label count
    let reply := InputIndexedOracle.bytes world key 0 count
    selected.val.map UScalar.val =
      NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val ctx.parameters.queries.val reply) →
    represents afterIndices = NativeTranscript.absorb
      (NativeTranscript.absorb bound 2 label (TranscriptFrame.littleEndian 8 count)) 3 label reply →
    (do
      let (samples, transcript) ← statement.batch_draw_samples field prepare bind draw
        start fieldFn prepareFn bindFn drawFn
      let packed := match samples with
        | .Ok (random, structured, indices) =>
          core.result.Result.Ok (groups, block, stride, rows, random, structured, indices)
        | .Err error => core.result.Result.Err error
      ok (packed, transcript)) =
        ok (.Ok (groups, block, stride, rows, work.state.values, work.weights, work.sample.indices), afterIndices) ∧
    represents afterIndices = work.sample.transcript := by
  intro domain label count bound key reply selectedAt transcriptAt
  obtain ⟨fieldParent, prelude, _⟩ := NativeGoldBatchPcsProgram.prepared_sampler_origin ctx world work prepared
  have responsesAt : represents afterResponses = NativeGoldBatchOpening.bindResponses fieldParent ctx.opening := by
    rw [writesAt, fieldAt fieldParent prelude, compiled_batch_response_writes_exact]
  obtain ⟨columnReturn, finalAt⟩ :=
    production_prepared_batch_column_callback ctx world work fieldParent prepared prelude draw drawFn
      afterResponses afterIndices represents responsesAt selected drawReturn selectedAt transcriptAt
  refine ⟨?_, finalAt⟩
  simp only [batch_draw_samples_exact, fieldReturn, structuredReturn, bindReturn, columnReturn, bind_tc_ok]

end HasteBootsExtractedStatement
