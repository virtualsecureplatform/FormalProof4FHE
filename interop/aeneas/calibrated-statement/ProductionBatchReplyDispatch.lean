namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- Run the extracted decoder, worklist normalization and count guard on
the response-bound SHAKE reply. The guard agrees with the model's column
stage even when the supplied column count causes rejection. -/
theorem production_batch_reply_count_exact
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord))
    (structured : NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights)
    (domain columns : Std.Usize) (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (valid : NativeIndexRequest.check ctx.parameters.code.blocks ctx.parameters.queries = true) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    ∃ (reader : NativeShakeReader) (sample : NativeIndexRequest.Result)
      (chunks : Slice (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      batchIndexReader next ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
        NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      statement.batch_decode_atomic_indices chunks domain = ok draws ∧
      draws.val.map UScalar.val = sample.draws ∧
      statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback = ok selected ∧
      selected.val.map UScalar.val = sample.indices ∧
      (do
        let draws ← statement.batch_decode_atomic_indices chunks domain
        let selected ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
        statement.batch_column_count_mismatch selected.len columns) =
        ok (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
          ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
          | .columns .. => false
          | _ => true) := by
  intro callback world
  obtain ⟨reader, sample, words, draws, selected, finalized, drawn, bytesAt, decoded,
    ordered, normalized, indices, guard⟩ :=
    production_batch_index_dispatch_exact target ctx geometry binding state next weights structured
      domain columns domainAt columnsAt digest valid
  let chunks : Slice (Array Std.U8 8#usize) := ⟨words, by
    rw [decoded.length_eq]
    exact draws.property⟩
  obtain ⟨actual, ran, contents⟩ := batch_decode_atomic_indices_exact chunks domain draws.val decoded
  have same : actual = draws := Subtype.ext contents
  subst actual
  exact ⟨reader, sample, chunks, draws, selected, finalized, drawn, bytesAt, ran, ordered,
    normalized, indices, by simpa only [ran, bind_tc_ok] using guard⟩

/-- The extracted Rust decoder and index normalization consume the prepared
batch's response-bound SHAKE reply and supply the indices for its worker jobs. -/
theorem production_prepared_batch_reply_dispatch
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (domain columns : Std.Usize) (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
        (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
      .prepared work) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    ∃ (parent : NativeTranscript.Transcript) (reader : NativeShakeReader)
      (chunks : Slice (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state parent) ∧
      batchIndexReader parent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      statement.batch_decode_atomic_indices chunks domain = ok draws ∧
      draws.val.map UScalar.val = work.sample.draws ∧
      (do
        let decoded ← statement.batch_decode_atomic_indices chunks domain
        statement.batch_atomic_sort_dedup callback callback decoded batchSortCallback batchDedupCallback) =
          ok selected ∧
      statement.batch_column_count_mismatch selected.len columns = ok false ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      (∀ slot : Fin work.jobs.length,
        (ctx.opening.columns.val.zip (selected.val.map UScalar.val))[slot.val]? =
          some ((work.jobs.get slot).column, (work.jobs.get slot).index)) := by
  intro callback world
  obtain ⟨parent, reader, words, draws, selected, field, requested, bytesAt, decoded,
    ordered, normalized, passed, indices, slots⟩ :=
    production_prepared_batch_index_dispatch target ctx digest domain columns domainAt columnsAt work prepared
  let chunks : Slice (Array Std.U8 8#usize) := ⟨words, by
    rw [decoded.length_eq]
    exact draws.property⟩
  obtain ⟨actual, ran, contents⟩ := batch_decode_atomic_indices_exact chunks domain draws.val decoded
  have same : actual = draws := Subtype.ext contents
  subst actual
  exact ⟨parent, reader, chunks, draws, selected, field, requested, bytesAt, ran, ordered,
    by simpa only [ran, bind_tc_ok] using normalized, passed, indices, slots⟩

end HasteBootsExtractedStatement
