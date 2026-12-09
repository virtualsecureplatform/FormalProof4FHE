namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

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
