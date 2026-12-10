namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- The decoded worker indices and the opening handoff use the same final
SHAKE output recorded by batch preparation. -/
theorem production_prepared_batch_reply_observation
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
      (key : InputIndexedOracle.Input) (chunks : Slice (Array Std.U8 8#usize))
      (selected : alloc.vec.Vec Std.Usize),
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state parent) ∧
      batchIndexReader parent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
        some (.output key 0 (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1) ∧
      (do
        let decoded ← statement.batch_decode_atomic_indices chunks domain
        statement.batch_atomic_sort_dedup callback callback decoded batchSortCallback batchDedupCallback) =
          ok selected ∧
      NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
        ctx.parameters.queries.val (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1) =
        selected.val.map UScalar.val := by
  intro callback world
  obtain ⟨parent, reader, chunks, _, selected, field, requested, bytesAt, _, _, normalized, _, indicesAt, _⟩ :=
    production_prepared_batch_reply_dispatch target ctx digest domain columns domainAt columnsAt work prepared
  obtain ⟨prefixLog, key, reply, history, worklist, squeezed, geometry, binding, state, fieldParent,
    completed, keyAt⟩ := prepared_batch_index_reply_worklist ctx world work prepared
  have parentAt := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (completed.symm.trans field)).2.2).2
  have valid : NativeIndexRequest.check ctx.parameters.code.blocks ctx.parameters.queries = true := by
    obtain ⟨g, b, f, weights, sample, _, _, _, _, reached, _, _, _, _, _⟩ :=
      NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
    obtain ⟨_, _, _, sampled, _⟩ := NativeGoldBatchColumns.columns_origin
      NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
      ctx.fieldFuel world g b f weights sample reached
    exact NativeIndexRequest.accepted_check _ _ _ _ world sample sampled
  obtain ⟨actual, finalized, _, actualBytes, _⟩ :=
    batch_index_reader_refines parent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries digest valid
  have readerAt : actual = reader := Result.ok.inj (finalized.symm.trans requested)
  subst actual
  rw [parentAt] at keyAt
  have replyAt : reply = (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 := by
    rw [squeezed, keyAt]
    exact actualBytes.symm
  refine ⟨parent, reader, key, chunks, selected, field, requested, bytesAt, ?_, normalized, ?_⟩
  · rw [history, List.getLast?_append_of_ne_nil _ (by simp)]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, replyAt]
  · rw [← replyAt]
    exact worklist.symm.trans indicesAt.symm

end HasteBootsExtractedStatement
