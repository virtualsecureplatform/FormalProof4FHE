namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- The response-bound reader supplies the decoded draw vector for the live
worklist and count check. The sort supplies an ordered permutation and the
extracted deduplication loop removes repeated values. -/
theorem production_batch_index_dispatch_exact {S : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord))
    (structured : NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights)
    (domain columns : Std.Usize) (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (valid : NativeIndexRequest.check ctx.parameters.code.blocks ctx.parameters.queries = true)
    (sort : core.ops.function.FnOnce S (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (sortState : S)
    (sorts : ∀ draws : alloc.vec.Vec Std.Usize, ∃ sorted,
      sort.call_once sortState draws = ok sorted ∧ sorted.val.Perm draws.val ∧
        (sorted.val.map UScalar.val).Pairwise (· ≤ ·)) :
    let dedup := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    ∃ (reader : NativeShakeReader) (sample : NativeIndexRequest.Result)
      (chunks : List (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      batchIndexReader next ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
        NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample ∧
      chunks.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index) chunks draws.val ∧
      statement.batch_atomic_sort_dedup sort dedup draws sortState batchDedupCallback = ok selected ∧
      selected.val.map UScalar.val = sample.indices ∧
      (do
        let output ← statement.batch_atomic_sort_dedup sort dedup draws sortState batchDedupCallback
        statement.batch_column_count_mismatch output.len columns) =
        ok (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
          ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
          | .columns .. => false
          | _ => true) := by
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
  obtain ⟨reader, sample, chunks, words, finalized, drawn, countAt, serialized, reply, decoded, _, _⟩ :=
    batch_index_reader_decoder_exact target next ctx.opening ctx.parameters.code.blocks
      ctx.parameters.queries domain domainAt digest valid
  have wordCount : words.length = ctx.parameters.queries.val := decoded.length_eq.symm.trans countAt
  have fits : words.length ≤ Std.Usize.max := by
    have maxAt : Std.Usize.max + 1 = 2 ^ 64 := by rw [Std.Usize.max_succ_eq_pow, target]
    have bounded := ctx.parameters.queries.isLt
    omega
  let draws : alloc.vec.Vec Std.Usize := ⟨words, fits⟩
  obtain ⟨sorted, sortRun, permuted, inOrder⟩ := sorts draws
  obtain ⟨selected, dedupRun, ascending, retained⟩ := batch_dedup_callback_spec sorted inOrder
  let dedup := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
  have dedupAt : dedup.call_once batchDedupCallback sorted = ok selected := dedupRun
  have positive : 0 < domain.val := by
    rw [domainAt, NativeScalarQueryShape.power_eq_laneBits _ (Bool.and_eq_true_iff.mp valid).1]
    positivity
  obtain ⟨indices, guard⟩ := production_batch_worklist_dispatch_exact target ctx world geometry binding
    state next weights sample structured drawn chunks domain columns positive domainAt countAt columnsAt
    reply draws sorted selected sort dedup sortState batchDedupCallback decoded sortRun permuted dedupAt ascending retained
  refine ⟨reader, sample, chunks, draws, selected, finalized, drawn, serialized, decoded, ?_, indices, guard⟩
  simp only [statement.batch_atomic_sort_dedup, sortRun, bind_tc_ok]
  exact dedupAt

end HasteBootsExtractedStatement
