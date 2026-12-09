namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- The response-bound reader supplies the decoded draw vector for the live
worklist and count check. The extracted merge sort and deduplication loop
supply the ordered distinct indices. -/
theorem production_batch_index_dispatch_exact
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
      (chunks : List (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      batchIndexReader next ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses next ctx.opening)
        NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample ∧
      chunks.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index) chunks draws.val ∧
      draws.val.map UScalar.val = sample.draws ∧
      statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback = ok selected ∧
      selected.val.map UScalar.val = sample.indices ∧
      (do
        let output ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
        statement.batch_column_count_mismatch output.len columns) =
        ok (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
          ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
          | .columns .. => false
          | _ => true) := by
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
  obtain ⟨reader, sample, chunks, words, finalized, drawn, countAt, serialized, reply, decoded, ordered, _⟩ :=
    batch_index_reader_decoder_exact target next ctx.opening ctx.parameters.code.blocks
      ctx.parameters.queries domain domainAt digest valid
  have wordCount : words.length = ctx.parameters.queries.val := decoded.length_eq.symm.trans countAt
  have fits : words.length ≤ Std.Usize.max := by
    have maxAt : Std.Usize.max + 1 = 2 ^ 64 := by rw [Std.Usize.max_succ_eq_pow, target]
    have bounded := ctx.parameters.queries.isLt
    omega
  let draws : alloc.vec.Vec Std.Usize := ⟨words, fits⟩
  obtain ⟨sorted, sortRun, permuted, inOrder⟩ := batch_sort_callback_spec draws
  obtain ⟨selected, dedupRun, ascending, retained⟩ := batch_dedup_callback_spec sorted inOrder
  let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
  have sortAt : callback.call_once batchSortCallback draws = ok sorted := sortRun
  have dedupAt : callback.call_once batchDedupCallback sorted = ok selected := dedupRun
  have positive : 0 < domain.val := by
    rw [domainAt, NativeScalarQueryShape.power_eq_laneBits _ (Bool.and_eq_true_iff.mp valid).1]
    positivity
  obtain ⟨indices, guard⟩ := production_batch_worklist_dispatch_exact target ctx world geometry binding
    state next weights sample structured drawn chunks domain columns positive domainAt countAt columnsAt
    reply draws sorted selected callback callback batchSortCallback batchDedupCallback decoded sortAt permuted dedupAt ascending retained
  refine ⟨reader, sample, chunks, draws, selected, finalized, drawn, serialized, decoded, ordered, ?_, indices, guard⟩
  change statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback = ok selected
  simp only [statement.batch_atomic_sort_dedup, sortAt, dedupAt, bind_tc_ok]

/-- A prepared batch identifies the completed field parent and the exact
column request. The native reader and decoder reconstruct its ordered draws,
and the selected indices pair with proof columns at the same worker slots. -/
theorem production_prepared_batch_index_dispatch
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
      (chunks : List (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state parent) ∧
      batchIndexReader parent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index) chunks draws.val ∧
      draws.val.map UScalar.val = work.sample.draws ∧
      statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback = ok selected ∧
      statement.batch_column_count_mismatch selected.len columns = ok false ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      (∀ slot : Fin work.jobs.length,
        (ctx.opening.columns.val.zip (selected.val.map UScalar.val))[slot.val]? =
          some ((work.jobs.get slot).column, (work.jobs.get slot).index)) := by
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs,
    prior, _, _, _, attached, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨parent, field, structured, drawn, sameCount⟩ := NativeGoldBatchColumns.columns_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world geometry binding state weights sample prior
  have request := NativeIndexRequest.accepted_check _ _ _ _ world sample drawn
  obtain ⟨reader, actual, chunks, draws, selected, finalized, requested, serialized, decoded,
    ordered, normalized, selectedAt, guard⟩ := production_batch_index_dispatch_exact target ctx geometry
      binding state parent weights structured domain columns domainAt columnsAt digest request
  have sameSample : actual = sample := Option.some.inj (requested.symm.trans drawn)
  subst actual
  have columnsReady : (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
    ctx.parameters ctx.opening geometry binding (.finished state parent)) world).run.1 =
      .columns geometry binding state weights sample := by
    rw [NativeGoldBatchColumns.run_afterField]
    simp only [structured, drawn, sameCount, ite_true]
  rw [columnsReady] at guard
  have passed : statement.batch_column_count_mismatch selected.len columns = ok false := by
    rw [normalized, bind_tc_ok] at guard
    exact guard
  obtain ⟨jobsAt, columnsPaired⟩ := NativeGoldPcsWorkers.attach_spec _ _ _ attached
  have indicesAt := selectedAt.trans jobsAt.symm
  refine ⟨parent, reader, chunks, draws, selected, field, finalized, serialized, decoded,
    ordered, normalized, passed, indicesAt, ?_⟩
  intro slot
  apply List.getElem?_zip_eq_some.mpr
  constructor
  · rw [← columnsPaired, List.getElem?_map, List.getElem?_eq_getElem slot.isLt]
    rfl
  · rw [indicesAt, List.getElem?_map, List.getElem?_eq_getElem slot.isLt]
    rfl

end HasteBootsExtractedStatement
