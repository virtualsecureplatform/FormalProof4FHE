namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The live schedule-5 worklist and count check agree with the column stage.
The sort and dedup callbacks must preserve exactly the ordered draw values. -/
theorem production_batch_worklist_dispatch_exact {S D : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (geometry : NativeBrakedownParameters.Geometry) (binding : NativeGoldBatchBinding.Bound)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (weights : List (List NativeFieldRepresentation.GoldWord)) (sample : NativeIndexRequest.Result)
    (structured : NativeGoldBatchColumns.structured ctx.parameters binding.queries = some weights)
    (drawn : (OracleProgram.run (NativeIndexRequest.request
      (NativeGoldBatchOpening.bindResponses next ctx.opening)
      NativeGoldBatchColumns.label ctx.parameters.code.blocks ctx.parameters.queries) world).run.1 = some sample)
    (chunks : List (Array Std.U8 8#usize)) (domain columns : Std.Usize)
    (positive : 0 < domain.val) (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (countAt : chunks.length = ctx.parameters.queries.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (replyAt : chunks.flatMap (fun bytes => bytes.val.map wireByte) =
      InputIndexedOracle.bytes world (NativeTranscript.requestInput
        (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses next ctx.opening) ctx.parameters.code.blocks)
        NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8)) 0 (ctx.parameters.queries.val * 8))
    (draws sorted selected : alloc.vec.Vec Std.Usize)
    (sort : core.ops.function.FnOnce S (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (dedup : core.ops.function.FnOnce D (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize))
    (sortState : S) (dedupState : D)
    (decoded : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      chunks draws.val)
    (sortRun : sort.call_once sortState draws = ok sorted)
    (permuted : sorted.val.Perm draws.val)
    (dedupRun : dedup.call_once dedupState sorted = ok selected)
    (ascending : (selected.val.map UScalar.val).Pairwise (· < ·))
    (retained : ∀ index, index ∈ selected.val ↔ index ∈ sorted.val) :
    selected.val.map UScalar.val = sample.indices ∧
      (do
        let native ← statement.batch_atomic_sort_dedup sort dedup draws sortState dedupState
        statement.batch_column_count_mismatch native.len columns) =
        ok (match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
          ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
          | .columns .. => false
          | _ => true) := by
  obtain ⟨returned, indices⟩ := batch_atomic_sort_dedup_of_index_request target ctx world next sample drawn
    chunks domain positive domainAt countAt replyAt draws sorted selected sort dedup sortState dedupState
    decoded sortRun permuted dedupRun ascending retained
  have size := congrArg List.length indices
  simp only [List.length_map] at size
  refine ⟨indices, ?_⟩
  simp only [returned, bind_tc_ok, batch_column_count_mismatch_exact, alloc.vec.Vec.len_val,
    alloc.vec.Vec.length, size, columnsAt, NativeGoldBatchColumns.run_afterField, structured]
  change (OracleProgram.run (NativeIndexRequest.request
    (NativeGoldBatchOpening.bindResponses next ctx.opening) NativeGoldBatchColumns.label
    (NativeGoldBlockCode.description.row.blocks ctx.parameters.code) ctx.parameters.queries) world).run.1 =
      some sample at drawn
  simp only [drawn]
  by_cases same : ctx.opening.columns.val.length = sample.indices.length
  · simp [same]
  · have mismatch : sample.indices.length ≠ ctx.opening.columns.val.length := Ne.symm same
    simp [same, mismatch]

end HasteBootsExtractedStatement
