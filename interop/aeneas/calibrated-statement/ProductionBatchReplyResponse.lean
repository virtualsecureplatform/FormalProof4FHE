namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- A rejected column stage returns the native count error before the
encoder continuation. A successful column stage passes through its result. -/
theorem production_batch_reply_response_exact {T : Type}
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
    ∃ (reader : NativeShakeReader) (chunks : Slice (Array Std.U8 8#usize)),
      batchIndexReader next ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      ∀ encode : Unit → Result T,
        (do
          let draws ← statement.batch_decode_atomic_indices chunks domain
          let selected ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
          batchResponseAfterCount selected.len columns encode) =
        match (OracleProgram.run (NativeGoldBatchColumns.afterField NativeGoldBlockCode.description
          ctx.parameters ctx.opening geometry binding (.finished state next)) world).run.1 with
        | .columns .. => do
          let result ← encode ()
          ok (.Ok result)
        | _ => ok (.Err "incorrect distinct column count") := by
  intro callback world
  obtain ⟨reader, _, chunks, draws, selected, finalized, _, bytesAt, decoded, _, sorted, _, guard⟩ :=
    production_batch_reply_count_exact target ctx geometry binding state next weights structured
      domain columns domainAt columnsAt digest valid
  simp only [decoded, bind_tc_ok, sorted] at guard
  refine ⟨reader, chunks, finalized, bytesAt, ?_⟩
  intro encode
  dsimp only [callback, world]
  simp only [decoded, bind_tc_ok, sorted, batchResponseAfterCount, guard]
  split <;> rfl

end HasteBootsExtractedStatement
