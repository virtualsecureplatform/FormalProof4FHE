namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic OracleSpec OracleComp

/-- Run the native worker reduction and original claim checks on the indices
and rows returned by the prepared batch's reply and encoder. -/
theorem production_prepared_batch_reply_verdict {M : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (indexDomain columns : Std.Usize) (domainAt : indexDomain.val = ctx.parameters.code.blocks.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
        (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
      .prepared work)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (domain : CalibratedNttSize) (eight : Bool) (n block stride : Std.Usize)
    (copy : core.marker.Copy Std.U64) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (fits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (testTree : EncoderRowTree ctx.parameters.width.val)
    (trees : List (EncoderRowTree ctx.parameters.width.val))
    (treesAt : trees.length = (wireBatchEvaluationView opening).val.length)
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length))
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (drive : RayonDrive (Fin work.jobs.length) String)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true))
    (worker : alloc.vec.Vec Std.Usize → Slice Std.U64 → List (Slice Std.U64) →
      Fin work.jobs.length → Result (statement.rayon_control.Flow String))
    (width cols nativeCount : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log →
    code.planRoot = domain.root →
    block.val = code.blockWidth →
    stride.val = 2 ^ code.logSize * code.blockWidth →
    ∃ (parent : NativeTranscript.Transcript) (reader : NativeShakeReader)
      (chunks : Slice (Array Std.U8 8#usize)) (selected : alloc.vec.Vec Std.Usize)
      (test : Slice Std.U64) (evaluations : List (Slice Std.U64)),
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel)
        (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
        .sampling work.geometry work.binding (.finished work.state parent) ∧
      batchIndexReader parent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) =
        (shake256NativeRead reader (ctx.parameters.queries.val * 8)).1 ∧
      test.val.map wireWord = work.test ∧
      evaluations.map (fun row => row.val.map wireWord) = work.evaluations ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      (∀ slot : Fin work.jobs.length,
        (ctx.opening.columns.val.zip (selected.val.map UScalar.val))[slot.val]? =
          some ((work.jobs.get slot).column, (work.jobs.get slot).index)) ∧
      ((∀ slot flow, (slot, flow) ∈ drive.completed →
          worker selected test evaluations slot = ok flow) →
        ((do
          let (indices, responses) ← (do
            let draws ← statement.batch_decode_atomic_indices chunks indexDomain
            let indices ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
            let responses ← batchResponseAfterCount indices.len columns fun () =>
              batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
                n block stride copy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
                ((wireBatchEvaluationView opening).val.zip trees) collect
            ok (indices, responses))
          batchNativeFinishAfterResponses (ok responses)
            (fun testRows valueRows => do
              match ← drive.runCallbacks (worker indices testRows valueRows) with
              | .Continue _ => ok (.Ok ())
              | .Break error => ok (.Err error))
            (preparedBatchComparison target ctx work copy width cols) nativeCount) = ok (.Ok ()) ↔
          NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript)) := by
  intro callback code valid logAt rootAt blockAt strideAt
  obtain ⟨parent, reader, chunks, selected, test, evaluations, field, requested, bytesAt,
    encoded, testAt, evaluationsAt, indicesAt, slots⟩ :=
    production_prepared_batch_reply_encoding target ctx digest indexDomain columns domainAt columnsAt
      work prepared opening openingAt domain eight n block stride copy scratch size fits initial capacity
      testTree trees treesAt collect valid logAt rootAt blockAt strideAt
  refine ⟨parent, reader, chunks, selected, test, evaluations, field, requested, bytesAt,
    testAt, evaluationsAt, indicesAt, slots, ?_⟩
  intro returns
  dsimp only [callback, code]
  rw [encoded, bind_tc_ok]
  exact prepared_batch_encoded_suffix_verdict target ctx
    (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)
    work prepared pool drive flag run finished refines _ (worker selected) test evaluations
    rfl returns copy width cols nativeCount widthAt colsAt countAt

end HasteBootsExtractedStatement
