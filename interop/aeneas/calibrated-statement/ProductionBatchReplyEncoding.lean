namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- The prepared batch's live reply and opening supply both the selected indices
and the encoded rows consumed by the native column workers. -/
theorem production_prepared_batch_reply_encoding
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
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length)) :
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
      (do
        let draws ← statement.batch_decode_atomic_indices chunks indexDomain
        let indices ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
        let response ← batchResponseAfterCount indices.len columns fun () =>
          batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
            n block stride copy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
            ((wireBatchEvaluationView opening).val.zip trees) collect
        ok (indices, response)) = ok (selected, .Ok (test, evaluations)) ∧
      test.val.map wireWord = work.test ∧
      evaluations.map (fun row => row.val.map wireWord) = work.evaluations ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      (∀ slot : Fin work.jobs.length,
        (ctx.opening.columns.val.zip (selected.val.map UScalar.val))[slot.val]? =
          some ((work.jobs.get slot).column, (work.jobs.get slot).index)) := by
  intro callback code valid logAt rootAt blockAt strideAt
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
  obtain ⟨parent, reader, chunks, _, selected, field, requested, bytesAt, decoded, _,
    normalized, passed, indicesAt, slots⟩ :=
    production_prepared_batch_reply_dispatch target ctx digest indexDomain columns domainAt columnsAt work prepared
  obtain ⟨test, evaluations, encoded, testAt, evaluationsAt⟩ :=
    prepared_batch_response_drive_of_live_opening target ctx world work prepared opening openingAt domain eight
      n block stride copy scratch size fits initial capacity testTree trees treesAt collect
      valid logAt rootAt blockAt strideAt
  refine ⟨parent, reader, chunks, selected, test, evaluations, field, requested, bytesAt, ?_,
    testAt, evaluationsAt, indicesAt, slots⟩
  dsimp only [callback, code]
  simp only [decoded, bind_tc_ok] at normalized
  simp only [decoded, normalized, batchResponseAfterCount, passed, bind_tc_ok, Bool.false_eq_true, ite_false, encoded]

end HasteBootsExtractedStatement
