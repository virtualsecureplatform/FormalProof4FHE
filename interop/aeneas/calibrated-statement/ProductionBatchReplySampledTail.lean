namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic OracleSpec OracleComp

/-- From the response-bound SHAKE reply, the native decoder supplies the
indices for the actual Rust sampled tail and its grouped claim finish. -/
theorem production_prepared_batch_reply_sampled_tail_verdict {M : Type}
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
    (countAt : nativeCount.val = work.binding.queries.val.length)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (left : Std.Usize) (leftAt : left.val = ctx.parameters.leftVariables.val) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    let encode := fun () => batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
      n block stride copy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
      ((wireBatchEvaluationView opening).val.zip trees) collect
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
        statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback) =
          ok selected ∧
      batchResponseAfterCount selected.len columns encode = ok (.Ok (test, evaluations)) ∧
      test.val.map wireWord = work.test ∧
      evaluations.map (fun row => row.val.map wireWord) = work.evaluations ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      (∀ slot : Fin work.jobs.length,
        (ctx.opening.columns.val.zip (selected.val.map UScalar.val))[slot.val]? =
          some ((work.jobs.get slot).column, (work.jobs.get slot).index)) ∧
      ((∀ slot flow, (slot, flow) ∈ drive.completed →
          worker selected test evaluations slot = ok flow) →
        ((do
          let draws ← statement.batch_decode_atomic_indices chunks indexDomain
          let indices ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
          statement.batch_verify_sampled_tail (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) (BuiltinFnOnce _ _)
            indices.len columns "incorrect distinct column count" encode
            (fun rows => do
              match ← drive.runCallbacks (worker indices rows.1 rows.2) with
              | .Continue _ => ok (.Ok ())
              | .Break error => ok (.Err error))
            (batchGroupedClaimFinish queries (alloc.vec.Vec.deref opening.evaluations) values
              left copy width cols)) = ok (.Ok ()) ↔
          NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript)) := by
  intro callback code encode valid logAt rootAt blockAt strideAt
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
  obtain ⟨parent, reader, chunks, draws, selected, field, requested, bytesAt, decoded, _,
    normalized, passed, indicesAt, slots⟩ :=
    production_prepared_batch_reply_dispatch target ctx digest indexDomain columns domainAt columnsAt work prepared
  obtain ⟨test, evaluations, ran, testAt, evaluationsAt⟩ :=
    prepared_batch_response_drive_of_live_opening target ctx world work prepared opening openingAt domain eight
      n block stride copy scratch size fits initial capacity testTree trees treesAt collect
      valid logAt rootAt blockAt strideAt
  have encoded : batchResponseAfterCount selected.len columns encode = ok (.Ok (test, evaluations)) := by
    have encodedRows : encode () = ok (test, evaluations) := ran
    simp only [batchResponseAfterCount, passed, bind_tc_ok, Bool.false_eq_true, ite_false, encodedRows]
  have responsesAt : (alloc.vec.Vec.deref opening.evaluations).val.map (batchLiveRowModel target) =
      ctx.opening.evaluations.val := by
    rw [openingAt]
    simp only [wireBatchOpeningModel, wireOpeningModel, goldWireTable]
    apply List.map_congr_left
    intro row _
    rfl
  refine ⟨parent, reader, chunks, selected, test, evaluations, field, requested, bytesAt,
    normalized, encoded, testAt, evaluationsAt, indicesAt, slots, ?_⟩
  intro returns
  dsimp only [callback]
  simp only [decoded, bind_tc_ok] at normalized
  rw [decoded, bind_tc_ok, normalized, bind_tc_ok]
  exact production_batch_sampled_tail_verdict target ctx world work prepared pool drive flag run finished refines
    selected.len columns encode (worker selected) test evaluations encoded returns copy width cols nativeCount
    widthAt colsAt countAt queries (alloc.vec.Vec.deref opening.evaluations) values
    queriesAt responsesAt valuesAt left leftAt

end HasteBootsExtractedStatement
