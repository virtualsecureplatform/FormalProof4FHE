namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic hasteboots_sampler

/-- The prepared field receipt and the extracted decoder belong to the same
logged column request, and the decoder supplies the exact worker indices. -/
theorem production_prepared_batch_field_worklist_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
        .prepared work)
    (domain columns : Std.Usize) (domainAt : domain.val = ctx.parameters.code.blocks.val)
    (columnsAt : columns.val = ctx.opening.columns.val.length)
    (sampler : CanonicalSampler) (fits : sampler.bytes ≤ 16#usize)
    (pEq : sampler.p.val = NativeFields.goldilocksModulus)
    (mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus)
    (width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus)
    (start final : NativeFieldPhase batchFieldFinalize digest) (values : List Std.U128)
    (phaseAt : start.buffered.phase = NativePrimeRequest.phase NativeFields.goldilocksModulus work.binding.parent
      .vector NativeGoldBatchPrelude.randomLabel work.geometry.randomCount)
    (padding : InputIndexedOracle.Input) (paddingSize : padding.length = 7)
    (cacheSize : start.reader.stored.length = 136) (cursorValid : start.reader.cursor < 136)
    (receiptFits : final.buffered.phase.consumed.length < 2 ^ 128)
    (sampled : sampleCoefficients sampler
      (nativeFieldCallback batchFieldFinalize digest sampler.bytes.val ((UScalar.le_equiv _ _).mp fits))
      work.geometry.randomCount.val start = ok (values, final)) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    let serialize := fun state : NativeFieldPhase batchFieldFinalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    ∃ (fieldParent : NativeTranscript.Transcript) (prefixLog : List NativeTranscript.Observation)
      (key reply : InputIndexedOracle.Input)
      (reader : NativeShakeReader) (chunks : Slice (Array Std.U8 8#usize))
      (selected : alloc.vec.Vec Std.Usize),
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state fieldParent) ∧
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 =
        prefixLog ++ [.start key, .output key 0 reply] ∧
      key = NativeTranscript.requestInput
        (NativeIndexRequest.prepare (NativeGoldBatchOpening.bindResponses fieldParent ctx.opening)
          ctx.parameters.code.blocks) NativeGoldBatchColumns.label (ctx.parameters.queries.val * 8) ∧
      work.jobs.map NativeGoldColumnWorker.Job.index =
        NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
          ctx.parameters.queries.val reply) ∧
      batchIndexReader fieldParent ctx.opening ctx.parameters.code.blocks ctx.parameters.queries = ok reader ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) = reply ∧
      (do
        let decoded ← statement.batch_decode_atomic_indices chunks domain
        statement.batch_atomic_sort_dedup callback callback decoded batchSortCallback batchDedupCallback) =
          ok selected ∧
      selected.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index ∧
      work.state.phase = final.buffered.phase ∧
      work.random.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)) =
        values.map (fun word => (⟨BitVec.ofNat 64 word.val⟩ : Std.U64)) ∧
      ∃ attempts raw,
        shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
          some (raw, serialize final) ∧
        fieldParent.input = final.buffered.phase.pending.input ++ TranscriptFrame.encode
          ⟨5, final.buffered.phase.label,
            (CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [raw]).run.1⟩ := by
  intro callback world serialize
  obtain ⟨fieldParent, prefixLog, key, reply, field, history, keyAt, jobsAt, phase,
    randomAt, attempts, raw, reads, receipt⟩ :=
    production_prepared_batch_field_return ctx work digest prepared sampler fits pEq mask width
      start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits sampled
  obtain ⟨parent, reader, observedKey, chunks, selected, nativeField, requested, bytesAt,
    observed, normalized, selectedAt⟩ :=
    production_prepared_batch_reply_observation target ctx digest domain columns domainAt columnsAt work prepared
  have parentAt := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (nativeField.symm.trans field)).2.2).2
  subst parent
  have lastAt : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
      some (.output key 0 reply) := by
    rw [history, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have replyAt := (NativeTranscript.Observation.output.inj (Option.some.inj (observed.symm.trans lastAt))).2.2
  rw [replyAt] at bytesAt selectedAt
  exact ⟨fieldParent, prefixLog, key, reply, reader, chunks, selected, field, history, keyAt, jobsAt,
    requested, bytesAt, normalized, selectedAt.symm.trans jobsAt.symm, phase, randomAt,
    attempts, raw, reads, receipt⟩

end HasteBootsExtractedStatement
