namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic hasteboots_sampler

def batchFieldFinalize (input : InputIndexedOracle.Input) : Fin 25 → Std.U64 :=
  shake256ReferenceFinalize (input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))

/-- The native sampler returns the exact words in the prepared batch field
state and the receipt for its pre-column transcript. -/
theorem production_prepared_batch_field_state
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
        .prepared work)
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
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    let serialize := fun state : NativeFieldPhase batchFieldFinalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    ∃ fieldParent,
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state fieldParent) ∧
      work.state.values = values.map UScalar.val ∧
      work.state.phase = final.buffered.phase ∧
      fieldParent.profile = final.buffered.phase.pending.profile ∧
      ∃ attempts raw,
        shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
          some (raw, serialize final) ∧
        fieldParent.input = final.buffered.phase.pending.input ++ TranscriptFrame.encode
          ⟨5, final.buffered.phase.label,
            (CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [raw]).run.1⟩ := by
  intro world serialize
  have worldAt : shake256CoreWorld batchFieldFinalize shake256KeccakPermute shake256RustRateByte digest =
      world := shake256_ntt_world_eq_deployment digest
  obtain ⟨fieldParent, prelude, _⟩ := NativeGoldBatchPcsProgram.prepared_sampler_origin ctx world work prepared
  obtain ⟨words, phase, attempts, raw, reads, receipt⟩ :=
    prepared_batch_field_of_native_sampler ctx work.geometry work.binding work.state fieldParent sampler fits
      pEq mask width start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits
      (worldAt.symm ▸ prelude) sampled
  rw [worldAt] at receipt
  have fieldRun := (NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world
    work.geometry work.binding (.finished work.state fieldParent) prelude).2.2.2
  rw [NativeGoldBatchPrelude.sample, NativePrimeRequest.request_eq_collector] at fieldRun
  have parentAt := NativeFieldVector.request_finished_parent _ _ _ _ _ _ _ _ fieldRun
  have profileAt : fieldParent.profile = final.buffered.phase.pending.profile := by
    rw [parentAt, ← phase]
    rfl
  exact ⟨fieldParent, prelude, words, phase, profileAt, attempts, raw, reads, receipt⟩

/-- The native field callback returns the modeled field words and the same
complete pre-column transcript, provided its observed receipt and profile agree. -/
theorem production_prepared_batch_field_callback {S F : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
        .prepared work)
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
      work.geometry.randomCount.val start = ok (values, final))
    (field : core.ops.function.FnOnce F S (List Nat × S)) (fieldFn : F)
    (transcript afterField : S) (represents : S → NativeTranscript.Transcript)
    (returned : field.call_once fieldFn transcript = ok (values.map UScalar.val, afterField))
    (profileAt : (represents afterField).profile = final.buffered.phase.pending.profile)
    (receiptAt : let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
      let serialize := fun state : NativeFieldPhase batchFieldFinalize digest =>
        shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
      ∀ attempts raw,
        shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
          some (raw, serialize final) →
        (represents afterField).input = final.buffered.phase.pending.input ++ TranscriptFrame.encode
          ⟨5, final.buffered.phase.label,
            (CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [raw]).run.1⟩) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    field.call_once fieldFn transcript = ok (work.state.values, afterField) ∧
      ∀ next,
        (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
          ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
            .sampling work.geometry work.binding (.finished work.state next) →
          represents afterField = next := by
  intro world
  obtain ⟨fieldParent, prelude, words, _, profile, attempts, raw, reads, receipt⟩ :=
    production_prepared_batch_field_state ctx work digest prepared sampler fits
      pEq mask width start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits sampled
  refine ⟨words.symm ▸ returned, ?_⟩
  intro next evaluated
  have sameParent := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (prelude.symm.trans evaluated)).2.2).2
  have inputEq : (represents afterField).input = fieldParent.input :=
    (receiptAt attempts raw reads).trans receipt.symm
  have profileEq : (represents afterField).profile = fieldParent.profile := profileAt.trans profile.symm
  have parentEq : represents afterField = fieldParent :=
    congrArg₂ NativeTranscript.Transcript.mk inputEq profileEq
  exact parentEq.trans sameParent

/-- In the deployment world, the native sampler supplies the prepared batch's
random words and the exact field receipt consumed by the column request. -/
theorem production_prepared_batch_field_return
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
        .prepared work)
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
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    let serialize := fun state : NativeFieldPhase batchFieldFinalize digest =>
      shake256NativeLayout state.reader (shake256NativeCapacityBytes state.reader) padding
    ∃ fieldParent prefixLog key reply,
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
      work.state.phase = final.buffered.phase ∧
      work.random.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)) =
        values.map (fun word => (⟨BitVec.ofNat 64 word.val⟩ : Std.U64)) ∧
      ∃ attempts raw,
        shake256NativeMemoryReads (List.replicate attempts sampler.bytes.val) (serialize start) =
          some (raw, serialize final) ∧
        fieldParent.input = final.buffered.phase.pending.input ++ TranscriptFrame.encode
          ⟨5, final.buffered.phase.label,
            (CanonicalTranscriptSampler.rustFieldReceipt world start.buffered.phase.consumed [raw]).run.1⟩ := by
  intro world serialize
  obtain ⟨fieldParent, prelude, words, phase, _, attempts, raw, reads, receipt⟩ :=
    production_prepared_batch_field_state ctx work digest prepared sampler fits
      pEq mask width start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits sampled
  obtain ⟨prefixLog, key, reply, history, indicesAt, _, _, _, _, loggedParent, loggedField, keyAt⟩ :=
    prepared_batch_index_reply_worklist ctx world _ prepared
  have parentAt := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (loggedField.symm.trans prelude)).2.2).2
  rw [parentAt] at keyAt
  refine ⟨fieldParent, prefixLog, key, reply, prelude, history, keyAt, indicesAt,
    phase, ?_, attempts, raw, reads, receipt⟩
  change (work.state.values.map NativePrimeRequest.goldWord).map _ = _
  simp only [words, List.map_map]
  rfl

end HasteBootsExtractedStatement
