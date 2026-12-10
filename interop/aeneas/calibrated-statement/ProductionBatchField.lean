namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots HasteBootsSamplerDiagnostic hasteboots_sampler

private def batchFieldFinalize (input : InputIndexedOracle.Input) : Fin 25 → Std.U64 :=
  shake256ReferenceFinalize (input.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))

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
    ∃ fieldParent,
      (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description ctx.parameters
        ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state fieldParent) ∧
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
  have worldAt : shake256CoreWorld batchFieldFinalize shake256KeccakPermute shake256RustRateByte digest =
      world := shake256_ntt_world_eq_deployment digest
  obtain ⟨geometry, binding, state, weights, sample, planRoot, test, evaluations, jobs,
    columns, _, _, _, _, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨fieldParent, prelude, _, _, _⟩ := NativeGoldBatchColumns.columns_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world geometry binding state weights sample columns
  obtain ⟨words, phase, attempts, raw, reads, receipt⟩ :=
    prepared_batch_field_of_native_sampler ctx geometry binding state fieldParent sampler fits
      pEq mask width start final values phaseAt padding paddingSize cacheSize cursorValid receiptFits
      (worldAt.symm ▸ prelude) sampled
  rw [worldAt] at receipt
  refine ⟨fieldParent, prelude, phase, ?_, attempts, raw, reads, receipt⟩
  change (state.values.map NativePrimeRequest.goldWord).map _ = _
  simp only [words, List.map_map]
  rfl

end HasteBootsExtractedStatement
