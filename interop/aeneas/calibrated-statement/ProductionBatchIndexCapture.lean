namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- Finalize the packed SHAKE state after feeding the native response, domain
and request writes in order. The reader starts with an empty cache. -/
def batchIndexReader (parent : NativeTranscript.Transcript)
    (opening : NativeGoldBatchOpening.Opening) (domain count : NativeUsizeMessage.Usize) :
    Result NativeShakeReader :=
  let encode := fun input : InputIndexedOracle.Input =>
    input.map (fun byte => (⟨BitVec.ofFin byte⟩ : Std.U8))
  (fun words => ⟨List.replicate 136 0, 0, words⟩) <$>
    shake256FinalizeChunksPacked (encode parent.input)
      ((compiledBatchIndexWrites opening domain count).map encode)

/-- Reading the response-bound atomic block on the packed SHAKE model
produces the request's ordered draws, distinct worklist and receipt. -/
theorem batch_index_reader_refines (parent : NativeTranscript.Transcript)
    (opening : NativeGoldBatchOpening.Opening) (domain count : NativeUsizeMessage.Usize)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (valid : NativeIndexRequest.check domain count = true) :
    ∃ reader, batchIndexReader parent opening domain count = ok reader ∧
      let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
      let reply := (shake256NativeRead reader (count.val * 8)).1
      let bound := NativeGoldBatchOpening.bindResponses parent opening
      let requested := NativeTranscript.absorb (NativeIndexRequest.prepare bound domain) 2
        NativeGoldBatchColumns.label (TranscriptFrame.littleEndian 8 (count.val * 8))
      let draws := NativeIndexRequest.ordered domain.val count.val reply
      let returned := { requested with input :=
        requested.input ++ (compiledBatchIndexReceipt reply).flatten }
      reply.length = count.val * 8 ∧
        reply = InputIndexedOracle.bytes world requested.input 0 (count.val * 8) ∧
        (OracleProgram.run (NativeIndexRequest.request bound NativeGoldBatchColumns.label domain count) world).run.1 =
          some ⟨draws, NativeIndexRequest.distinct draws, returned⟩ := by
  let key := NativeTranscript.requestInput (NativeIndexRequest.prepare
    (NativeGoldBatchOpening.bindResponses parent opening) domain) NativeGoldBatchColumns.label (count.val * 8)
  have keyAt := compiled_batch_index_writes_exact opening parent domain count
  obtain ⟨reader, finalized, reads⟩ := shake256_native_finalize_prefix_refines key
  refine ⟨reader, ?_, ?_⟩
  · unfold batchIndexReader
    dsimp only
    rw [shake256_finalize_chunks_packed_exact, ← List.map_flatten, ← List.map_append, keyAt]
    exact finalized
  · dsimp only
    rw [compiled_batch_index_receipt_exact, NativeIndexRequest.run_request _ _ _ _ _ valid,
      reads (count.val * 8)]
    refine ⟨List.length_ofFn, ?_⟩
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze
    let requested := NativeTranscript.absorb (NativeIndexRequest.prepare
      (NativeGoldBatchOpening.bindResponses parent opening) domain) 2
      NativeGoldBatchColumns.label (TranscriptFrame.littleEndian 8 (count.val * 8))
    let model := InputIndexedOracle.bytes world key 0 (count.val * 8)
    let reply := List.ofFn (fun index : Fin (count.val * 8) => shake256ReferenceSqueeze key index.val)
    have outputAt : model = reply := by
      change List.ofFn (InputIndexedOracle.block world key 0 (count.val * 8)) = reply
      apply congrArg List.ofFn
      funext index
      unfold InputIndexedOracle.block InputIndexedOracle.shake world
        ConstructedGoldPbsExternalVerifier.concreteHashWorld
      rw [Nat.zero_add]
    refine ⟨outputAt.symm, ?_⟩
    exact congrArg (fun bytes =>
      let draws := NativeIndexRequest.ordered domain.val count.val bytes
      some (NativeIndexRequest.Result.mk draws (NativeIndexRequest.distinct draws)
        (NativeTranscript.absorb requested 3 NativeGoldBatchColumns.label bytes))) outputAt

/-- The extracted Rust decoder consumes the very bytes produced by the
response-bound SHAKE reader, with one eight-byte word per ordered draw. -/
theorem batch_index_reader_decoder_exact (target : System.Platform.numBits = 64)
    (parent : NativeTranscript.Transcript) (opening : NativeGoldBatchOpening.Opening)
    (domain count : NativeUsizeMessage.Usize) (nativeDomain : Std.Usize)
    (domainAt : nativeDomain.val = domain.val)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (valid : NativeIndexRequest.check domain count = true) :
    ∃ (reader : NativeShakeReader) (sample : NativeIndexRequest.Result)
      (chunks : List (Array Std.U8 8#usize)) (draws : List Std.Usize),
      batchIndexReader parent opening domain count = ok reader ∧
      (OracleProgram.run (NativeIndexRequest.request (NativeGoldBatchOpening.bindResponses parent opening)
        NativeGoldBatchColumns.label domain count)
        (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)).run.1 =
          some sample ∧
      chunks.length = count.val ∧
      chunks.flatMap (fun bytes => bytes.val.map wireByte) = (shake256NativeRead reader (count.val * 8)).1 ∧
      chunks.flatMap (fun bytes => bytes.val.map wireByte) =
        InputIndexedOracle.bytes
          (ConstructedGoldPbsExternalVerifier.concreteHashWorld digest shake256ReferenceSqueeze)
          (NativeTranscript.requestInput (NativeIndexRequest.prepare
            (NativeGoldBatchOpening.bindResponses parent opening) domain)
            NativeGoldBatchColumns.label (count.val * 8)) 0 (count.val * 8) ∧
      List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes nativeDomain = ok index)
        chunks draws ∧
      draws.map UScalar.val = sample.draws ∧
      NativeIndexRequest.distinct (draws.map UScalar.val) = sample.indices := by
  obtain ⟨reader, finalized, length, outputAt, sampled⟩ := batch_index_reader_refines parent opening domain count digest valid
  let reply := (shake256NativeRead reader (count.val * 8)).1
  have size : reply.length = 8 * count.val := length.trans (Nat.mul_comm _ _)
  have positive : 0 < nativeDomain.val := by
    rw [domainAt]
    have shape := (Bool.and_eq_true_iff.mp valid).1
    rw [NativeScalarQueryShape.power_eq_laneBits _ shape]
    positivity
  obtain ⟨chunks, draws, serialized, decoded, ordered⟩ :=
    batch_atomic_index_reply_exact target reply count.val size nativeDomain positive
  rw [domainAt] at ordered
  have countAt := congrArg List.length ordered
  rw [List.length_map, NativeIndexRequest.ordered_length] at countAt
  exact ⟨reader, _, chunks, draws, finalized, sampled, decoded.length_eq.trans countAt, serialized,
    serialized.trans outputAt, decoded, ordered, congrArg NativeIndexRequest.distinct ordered⟩

/-- The observed draw callback returns the indices and receipt transcript of
the same prepared batch. The selected words and the receipt use the same reply. -/
theorem production_prepared_batch_column_callback {S D : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) (fieldParent : NativeTranscript.Transcript)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (fieldRun : (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 =
        .sampling work.geometry work.binding (.finished work.state fieldParent))
    (draw : core.ops.function.FnOnce D S (List Nat × S)) (drawFn : D)
    (afterResponses afterIndices : S) (represents : S → NativeTranscript.Transcript)
    (responsesAt : represents afterResponses = NativeGoldBatchOpening.bindResponses fieldParent ctx.opening)
    (selected : alloc.vec.Vec Std.Usize)
    (returned : draw.call_once drawFn afterResponses = ok (selected.val.map UScalar.val, afterIndices)) :
    let domain := NativeGoldBlockCode.description.row.blocks ctx.parameters.code
    let label := NativeGoldBatchColumns.label
    let count := ctx.parameters.queries.val * 8
    let bound := NativeIndexRequest.prepare (represents afterResponses) domain
    let key := NativeTranscript.requestInput bound label count
    let reply := InputIndexedOracle.bytes world key 0 count
    selected.val.map UScalar.val =
      NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val ctx.parameters.queries.val reply) →
    represents afterIndices = NativeTranscript.absorb
      (NativeTranscript.absorb bound 2 label (TranscriptFrame.littleEndian 8 count)) 3 label reply →
    draw.call_once drawFn afterResponses = ok (work.sample.indices, afterIndices) ∧
      represents afterIndices = work.sample.transcript := by
  intro domain label count bound key reply indicesAt transcriptAt
  obtain ⟨parent, prelude, sampleAt⟩ :=
    NativeGoldBatchPcsProgram.prepared_column_receipt ctx world work prepared
  have parentAt := (NativeFieldVector.Status.finished.inj
    (NativeGoldBatchPrelude.Outcome.sampling.inj (prelude.symm.trans fieldRun)).2.2).2
  subst parent
  have receiptAt :
      work.sample = ⟨NativeIndexRequest.ordered domain.val ctx.parameters.queries.val reply,
        NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val ctx.parameters.queries.val reply),
        NativeTranscript.absorb (NativeTranscript.absorb bound 2 label
          (TranscriptFrame.littleEndian 8 count)) 3 label reply⟩ := by
    dsimp only [bound, key, reply]
    rw [responsesAt]
    exact sampleAt
  refine ⟨?_, ?_⟩
  · rw [returned, indicesAt, receiptAt]
  · rw [receiptAt]
    exact transcriptAt

end HasteBootsExtractedStatement
