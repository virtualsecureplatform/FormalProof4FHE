namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots
open HasteBootsSamplerDiagnostic

/-- The native prime sampler configuration shared by the NTT vector draws. -/
structure NativeNttSampler where
  sampler : hasteboots_sampler.CanonicalSampler
  fits : sampler.bytes ≤ 16#usize
  modulus : sampler.p.val = NativeFields.goldilocksModulus
  mask : sampler.mask.val = CanonicalByteSampler.nativeMask NativeFields.goldilocksModulus
  width : sampler.bytes.val = CanonicalByteSampler.byteCount NativeFields.goldilocksModulus

/-- Finalize the framed Goldilocks vector request with a fresh native reader. -/
theorem native_ntt_draw_start_reference
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (request : NativeGoldNttRelationSampling.Request) :
    let phase := NativePrimeRequest.phase NativeFields.goldilocksModulus
      request.before .vector request.label request.count
    let encode := fun bytes : InputIndexedOracle.Input =>
      bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte))
    let finalize := fun bytes => shake256ReferenceFinalize (encode bytes)
    ∃ start : NativeFieldPhase finalize digest, start.buffered.phase = phase ∧
      shake256NativeFinalize (encode phase.pending.input) = .ok start.reader ∧
      start.reader.stored.length = 136 ∧ start.reader.cursor = 0 :=
  native_field_start_reference digest
    (NativePrimeRequest.phase NativeFields.goldilocksModulus
      request.before .vector request.label request.count) rfl

/-- A native vector return and its starting phase for one typed NTT request. -/
structure NativeNttDraw
    (finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64))
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (request : NativeGoldNttRelationSampling.Request) where
  start : NativeFieldPhase finalize digest
  final : NativeFieldPhase finalize digest
  values : alloc.vec.Vec Std.U128
  requestAt : start.buffered.phase =
    NativePrimeRequest.phase NativeFields.goldilocksModulus request.before .vector request.label request.count
  returned : sampleCoefficients config.sampler
    (nativeFieldCallback finalize digest config.sampler.bytes.val ((UScalar.le_equiv _ _).mp config.fits))
    request.count.val start = ok (values.val, final)

def NativeNttDraw.words
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    {config : NativeNttSampler} {request : NativeGoldNttRelationSampling.Request}
    (draw : NativeNttDraw finalize digest config request) : alloc.vec.Vec Std.U64 :=
  ⟨draw.values.val.map (UScalar.cast .U64), by
    rw [List.length_map]
    exact draw.values.property⟩

/-- Lift a completed request from any native reader initialized for its starting phase. -/
theorem native_ntt_draw_of_completed_from
    (target : System.Platform.numBits = 64)
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    (config : NativeNttSampler) (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw)
    (start : NativeFieldPhase finalize digest)
    (startAt : start.buffered.phase = NativePrimeRequest.phase NativeFields.goldilocksModulus
      draw.request.before .vector draw.request.label draw.request.count) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request) world).run.1 =
      .finished draw.state draw.after →
    ∃ native : NativeNttDraw finalize digest config draw.request, native.start = start := by
  intro world finished
  let p := NativeFields.goldilocksModulus
  let request := draw.request
  let parent := NativePrimeRequest.prepare request.before .vector
  let count := request.count.val
  have completed : (OracleProgram.run (NativeFieldVector.request p fuel parent request.label count)
      world).run.1 = .finished draw.state draw.after := by
    simpa only [NativeGoldNttRelationSampling.sample, NativePrimeRequest.request_eq_collector] using finished
  have valid := NativeFieldVector.request_values_valid p fuel parent request.label count world
  have done := NativeFieldVector.request_status p fuel parent request.label count world
  have length := NativeFieldVector.request_finished_length p fuel parent request.label count world
    draw.state draw.after completed
  rw [completed] at valid done
  let encode := fun value => UScalar.mk (ty := .U128) (BitVec.ofNat 128 value)
  let values := draw.state.values.map encode
  have valuesAt : values.map UScalar.val = draw.state.values := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id draw.state.values]
    apply List.map_congr_left
    intro value member
    have bound := valid value member
    have limit : value < 2 ^ 128 := Nat.lt_trans bound (by decide : p < 2 ^ 128)
    change value % 2 ^ 128 = value
    exact Nat.mod_eq_of_lt limit
  let initial := NativeFieldVector.initial start.buffered.phase count
  have stateAt := congrArg NativeFieldVector.stateOf completed
  simp only [NativeFieldVector.run_request, NativeFieldVector.driveExecute,
    NativeFieldVector.finish_state] at stateAt
  have executed : (NativeFieldVector.execute p fuel initial world).1 = draw.state := by
    dsimp only [initial]
    rw [startAt]
    exact stateAt
  have modeled := (diagnostic_coefficients_vector_iff config.sampler world p config.modulus
    config.mask config.width config.fits count start.buffered.phase draw.state.phase values).mpr
    ⟨fuel, by change (NativeFieldVector.execute p fuel initial world).1.remaining = 0; rw [executed]; exact done,
      by change (NativeFieldVector.execute p fuel initial world).1.values = _; rw [executed, valuesAt],
      by change (NativeFieldVector.execute p fuel initial world).1.phase = _; rw [executed]⟩
  have callbackAt (width : Nat) (eq : config.sampler.bytes.val = width) :
      phaseCallback world width (eq ▸ (UScalar.le_equiv _ _).mp config.fits) =
        phaseCallback world config.sampler.bytes.val ((UScalar.le_equiv _ _).mp config.fits) := by
    cases eq
    rfl
  rw [callbackAt _ config.width] at modeled
  obtain ⟨final, _, returned⟩ := native_field_coefficients_lift config.sampler config.fits
    count start draw.state.phase values modeled
  have fits : values.length ≤ Usize.max := by
    have cap := Usize.max_succ_eq_pow
    rw [target] at cap
    have bounded : count < 2 ^ 64 := request.count.isLt
    change (draw.state.values.map encode).length ≤ Usize.max
    rw [List.length_map, length]
    omega
  exact ⟨⟨start, final, ⟨values, fits⟩, startAt, returned⟩, rfl⟩

/-- A completed typed NTT draw supplies the successful native sampler witness. -/
theorem native_ntt_draw_of_completed
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw) :
    let finalize := fun bytes : InputIndexedOracle.Input => shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request) world).run.1 =
      .finished draw.state draw.after →
    Nonempty (NativeNttDraw finalize digest config draw.request) := by
  intro finalize world finished
  obtain ⟨start, startAt, _, _, _⟩ := native_ntt_draw_start_reference digest draw.request
  obtain ⟨native, _⟩ :=
    native_ntt_draw_of_completed_from target config fuel draw start startAt finished
  exact ⟨native⟩

/-- Recover the row draw and every ordered coefficient draw of a prepared NTT relation. -/
theorem sampled_ntt_native_draws
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (ctx : NativeGoldNttRelationProgram.Context)
    (work : NativeGoldNttRelationSampling.Prepared) :
    let finalize := fun bytes : InputIndexedOracle.Input => shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
    Nonempty (NativeNttDraw finalize digest config work.rows.request ×
      (∀ entry : {entry // entry ∈ work.compression.entries},
        NativeNttDraw finalize digest config entry.val.1.request)) := by
  intro finalize world sampled
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have initialized := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  obtain ⟨row⟩ := native_ntt_draw_of_completed target digest config ctx.fieldFuel work.rows origin.2.2.1
  exact ⟨row, fun entry => Classical.choice
    (native_ntt_draw_of_completed target digest config ctx.fieldFuel entry.val.1
      (initialized.2.1 entry.val entry.property).1)⟩

theorem native_ntt_draw_words_exact
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    {config : NativeNttSampler} (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw)
    (native : NativeNttDraw finalize digest config draw.request)
    (finished : (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request)
      (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)).run.1 =
        .finished draw.state draw.after) :
    native.words.val.map wireWord = draw.values := by
  have checked := native_field_coefficients_finished_request config.sampler config.fits
    NativeFields.goldilocksModulus config.modulus config.mask config.width fuel
    draw.request.before .vector draw.request.label draw.request.count native.start native.final
    native.values.val draw.state draw.after native.requestAt native.returned finished
  exact checked.2.2

/-- The completed request appends the receipt for the native reader's consumed prefix. -/
theorem native_ntt_draw_finished_transcript
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    {config : NativeNttSampler} (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw)
    (native : NativeNttDraw finalize digest config draw.request) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request) world).run.1 =
      .finished draw.state draw.after →
    (NativeTranscript.finishField world native.final.buffered.phase).run.1 = draw.after := by
  intro world finished
  have checked := native_field_coefficients_finished_request config.sampler config.fits
    NativeFields.goldilocksModulus config.modulus config.mask config.width fuel
    draw.request.before .vector draw.request.label draw.request.count native.start native.final
    native.values.val draw.state draw.after native.requestAt native.returned finished
  rw [checked.2.1]
  simp only [NativeGoldNttRelationSampling.sample, NativePrimeRequest.request_eq_collector,
    NativeFieldVector.run_request, NativeFieldVector.driveExecute] at finished
  let initial := NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus
    draw.request.before .vector draw.request.label draw.request.count) draw.request.count.val
  change (NativeFieldVector.finishExecute world
    (NativeFieldVector.execute NativeFields.goldilocksModulus fuel initial world).1).1 =
    .finished draw.state draw.after at finished
  generalize (NativeFieldVector.execute NativeFields.goldilocksModulus fuel initial world).1 =
    state at finished
  by_cases complete : state.remaining = 0
  · have equal := NativeFieldVector.Status.finished.inj (by
      simpa only [NativeFieldVector.finishExecute, ite_eq_left complete] using finished)
    rw [← equal.1]
    exact equal.2
  · simp only [NativeFieldVector.finishExecute, ite_eq_right complete] at finished
    cases finished

/-- Replay the native reader's byte loads and append their receipt to the pending frame. -/
theorem native_ntt_draw_receipt_replay
    {finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64)}
    {digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte}
    {config : NativeNttSampler} (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw)
    (native : NativeNttDraw finalize digest config draw.request)
    (padding : InputIndexedOracle.Input) (paddingSize : padding.length = 7)
    (cacheSize : native.start.reader.stored.length = 136)
    (cursorValid : native.start.reader.cursor < 136)
    (receiptFits : native.final.buffered.phase.consumed.length < 2 ^ 128) :
    let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
    let serialize := fun phase : NativeFieldPhase finalize digest =>
      shake256NativeLayout phase.reader (shake256NativeCapacityBytes phase.reader) padding
    (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request) world).run.1 =
      .finished draw.state draw.after →
    ∃ attempts bytes,
      shake256NativeMemoryReads (List.replicate attempts config.sampler.bytes.val)
        (serialize native.start) = some (bytes, serialize native.final) ∧
      NativeTranscript.absorb native.final.buffered.phase.pending 5 native.final.buffered.phase.label
        (CanonicalTranscriptSampler.rustFieldReceipt world
          native.start.buffered.phase.consumed [bytes]).run.1 = draw.after := by
  intro world serialize finished
  obtain ⟨attempts, bytes, reads, receipt⟩ :=
    native_field_coefficients_memory_receipt config.sampler config.fits draw.request.count.val
      native.start native.final native.values.val padding paddingSize cacheSize cursorValid
      receiptFits native.returned
  refine ⟨attempts, bytes, reads, ?_⟩
  rw [receipt]
  exact native_ntt_draw_finished_transcript fuel draw native finished

/-- The compression loop starts every draw from the preceding transcript. -/
inductive NttCompressionChain (shape : NativeGoldNttRelationWire.Shape) :
    NativeTranscript.Transcript →
    List (NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair) →
    NativeTranscript.Transcript → Prop where
  | done (parent) : NttCompressionChain shape parent [] parent
  | next {parent entry rest final}
      (request : entry.1.request = NativeGoldNttRelationSampling.compressionRequest shape parent)
      (tail : NttCompressionChain shape entry.1.after rest final) :
      NttCompressionChain shape parent (entry :: rest) final

private theorem ntt_compression_trace_chain
    {shape : NativeGoldNttRelationWire.Shape} {fuel count : Nat}
    {world : InputIndexedOracle.World} {before : NativeGoldNttRelationSampling.Compression}
    {result : NativeGoldNttRelationSampling.Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldNttRelationSampling.Trace shape fuel world count before result log)
    (after : NativeGoldNttRelationSampling.Compression) (done : result = .done after) :
    ∃ entries, after.entries = before.entries ++ entries ∧
      NttCompressionChain shape before.parent entries after.parent := by
  induction trace with
  | done progress =>
      cases done
      exact ⟨[], (List.append_nil _).symm, .done _⟩
  | stopped remaining progress status log executed result stopped =>
      cases computed : NativeGoldNttRelationSampling.step progress
        (NativeGoldNttRelationSampling.compressionRequest shape progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
      obtain ⟨state, parent, pair, _, _, nextAt⟩ :=
        NativeGoldNttRelationSampling.step_spec progress next _ status advanced
      obtain ⟨entries, entriesAt, chain⟩ := ih done
      subst next
      let entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair :=
        (⟨NativeGoldNttRelationSampling.compressionRequest shape progress.parent, state, parent⟩, pair)
      refine ⟨entry :: entries, ?_, .next rfl chain⟩
      exact entriesAt.trans (List.append_assoc _ _ _)

/-- Bind the first coefficient draw to the folded rows and preserve the
coefficient draw order through the final compression transcript. -/
theorem sampled_ntt_compression_chain
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 =
      .prepared work) :
    NttCompressionChain ctx.shape (NativeGoldNttRelationWire.folded work.rows.after ctx.proof)
      work.compression.entries work.compression.parent := by
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  let start : NativeGoldNttRelationSampling.Compression :=
    ⟨NativeGoldNttRelationWire.folded work.rows.after ctx.proof, []⟩
  have trace := NativeGoldNttRelationSampling.compress_trace ctx.shape ctx.fieldFuel
    (NativeGoldNttRelationWire.coefficientVariables ctx.shape) start world
  obtain ⟨entries, entriesAt, chain⟩ :=
    ntt_compression_trace_chain trace work.compression origin.2.2.2.2.2.1
  change work.compression.entries = entries at entriesAt
  rw [entriesAt]
  exact chain

/-- Supply the row challenge and the ordered compression challenges from the
completed native sampler returns to the extracted opening-input collectors. -/
theorem sampled_ntt_from_native_draws_exact
    (target : System.Platform.numBits = 64)
    (finalize : InputIndexedOracle.Input → (Fin 25 → Std.U64))
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx)
      (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)).run.1 = .prepared work)
    (rowDraw : NativeNttDraw finalize digest config work.rows.request)
    (compressionDraw : ∀ entry : {entry // entry ∈ work.compression.entries},
      NativeNttDraw finalize digest config entry.val.1.request)
    (copy : core.marker.Copy Std.U64) (numVars width chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    ∃ challenges nativeCompression points queries coefficients evaluations,
      challenges.val = work.compression.entries.attach.map (fun entry => (compressionDraw entry).words) ∧
      statement.ntt_collect_rows (nttCompressionFromChallenge copy width) challenges () =
        ok (.Ok nativeCompression) ∧
      nttRawPointBuffer width chunk (alloc.vec.Vec.deref rowDraw.words) = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref nativeCompression
       let build := nttPackedClaimCallback copy numVars width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  let world := shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have initialized := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape ctx.coefficients
    ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have count : work.compression.entries.length = numVars.val := initialized.1.trans numVarsAt.symm
  let challenges : Slice (alloc.vec.Vec Std.U64) :=
    ⟨work.compression.entries.attach.map (fun entry => (compressionDraw entry).words), by
      rw [List.length_map, List.length_attach, count]
      scalar_tac⟩
  have challengesAt : challenges.val.map (fun row => row.val.map wireWord) =
      work.compression.entries.map (fun entry => entry.1.values) := by
    change (work.compression.entries.attach.map (fun entry => (compressionDraw entry).words)).map
      (fun row => row.val.map wireWord) = _
    rw [List.map_map]
    calc
      _ = work.compression.entries.attach.map (fun entry => entry.val.1.values) := by
        apply List.map_congr_left
        intro entry _
        exact native_ntt_draw_words_exact ctx.fieldFuel entry.val.1 (compressionDraw entry)
          (initialized.2.1 entry.val entry.property).1
      _ = _ := by
        change work.compression.entries.attach.map
          ((fun entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair =>
            entry.1.values) ∘ Subtype.val) = _
        rw [← List.map_map, List.attach_map_subtype_val]
  have rowAt := native_ntt_draw_words_exact ctx.fieldFuel work.rows rowDraw origin.2.2.1
  obtain ⟨compression, points, queries, coefficients, evaluations, compressed, built, opened,
    queryAt, coefficientAt, evaluationAt⟩ :=
    sampled_ntt_from_raw_challenges_exact target ctx world work sampled copy numVars width chunk
      widthAt numVarsAt chunkAt positive fits (alloc.vec.Vec.deref rowDraw.words) rowAt challenges challengesAt
      coefficientRows evaluationRows coefficientRowsAt evaluationRowsAt
  exact ⟨challenges, compression, points, queries, coefficients, evaluations, rfl, compressed,
    built, opened, queryAt, coefficientAt, evaluationAt⟩

/-- Interpret the native folded rows using their raw Goldilocks wire words. -/
def nttLiveFoldedTable (target : System.Platform.numBits = 64)
    (rows : Slice (alloc.vec.Vec Std.U64)) : NativeLookupRequestWire.Table :=
  ⟨rows.val.map (batchLiveRowModel target), by
    rw [List.length_map]
    have bounded := rows.property
    have capacity := Usize.max_succ_eq_pow
    rw [target] at capacity
    omega⟩

/-- The folded-table prefix of a decoded NTT child identifies both native row arrays. -/
theorem ntt_live_folded_tables_of_decoded_prefix
    (target : System.Platform.numBits = 64)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (proof : NativeGoldNttRelationWire.Proof) (tail rest : InputIndexedOracle.Input)
    (decoded : NativeGoldNttRelationWire.proofCodec.read
      (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++ tail)) =
      some (proof, rest)) :
    coefficientRows.val.map (batchLiveRowModel target) = proof.coefficients.val ∧
      evaluationRows.val.map (batchLiveRowModel target) = proof.evaluations.val := by
  simp only [NativeGoldNttRelationWire.proofCodec, NativePrefixCodec.transport, NativePrefixCodec.product,
    NativePrefixCodec.Codec.read_encode, Option.bind_some] at decoded
  cases opening : (NativeGoldBatchOpening.codec.read tail) with
  | none => simp [opening] at decoded
  | some first =>
      cases second : NativeGoldBatchOpening.codec.read first.2 with
      | none => simp [opening, second] at decoded
      | some last =>
          simp only [opening, second, Option.bind_some, Option.map_some] at decoded
          have same := congrArg Prod.fst (Option.some.inj decoded)
          exact ⟨congrArg (fun value => value.coefficients.val) same,
            congrArg (fun value => value.evaluations.val) same⟩

/-- Construct the native Goldilocks sampler and recover the exact opening buffers
from a prepared NTT relation. -/
theorem prepared_ntt_from_constructed_sampler_exact
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (copy : core.marker.Copy Std.U64) (numVars width chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (tail rest : InputIndexedOracle.Input)
    (decoded : NativeGoldNttRelationWire.proofCodec.read
      (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++ tail)) =
      some (ctx.proof, rest)) :
    let finalize := fun bytes : InputIndexedOracle.Input => shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx)
      (shake256CoreWorld finalize shake256KeccakPermute shake256RustRateByte digest)).run.1 = .prepared work →
    ∃ (config : NativeNttSampler)
      (rowDraw : NativeNttDraw finalize digest config work.rows.request)
      (compressionDraw : ∀ entry : {entry // entry ∈ work.compression.entries},
        NativeNttDraw finalize digest config entry.val.1.request),
    ∃ challenges nativeCompression points queries coefficients evaluations,
      hasteboots_sampler.CanonicalSampler.new 18446744069414584321#u128 = .ok config.sampler ∧
      challenges.val = work.compression.entries.attach.map (fun entry => (compressionDraw entry).words) ∧
      statement.ntt_collect_rows (nttCompressionFromChallenge copy width) challenges () =
        ok (.Ok nativeCompression) ∧
      nttRawPointBuffer width chunk (alloc.vec.Vec.deref rowDraw.words) = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref nativeCompression
       let build := nttPackedClaimCallback copy numVars width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  intro finalize sampled
  obtain ⟨coefficientRowsAt, evaluationRowsAt⟩ :=
    ntt_live_folded_tables_of_decoded_prefix target coefficientRows evaluationRows ctx.proof tail rest decoded
  obtain ⟨sampler, constructed, modulus, mask, widthAtSampler, samplerFits⟩ :=
    goldilocks_sampler_configuration
  let config : NativeNttSampler := ⟨sampler, samplerFits, modulus, mask, widthAtSampler⟩
  obtain ⟨row, compression⟩ := sampled_ntt_native_draws target digest config ctx work sampled
  obtain ⟨challenges, nativeCompression, points, queries, coefficients, evaluations, facts⟩ :=
    sampled_ntt_from_native_draws_exact target finalize digest config ctx work sampled row compression
      copy numVars width chunk widthAt numVarsAt chunkAt positive fits coefficientRows evaluationRows
      coefficientRowsAt evaluationRowsAt
  exact ⟨config, row, compression, challenges, nativeCompression, points, queries, coefficients,
    evaluations, constructed, facts⟩

end HasteBootsExtractedStatement
