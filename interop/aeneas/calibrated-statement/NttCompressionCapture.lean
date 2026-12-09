namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Translate each sampled vector to the compression matrix pair in the same callback. -/
def nttCompressionDrawCallback {F : Type}
    (sample : core.ops.function.FnMut F Unit (core.result.Result (alloc.vec.Vec Std.U64) String))
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) :
    core.ops.function.FnMut F Unit (core.result.Result (statement.GroupPair Std.U64) String) :=
  let build := fun state => do
    let (result, updated) ← sample.call_mut state ()
    match result with
    | .Err error => ok (.Err error, updated)
    | .Ok words =>
        let (pair, _) ← (nttCompressionFromChallenge copy width).call_mut () words
        ok (pair, updated)
  { FnOnceInst := ⟨fun state _ => Prod.fst <$> build state⟩
    call_mut := fun state _ => build state }

/-- Successful native sample calls that advance the modeled transcript produce exactly
the matrix pairs from the prepared NTT relation in the extracted compression loop. -/
theorem sampled_ntt_compression_loop_exact {F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (width count : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (countAt : count.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (sample : core.ops.function.FnMut F Unit (core.result.Result (alloc.vec.Vec Std.U64) String))
    (transcript : F → NativeTranscript.Transcript) (start : F)
    (startAt : transcript start = NativeGoldNttRelationWire.folded work.rows.after ctx.proof)
    (sampleAt : ∀ entry ∈ work.compression.entries, ∀ state,
      transcript state = entry.1.request.before →
      ∃ words updated, sample.call_mut state () = ok (.Ok words, updated) ∧
        words.val.map wireWord = entry.1.values ∧ transcript updated = entry.1.after) :
    ∃ returned, statement.ntt_collect_compression (nttCompressionDrawCallback sample copy width) count start =
      ok (.Ok returned) ∧
      returned.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
        work.compression.pairs := by
  let draw := nttCompressionDrawCallback sample copy width
  let model := fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)
  have traverse {parent entries final} (chain : NttCompressionChain ctx.shape parent entries final) :
      ∀ state, transcript state = parent →
        (∀ entry ∈ entries, entry ∈ work.compression.entries) →
        ∃ pairs ending, NttCompressionCalls draw state pairs ending ∧ transcript ending = final ∧
          pairs.map model = entries.map Prod.snd := by
    induction chain with
    | done parent =>
        intro state stateAt _
        exact ⟨[], state, .done _, stateAt, rfl⟩
    | @next parent entry rest final request tail ih =>
        intro state stateAt member
        have included := member entry List.mem_cons_self
        have beforeAt : transcript state = entry.1.request.before := by rw [stateAt, request]; rfl
        obtain ⟨words, updated, called, wordsAt, updatedAt⟩ := sampleAt entry included state beforeAt
        obtain ⟨length, computed⟩ :=
          sampled_ntt_compression_entry_exact ctx world work sampled width widthAt entry included
        have wordCount := congrArg List.length wordsAt
        rw [List.length_map] at wordCount
        obtain ⟨matrix, built, matrixAt⟩ := ntt_compression_from_challenge_exact target copy width small
          words (length.trans wordCount.symm) entry.2 (by rw [wordsAt]; exact computed)
        obtain ⟨pairs, ending, calls, endingAt, pairsAt⟩ :=
          ih updated updatedAt (fun item inRest => member item (List.mem_cons_of_mem _ inRest))
        have step : draw.call_mut state () = ok (.Ok matrix, updated) := by
          simp only [draw, nttCompressionDrawCallback, called, built, bind_tc_ok]
        exact ⟨matrix :: pairs, ending, .next step calls, endingAt,
          by simp only [List.map_cons, model, matrixAt, pairsAt]⟩
  have chain := sampled_ntt_compression_chain ctx world work sampled
  obtain ⟨pairs, ending, calls, _, pairsAt⟩ := traverse chain start startAt (fun _ member => member)
  have initialized := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have length := congrArg List.length pairsAt
  simp only [List.length_map] at length
  obtain ⟨returned, ran, returnedAt⟩ := ntt_collect_compression_exact draw count start ending pairs calls
    (length.trans (initialized.1.trans countAt.symm))
  exact ⟨returned, ran, by rw [returnedAt]; exact pairsAt⟩

/-- Execute the native SHAKE sampler on the framed vector request and append its receipt. -/
noncomputable def runNativeNttVector
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (request : NativeGoldNttRelationSampling.Request) :
    Result (alloc.vec.Vec Std.U64 × NativeTranscript.Transcript) := do
  let finalize := fun bytes : InputIndexedOracle.Input => HasteBootsSamplerDiagnostic.shake256ReferenceFinalize
    (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
  let start := Classical.choose (native_ntt_draw_start_reference digest request)
  let (values, final) ← HasteBootsSamplerDiagnostic.sampleCoefficients config.sampler
    (HasteBootsSamplerDiagnostic.nativeFieldCallback finalize digest config.sampler.bytes.val
      ((UScalar.le_equiv _ _).mp config.fits)) request.count.val start
  if fits : values.length ≤ Usize.max then
    let words := values.map (UScalar.cast .U64)
    let world := HasteBootsSamplerDiagnostic.shake256CoreWorld finalize
      HasteBootsSamplerDiagnostic.shake256KeccakPermute HasteBootsSamplerDiagnostic.shake256RustRateByte digest
    ok (⟨words, by simpa only [words, List.length_map] using fits⟩,
      (NativeTranscript.finishField world final.buffered.phase).run.1)
  else fail .panic

theorem run_native_ntt_vector_exact
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (fuel : Nat) (draw : NativeGoldNttRelationSampling.Draw) :
    let finalize := fun bytes : InputIndexedOracle.Input => HasteBootsSamplerDiagnostic.shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := HasteBootsSamplerDiagnostic.shake256CoreWorld finalize
      HasteBootsSamplerDiagnostic.shake256KeccakPermute HasteBootsSamplerDiagnostic.shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationSampling.sample fuel draw.request) world).run.1 =
      .finished draw.state draw.after →
    ∃ words, runNativeNttVector digest config draw.request = ok (words, draw.after) ∧
      words.val.map wireWord = draw.values := by
  intro finalize world finished
  let start := Classical.choose (native_ntt_draw_start_reference digest draw.request)
  have startAt := (Classical.choose_spec (native_ntt_draw_start_reference digest draw.request)).1
  obtain ⟨native, readerAt⟩ :=
    native_ntt_draw_of_completed_from target config fuel draw start startAt finished
  have returned := native.returned
  rw [readerAt] at returned
  have receipt := native_ntt_draw_finished_transcript fuel draw native finished
  change (NativeTranscript.finishField world native.final.buffered.phase).run.1 = draw.after at receipt
  refine ⟨native.words, ?_, native_ntt_draw_words_exact fuel draw native finished⟩
  unfold runNativeNttVector
  change (do
    let (values, final) ← HasteBootsSamplerDiagnostic.sampleCoefficients config.sampler
      (HasteBootsSamplerDiagnostic.nativeFieldCallback finalize digest config.sampler.bytes.val
        ((UScalar.le_equiv _ _).mp config.fits)) draw.request.count.val start
    if fits : values.length ≤ Usize.max then
      ok ((⟨values.map (UScalar.cast .U64), by simpa only [List.length_map] using fits⟩ :
        alloc.vec.Vec Std.U64),
        (NativeTranscript.finishField world final.buffered.phase).run.1)
    else fail .panic) = _
  rw [returned]
  simp only [bind_tc_ok, dite_eq_left native.values.property, receipt, NativeNttDraw.words]
  rfl

/-- The classical Goldilocks compression callback uses the current transcript at every draw. -/
noncomputable def nativeNttCompressionSample
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler) (shape : NativeGoldNttRelationWire.Shape) :
    core.ops.function.FnMut NativeTranscript.Transcript Unit
      (core.result.Result (alloc.vec.Vec Std.U64) String) :=
  let sample := fun parent => do
    let (words, after) ← runNativeNttVector digest config
      (NativeGoldNttRelationSampling.compressionRequest shape parent)
    ok (.Ok words, after)
  { FnOnceInst := ⟨fun parent _ => Prod.fst <$> sample parent⟩
    call_mut := fun parent _ => sample parent }

/-- Native SHAKE vector execution supplies every draw of the extracted compression loop. -/
theorem prepared_ntt_native_compression_loop_exact
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (config : NativeNttSampler)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (copy : core.marker.Copy Std.U64) (width count : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (countAt : count.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus) :
    let finalize := fun bytes : InputIndexedOracle.Input => HasteBootsSamplerDiagnostic.shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := HasteBootsSamplerDiagnostic.shake256CoreWorld finalize
      HasteBootsSamplerDiagnostic.shake256KeccakPermute HasteBootsSamplerDiagnostic.shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
    ∃ returned, statement.ntt_collect_compression
      (nttCompressionDrawCallback (nativeNttCompressionSample digest config ctx.shape) copy width)
      count (NativeGoldNttRelationWire.folded work.rows.after ctx.proof) = ok (.Ok returned) ∧
      returned.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
        work.compression.pairs := by
  intro finalize world sampled
  apply sampled_ntt_compression_loop_exact target ctx world work sampled copy width count widthAt countAt small
    (nativeNttCompressionSample digest config ctx.shape) id _ rfl
  intro entry member parent parentAt
  have requests := NativeGoldNttRelationSampling.initialized_requests ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled entry member
  have initialized := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have requestAt : NativeGoldNttRelationSampling.compressionRequest ctx.shape parent = entry.1.request := by
    change parent = entry.1.request.before at parentAt
    change (⟨parent, NativeTranscript.utf8 "packed NTT coefficient compression", ctx.shape.width⟩ :
      NativeGoldNttRelationSampling.Request) =
        ⟨entry.1.request.before, entry.1.request.label, entry.1.request.count⟩
    rw [parentAt, requests.1, requests.2]
  obtain ⟨words, ran, wordsAt⟩ := run_native_ntt_vector_exact target digest config ctx.fieldFuel entry.1
    (initialized.2.1 entry member).1
  exact ⟨words, entry.1.after, by simp only [nativeNttCompressionSample, requestAt, ran, bind_tc_ok],
    wordsAt, rfl⟩

/-- The extracted compression loop and opening collector agree on the same
matrix buffer, with both proof-row arrays identified by the decoded prefix. -/
theorem prepared_ntt_openings_from_compression_loop_exact
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (copy : core.marker.Copy Std.U64) (width count chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (countAt : count.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (tail rest : InputIndexedOracle.Input)
    (decoded : NativeGoldNttRelationWire.proofCodec.read
      (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++ tail)) =
      some (ctx.proof, rest)) :
    let finalize := fun bytes : InputIndexedOracle.Input => HasteBootsSamplerDiagnostic.shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := HasteBootsSamplerDiagnostic.shake256CoreWorld finalize
      HasteBootsSamplerDiagnostic.shake256KeccakPermute HasteBootsSamplerDiagnostic.shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
    ∃ (config : NativeNttSampler), ∃ row matrices points queries coefficients evaluations,
      hasteboots_sampler.CanonicalSampler.new 18446744069414584321#u128 = .ok config.sampler ∧
      runNativeNttVector digest config work.rows.request = ok (row, work.rows.after) ∧
      statement.ntt_collect_compression
        (nttCompressionDrawCallback (nativeNttCompressionSample digest config ctx.shape) copy width)
        count (NativeGoldNttRelationWire.folded work.rows.after ctx.proof) = ok (.Ok matrices) ∧
      nttRawPointBuffer width chunk (alloc.vec.Vec.deref row) = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref matrices
       let build := nttPackedClaimCallback copy count width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  intro finalize world sampled
  obtain ⟨sampler, constructed, modulus, mask, widthAtSampler, samplerFits⟩ :=
    HasteBootsSamplerDiagnostic.goldilocks_sampler_configuration
  let config : NativeNttSampler := ⟨sampler, samplerFits, modulus, mask, widthAtSampler⟩
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  obtain ⟨row, rowRan, rowAt⟩ := run_native_ntt_vector_exact target digest config ctx.fieldFuel work.rows
    origin.2.2.1
  obtain ⟨matrices, compressionRan, matricesAt⟩ := prepared_ntt_native_compression_loop_exact
    target digest config ctx work copy width count widthAt countAt (ntt_compression_weight_count_fits width fits) sampled
  obtain ⟨coefficientRowsAt, evaluationRowsAt⟩ :=
    ntt_live_folded_tables_of_decoded_prefix target coefficientRows evaluationRows ctx.proof tail rest decoded
  obtain ⟨points, queries, coefficients, evaluations, facts⟩ :=
    sampled_ntt_from_row_challenge_exact target ctx world work sampled copy count width chunk widthAt
      countAt chunkAt positive fits (alloc.vec.Vec.deref row) rowAt (alloc.vec.Vec.deref matrices) matricesAt
      coefficientRows evaluationRows coefficientRowsAt evaluationRowsAt
  exact ⟨config, row, matrices, points, queries, coefficients, evaluations, constructed, rowRan,
    compressionRan, facts⟩

/-- Use the entrypoint’s live child match to identify the proof rows and both
openings supplied to the NTT verifier tail. -/
theorem prepared_ntt_opening_tail_from_entry_child {E F M : Type}
    (target : System.Platform.numBits = 64)
    (digest : InputIndexedOracle.Input → Fin 64 → InputIndexedOracle.Byte)
    (ctx : NativeGoldNttRelationProgram.Context) (work : NativeGoldNttRelationSampling.Prepared)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M)
    (copy : core.marker.Copy Std.U64) (width count chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (countAt : count.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (input : Slice Std.U8) (start stop : Std.Usize)
    (child : statement.WireNttProof statement.native_field.Goldilocks
      (statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512))
    (rest : InputIndexedOracle.Input)
    (matched : statement.match_wire_ntt_child input start child = ok (.Ok stop))
    (decoded : NativeGoldNttRelationWire.proofCodec.read ((input.val.drop start.val).map wireByte) = some (ctx.proof, rest))
    (make : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512 →
      alloc.vec.Vec (alloc.vec.Vec (statement.GroupPair Std.U64)) →
      alloc.vec.Vec (alloc.vec.Vec Std.U64) → alloc.vec.Vec (alloc.vec.Vec Std.U64) →
      core.ops.function.FnMut F Std.Usize (core.result.Result Unit E) × F)
    (represents : F → List NativeGoldNttRelationOpenings.Item → NativeGoldNttRelationOpenings.Progress M → Prop) :
    let finalize := fun bytes : InputIndexedOracle.Input => HasteBootsSamplerDiagnostic.shake256ReferenceFinalize
      (bytes.map (fun byte => UScalar.mk (ty := .U8) (BitVec.ofFin byte)))
    let world := HasteBootsSamplerDiagnostic.shake256CoreWorld finalize
      HasteBootsSamplerDiagnostic.shake256KeccakPermute HasteBootsSamplerDiagnostic.shake256RustRateByte digest
    (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work →
    (batchOpeningOfNativeArrays target (alloc.vec.Vec.deref child.coefficient_opening.test)
      (wireBatchEvaluationView child.coefficient_opening) (wireBatchColumnView child.coefficient_opening) =
        ctx.proof.coefficientOpening →
    batchOpeningOfNativeArrays target (alloc.vec.Vec.deref child.evaluation_opening.test)
      (wireBatchEvaluationView child.evaluation_opening) (wireBatchColumnView child.evaluation_opening) =
        ctx.proof.evaluationOpening →
    ∀ queries coefficients evaluations,
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val →
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val →
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val →
      let opening := make child.coefficient_opening child.evaluation_opening queries coefficients evaluations
      NttBatchOpeningCallbackAgreement opening.1 ctx.tables work.obligations.queries ctx.fieldFuel
        choose ctx.workerFuel world represents ∧
      represents opening.2 (NativeGoldNttRelationProgram.items ctx work)
        ⟨work.compression.parent, memory, []⟩) →
    let coefficientRows := alloc.vec.Vec.deref child.coefficients
    let evaluationRows := alloc.vec.Vec.deref child.evaluations
    wireNttChildModel target child = ctx.proof ∧ (input.val.drop stop.val).map wireByte = rest ∧
    ∃ (config : NativeNttSampler), ∃ row matrices points queries coefficients evaluations,
      hasteboots_sampler.CanonicalSampler.new 18446744069414584321#u128 = .ok config.sampler ∧
      runNativeNttVector digest config work.rows.request = ok (row, work.rows.after) ∧
      statement.ntt_collect_compression
        (nttCompressionDrawCallback (nativeNttCompressionSample digest config ctx.shape) copy width)
        count (NativeGoldNttRelationWire.folded work.rows.after ctx.proof) = ok (.Ok matrices) ∧
      nttRawPointBuffer width chunk (alloc.vec.Vec.deref row) = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref matrices
       let build := nttPackedClaimCallback copy count width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (let opening := make child.coefficient_opening child.evaluation_opening queries coefficients evaluations
       statement.ntt_opening_tail opening.1 opening.2 = ok (.Ok ()) ↔
         ∃ after coefficient evaluation,
           (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
             .verification work (.done after) ∧
           after.receipts = [coefficient, evaluation] ∧
           coefficient.call = ⟨0, ctx.coefficients, work.obligations.queries,
             work.obligations.coefficients, ctx.proof.coefficientOpening⟩ ∧
           evaluation.call = ⟨1, ctx.evaluations, work.obligations.queries,
             work.obligations.evaluations, ctx.proof.evaluationOpening⟩ ∧
           coefficient.before = work.compression.parent ∧ coefficient.memory = memory ∧
           evaluation.before = coefficient.after ∧ evaluation.memory = coefficient.completion.pool.memory ∧
           after.parent = evaluation.after ∧ after.memory = evaluation.completion.pool.memory ∧
           (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2 =
             (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++
               ((OracleProgram.run (NativeGoldBatchPcsProgram.program
                 (coefficient.call.context ctx.tables ctx.fieldFuel coefficient.before) choose ctx.workerFuel
                 coefficient.memory) world).run.2 ++
               (OracleProgram.run (NativeGoldBatchPcsProgram.program
                 (evaluation.call.context ctx.tables ctx.fieldFuel evaluation.before) choose ctx.workerFuel
                 evaluation.memory) world).run.2)) := by
  intro finalize world sampled agreement coefficientRows evaluationRows
  have frame := match_wire_ntt_child_frame target input start stop child matched
  change (input.val.drop start.val).map wireByte =
    NativeGoldNttRelationWire.proofCodec.encode (wireNttChildModel target child) ++
      (input.val.drop stop.val).map wireByte at frame
  have matchedProof := decoded
  rw [frame, NativeGoldNttRelationWire.proofCodec.read_encode] at matchedProof
  obtain ⟨proofAt, restAt⟩ := Prod.mk.inj (Option.some.inj matchedProof)
  let tail := NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).coefficientOpening ++
    (NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).evaluationOpening ++ (input.val.drop stop.val).map wireByte)
  have prefixAt : (input.val.drop start.val).map wireByte =
      NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++ tail) := by
    rw [frame]
    change
      (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target coefficientRows) ++
        (NativeLookupRequestWire.tableCodec.encode (nttLiveFoldedTable target evaluationRows) ++
          (NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).coefficientOpening ++
            NativeGoldBatchOpening.codec.encode (wireNttChildModel target child).evaluationOpening))) ++
        (input.val.drop stop.val).map wireByte = _
    simp only [tail, List.append_assoc]
  rw [prefixAt] at decoded
  obtain ⟨config, row, matrices, points, queries, coefficients, evaluations, constructed, rowRan,
    compressionRan, pointsAt, collected, queriesAt, coefficientsAt, evaluationsAt⟩ :=
    prepared_ntt_openings_from_compression_loop_exact target digest ctx work copy width count chunk widthAt
      countAt chunkAt positive fits coefficientRows evaluationRows tail rest decoded sampled
  have coefficientOpeningAt := (wireBatchOpeningModel_arrays target child.coefficient_opening).trans
    (congrArg NativeGoldNttRelationWire.Proof.coefficientOpening proofAt)
  have evaluationOpeningAt := (wireBatchOpeningModel_arrays target child.evaluation_opening).trans
    (congrArg NativeGoldNttRelationWire.Proof.evaluationOpening proofAt)
  obtain ⟨agree, related⟩ := agreement coefficientOpeningAt evaluationOpeningAt
    queries coefficients evaluations queriesAt coefficientsAt evaluationsAt
  refine ⟨proofAt, restAt, config, row, matrices, points, queries, coefficients, evaluations, constructed, rowRan,
    compressionRan, pointsAt, collected, ?_⟩
  have verdict := ntt_opening_tail_program_acceptance _ _ ctx world choose memory work sampled represents agree related
  constructor
  · intro accepted
    obtain ⟨after, completed⟩ := verdict.mp accepted
    have childCompleted : (OracleProgram.run (calibratedNttChild target ctx choose memory) world).run.1 =
        .verification work (.done after) := by
      rw [calibrated_ntt_child_exact]
      exact completed
    obtain ⟨coefficient, evaluation, receiptsAt, _, _, coefficientBefore, coefficientMemory,
      evaluationBefore, evaluationMemory, afterAt, memoryAt⟩ :=
      accepted_ntt_batch_handoff target ctx choose memory world work after childCompleted
    have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work after completed
    have calls := facts.calls
    rw [receiptsAt] at calls
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at calls
    have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries
      ctx.fieldFuel choose ctx.workerFuel 0 (NativeGoldNttRelationProgram.items ctx work)
      ⟨work.compression.parent, memory, []⟩ world
    obtain ⟨added, addedAt, _, openingLog⟩ := completed_batch_receipt_chain trace after facts.origin.opened
    have ordered : added = [coefficient, evaluation] := by
      simpa only [List.nil_append, receiptsAt] using addedAt.symm
    rw [ordered] at openingLog
    refine ⟨after, coefficient, evaluation, completed, receiptsAt, calls.1, calls.2,
      coefficientBefore, coefficientMemory, evaluationBefore, evaluationMemory, afterAt, memoryAt, ?_⟩
    rw [facts.origin.log]
    simpa only [NativeGoldNttRelationProgram.openings, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      congrArg (fun log => (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++ log)
        openingLog
  · rintro ⟨after, _, _, completed, _⟩
    exact verdict.mpr ⟨after, completed⟩

end HasteBootsExtractedStatement
