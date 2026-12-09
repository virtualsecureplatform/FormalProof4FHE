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

end HasteBootsExtractedStatement
