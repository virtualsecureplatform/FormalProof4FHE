namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots OracleSpec OracleComp

/-- Lift the sampled tail verdict through the Rust driver at the operands
returned by the prefix and sampler. The Rust acceptance carries exactly the
sampled transcript, which represents the transcript committed by the model. -/
theorem production_batch_flow_verdict {S T U P D F M : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (prepare : core.ops.function.FnOnce P S (core.result.Result T String × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U String × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finisher : F)
    (start afterPrepare afterSample : S) (operands : T) (sampled : U)
    (represents : S → NativeTranscript.Transcript)
    (prefixReturn : prepare.call_once preparation start = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, afterSample))
    (transcriptAt : represents afterSample = work.sample.transcript)
    (tailVerdict : finish.call_once finisher sampled = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript)
    (final : S) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (.Ok (), final) ↔
      final = afterSample ∧
        NativeGoldBatchPcsProgram.status ctx work pool = .accepted (represents final) := by
  simp only [batch_verify_flow_exact, prefixReturn, sampleReturn, bind_tc_ok]
  constructor
  · intro accepted
    obtain ⟨result, returned⟩ : ∃ result,
        finish.call_once finisher sampled = ok result ∧
        (result, afterSample) = (.Ok (), final) := by
      cases reached : finish.call_once finisher sampled with
      | fail _ | div => simp [reached] at accepted
      | ok result => exact ⟨result, rfl, by simpa only [reached, bind_tc_ok, Result.ok.injEq] using accepted⟩
    obtain ⟨verdict, rfl⟩ := Prod.mk.inj returned.2
    refine ⟨rfl, ?_⟩
    rw [transcriptAt]
    exact tailVerdict.mp (returned.1.trans (congrArg ok verdict))
  · rintro ⟨rfl, accepted⟩
    rw [transcriptAt] at accepted
    rw [tailVerdict.mpr accepted, bind_tc_ok]

/-- The extracted sampled tail discharges the verdict premise at the exact
operands returned by sampling. The callback equation identifies the Rust
finisher with the extracted encoder, worker reduction and grouped finish. -/
theorem production_batch_flow_with_sampled_tail {S T U P D F M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (drive : RayonDrive (Fin work.jobs.length) String)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true))
    (indices columns : Std.Usize)
    (encode : Unit → Result (Slice Std.U64 × List (Slice Std.U64)))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin work.jobs.length →
      Result (statement.rayon_control.Flow String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : batchResponseAfterCount indices columns encode = ok (.Ok (test, evaluations)))
    (returns : ∀ slot flow, (slot, flow) ∈ drive.completed → callback test evaluations slot = ok flow)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (responsesAt : responses.val.map (batchLiveRowModel target) = ctx.opening.evaluations.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (left : Std.Usize) (leftAt : left.val = ctx.parameters.leftVariables.val)
    (prepare : core.ops.function.FnOnce P S (core.result.Result T String × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U String × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finisher : F)
    (start afterPrepare afterSample : S) (operands : T) (sampled : U)
    (represents : S → NativeTranscript.Transcript)
    (prefixReturn : prepare.call_once preparation start = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, afterSample))
    (transcriptAt : represents afterSample = work.sample.transcript)
    (finishReturn : finish.call_once finisher sampled =
      statement.batch_verify_sampled_tail (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) (BuiltinFnOnce _ _)
        indices columns "incorrect distinct column count" encode
        (fun rows => do
          match ← drive.runCallbacks (callback rows.1 rows.2) with
          | .Continue _ => ok (.Ok ())
          | .Break error => ok (.Err error))
        (batchGroupedClaimFinish queries responses values left copy width cols))
    (final : S) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (.Ok (), final) ↔
      final = afterSample ∧
        NativeGoldBatchPcsProgram.status ctx work pool = .accepted (represents final) := by
  apply production_batch_flow_verdict ctx work pool prepare sample finish preparation sampler finisher
    start afterPrepare afterSample operands sampled represents prefixReturn sampleReturn transcriptAt _ final
  rw [finishReturn]
  exact production_batch_sampled_tail_verdict target ctx world work prepared pool drive flag run
    finished refines indices columns encode callback test evaluations encoded returns copy width cols
    nativeCount widthAt colsAt countAt queries responses values queriesAt responsesAt valuesAt left leftAt

end HasteBootsExtractedStatement
