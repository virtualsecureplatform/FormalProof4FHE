namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots OracleSpec OracleComp

/-- The live Rust tail runs the same guarded encoder, worker reduction and
claim finish used by the prepared batch proof. -/
theorem production_batch_sampled_tail_eq {count : Nat}
    (indices columns : Std.Usize)
    (encode : Unit → Result (Slice Std.U64 × List (Slice Std.U64)))
    (workers : Slice Std.U64 → List (Slice Std.U64) → Result (core.result.Result Unit String))
    (compare : Fin count → Result Bool) (nativeCount : Std.Usize) :
    statement.batch_verify_sampled_tail (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) (BuiltinFnOnce _ _)
      indices columns "incorrect distinct column count" encode (fun rows => workers rows.1 rows.2)
      (fun result => statement.batch_finish_tail
        (batchNativeClaimCallback compare "incorrect batch opening value") result () nativeCount) =
      batchNativeFinishAfterResponses (batchResponseAfterCount indices columns encode)
        workers compare nativeCount := by
  rw [batch_verify_sampled_tail_exact]
  unfold batchNativeFinishAfterResponses batchResponseAfterCount
  rw [batch_column_count_mismatch_exact, bind_tc_ok]
  by_cases mismatch : indices.val ≠ columns.val
  · rw [ite_eq_left mismatch, ite_eq_left (decide_eq_true mismatch), bind_tc_ok]
  · simp only [mismatch, ite_false, decide_false, Bool.false_eq_true, bind_assoc_eq, bind_tc_ok]
    apply congrArg (Bind.bind (encode ()))
    funext rows
    obtain ⟨test, evaluations⟩ := rows
    simp only [BuiltinFnOnce, extracted_batch_finish_tail_eq]

/-- On a checked Rayon capture, the extracted sampled tail returns the exact
grouped claim result, including the worker error when the capture rejects. -/
theorem production_batch_sampled_tail_replay_return
    (threads length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive threads length capture = some (result, flag, drive))
    (worklist : Result (alloc.vec.Vec Std.Usize)) (selected : alloc.vec.Vec Std.Usize)
    (selectedAt : worklist = ok selected) (columns : Std.Usize)
    (encode : Unit → Result (Slice Std.U64 × List (Slice Std.U64)))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin length →
      Result (statement.rayon_control.Flow String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : batchResponseAfterCount selected.len columns encode = ok (.Ok (test, evaluations)))
    (callbacksChecked : checkCapturedRayonCallbacks drive (callback test evaluations) = true)
    (finish : core.result.Result Unit String → Result (core.result.Result Unit String)) :
    (do
      let indices ← worklist
      statement.batch_verify_sampled_tail (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) (BuiltinFnOnce _ _)
        indices.len columns "incorrect distinct column count" encode
        (fun rows => (drive.mapJobs (Fin.ofNat length)).runCallbacks (callback rows.1 rows.2)
          >>= statement.rayon_control.result_finish) finish) = finish result := by
  have sameCount : selected.len.val = columns.val := by
    by_contra mismatch
    unfold batchResponseAfterCount at encoded
    rw [batch_column_count_mismatch_exact, bind_tc_ok,
      ite_eq_left (decide_eq_true mismatch)] at encoded
    cases Result.ok.inj encoded
  have encodedRows : encode () = ok (test, evaluations) := by
    unfold batchResponseAfterCount at encoded
    simp only [batch_column_count_mismatch_exact, sameCount, ne_self_iff_false, decide_false,
      bind_tc_ok, Bool.false_eq_true, ite_false] at encoded
    cases ran : encode () with
    | fail _ | div => simp [ran] at encoded
    | ok rows =>
      rw [ran, bind_tc_ok] at encoded
      exact congrArg ok (core.result.Result.Ok.inj (Result.ok.inj encoded))
  have returned := (replayCapturedRayonDrive_checked_callbacks_returned
    threads length capture result flag drive checked (callback test evaluations) callbacksChecked).2.2
  have countMatches : ¬ selected.len.val ≠ columns.val := fun mismatch => mismatch sameCount
  rw [selectedAt, bind_tc_ok, batch_verify_sampled_tail_exact, ite_eq_right countMatches]
  simp only [BuiltinFnOnce, encodedRows, bind_tc_ok, returned]

/-- With the verified encoder and worker returns, the extracted Rust tail
accepts exactly when the prepared batch accepts. -/
theorem production_batch_sampled_tail_verdict {M : Type} (target : System.Platform.numBits = 64)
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
    (left : Std.Usize) (leftAt : left.val = ctx.parameters.leftVariables.val) :
    statement.batch_verify_sampled_tail (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) (BuiltinFnOnce _ _)
      indices columns "incorrect distinct column count" encode
      (fun rows => do
        match ← drive.runCallbacks (callback rows.1 rows.2) with
        | .Continue _ => ok (.Ok ())
        | .Break error => ok (.Err error))
      (batchGroupedClaimFinish queries responses values left copy width cols) = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript := by
  have finishAt : batchGroupedClaimFinish queries responses values left copy width cols =
      (fun result => statement.batch_finish_tail
        (batchNativeClaimCallback (preparedBatchComparison target ctx work copy width cols)
          "incorrect batch opening value") result () nativeCount) := by
    funext result
    rw [prepared_batch_grouped_claim_finish_return target ctx world work prepared
      queries responses values queriesAt responsesAt valuesAt left leftAt copy width cols widthAt colsAt result,
      prepared_batch_extracted_finish_return target ctx world work prepared result
        copy width cols widthAt colsAt nativeCount countAt]
  rw [finishAt, production_batch_sampled_tail_eq indices columns encode (fun testRows valueRows => do
    match ← drive.runCallbacks (callback testRows valueRows) with
    | .Continue _ => ok (.Ok ())
    | .Break error => ok (.Err error))]
  exact prepared_batch_encoded_suffix_verdict target ctx world work prepared pool drive flag run
    finished refines _ callback test evaluations encoded returns copy width cols nativeCount widthAt colsAt countAt

end HasteBootsExtractedStatement
