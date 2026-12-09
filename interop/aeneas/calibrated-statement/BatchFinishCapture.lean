namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Instantiate the extracted finish tail with the prepared-claim callback. -/
theorem extracted_batch_finish_tail_eq {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool)
    (mismatch : E) (nativeCount : Std.Usize) :
    statement.batch_finish_tail (batchNativeClaimCallback compare mismatch) workers () nativeCount =
      batchNativeFinish workers compare mismatch nativeCount := by
  rw [batch_finish_tail_exact]
  cases workers <;> rfl

open FormalProof4FHE.HasteBoots in
/-- The prepared comparison supplies the exact Rust return, including the
original Rayon error or the pinned original-claim mismatch label. -/
theorem prepared_batch_extracted_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : core.result.Result Unit String)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length) :
    statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value") workers () nativeCount =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  rw [extracted_batch_finish_tail_eq, batch_native_finish_return_exact workers
    (preparedBatchComparison target ctx work c width cols) "incorrect batch opening value"
    nativeCount countAt _ (prepared_batch_claim_loop_exact target ctx world work prepared c width cols w right)]
  cases workers <;> simp

open FormalProof4FHE.HasteBoots in
/-- Run the checked worker schedule on the guarded encoder's returned
buffers and pass its exact Rust result into the extracted finish tail. -/
theorem replayCapturedRayon_batch_encoded_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : responses = ok (.Ok (test, evaluations)))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin work.jobs.length →
      Result (statement.rayon_control.Flow String))
    (returns : ∀ job flow, (job, flow) ∈ drive.completed →
      callback test evaluations (Fin.ofNat work.jobs.length job) = ok flow)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    (do
      match ← responses with
      | .Err error => ok (.Err error)
      | .Ok (testRows, valueRows) =>
        let indexed := drive.mapJobs (Fin.ofNat work.jobs.length)
        let workerResult ← indexed.runCallbacks (callback testRows valueRows) >>=
          statement.rayon_control.result_finish
        statement.batch_finish_tail
          (batchNativeClaimCallback (preparedBatchComparison target ctx work copy width cols)
            "incorrect batch opening value") workerResult () nativeCount) =
      ok (match result with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  obtain ⟨_, _, reduced⟩ := replayCapturedRayonDrive_callbacks_returned workers work.jobs.length
    capture result flag drive checked (callback test evaluations) returns
  simp only [encoded, bind_tc_ok, reduced]
  have finished := prepared_batch_extracted_finish_return target ctx world work prepared result
    copy width cols widthAt colsAt nativeCount countAt
  cases result <;> exact finished

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The checked native capture supplies the exact extracted finish return,
the NTT receipt decision, and the modeled ordered observations. -/
theorem replayCapturedRayon_batch_extracted_finish
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze) work events = true)
    (exhausted : checkCompletedBatchAuthentication
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
      work events drive = true)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        ∃ (operands : PreparedBatchVectorOperands work slot) (path : Slice NativeRootMessage.Digest),
          path.val = (work.jobs.get slot).column.path.val ∧
          (do
            let item ← batchNativeSha512Column hasAvx2 work slot operands copy path
            statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow)
    (extra : Nat) (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) before.memory) world).run
    ∃ returned, statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value") result () nativeCount = ok returned ∧
      (returned = .Ok () ↔ (NativeGoldNttRelationOpenings.advance before call execution.1).isSome = true) ∧
      execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
        events.map Prod.snd := by
  dsimp only
  rw [extracted_batch_finish_tail_eq]
  exact replayCapturedRayon_batch_sha512_flows target hasAvx2 partition complete squeeze ctx work prepared
    workers capture result flag drive checked tables message block blowup constructed events authenticated
    exhausted copy callbacks extra before call pending c width cols w right nativeCount countAt
    ⟨_, prepared_batch_claim_loop_exact target ctx _ work prepared c width cols w right⟩

end HasteBootsExtractedStatement
