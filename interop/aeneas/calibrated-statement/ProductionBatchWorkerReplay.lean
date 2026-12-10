namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots OracleSpec OracleComp

/-- Replay the recorded Rayon flows using the SHA-512 callbacks whose operands
come from the selected worklist, the live columns, and the encoded rows. -/
theorem replayCapturedRayon_batch_worklist_sha512_flows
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
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze) work events = true)
    (exhausted : checkCompletedBatchAuthentication
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
      work events drive = true)
    (indices : alloc.vec.Vec Std.Usize)
    (columns : Slice (Slice Std.U64 × Slice NativeRootMessage.Digest))
    (indicesAt : indices.val.map UScalar.val = work.jobs.map NativeGoldColumnWorker.Job.index)
    (columnsAt : columns.val.map (fun col => (col.1.val.map wireWord, col.2.val)) =
      ctx.opening.columns.val.map (fun col => (col.values.val, col.path.val)))
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (offsets : List (Nat × Nat)) (offsetsChecked : checkCapturedRayonOperands drive offsets = true)
    (callbacksChecked : checkCapturedRayonCallbacks drive
      (preparedBatchSha512Callbacks hasAvx2 work
        (preparedBatchColumnReadOfWorklist ctx
          (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
          work prepared indices columns indicesAt columnsAt)
        random test structured evaluations fits width rows stride block
        widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy) = true)
    (extra : Nat) (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (widthClaim cols : Std.Usize)
    (w : widthClaim.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length)
    (claimsTotal : ∃ accepted,
      batchClaimLoop (preparedBatchComparison target ctx work c widthClaim cols)
        (List.finRange work.binding.queries.val.length) = ok accepted) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) before.memory) world).run
    ∃ returned, batchNativeFinish result (preparedBatchComparison target ctx work c widthClaim cols)
      "incorrect batch opening value" nativeCount = ok returned ∧
      (returned = .Ok () ↔ (NativeGoldNttRelationOpenings.advance before call execution.1).isSome = true) ∧
      execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
        events.map Prod.snd := by
  apply replayCapturedRayon_batch_sha512_flows target hasAvx2 partition complete squeeze
    ctx work prepared workers capture result flag drive checked tables message blockSize blowup
    constructed events authenticated exhausted copy _ extra before call pending
    c widthClaim cols w right nativeCount countAt claimsTotal
  intro slot flow completed
  obtain ⟨columnOffset, indexOffset, _, paired⟩ :=
    checkCapturedRayonOperands_sound drive offsets offsetsChecked slot.val flow completed
  have returns := (checkCapturedRayonCallbacks_iff workers work.jobs.length capture result flag drive
    checked _).mp callbacksChecked
  let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
  let read := preparedBatchColumnReadOfWorklist ctx world work prepared indices columns indicesAt columnsAt slot
  let operands := preparedBatchOperandsOfEncoded work slot random test read.values structured
    evaluations fits width rows stride read.index block widthAt rowsAt strideAt read.indexAt
    blockAt randomAt testAt read.valuesAt structuredAt evaluationsAt
  exact ⟨columnOffset, indexOffset, paired, operands, read.path, read.pathAt,
    returns slot flow completed⟩

end HasteBootsExtractedStatement
