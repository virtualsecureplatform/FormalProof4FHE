namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

open OracleSpec OracleComp NativeGoldNttRelationOpenings in
/-- A finished Rayon reduction supplies the worker result passed to the
actual claim loop, using the group slice retained from batch preparation. -/
theorem ntt_matrix_claim_loop_of_rayon {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (before : Progress M) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (numVars left : Std.Usize) (copy : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (copyStep : core.marker.Copy Unit)
    (numAt : numVars.val = call.source.parameters.numVariables.val)
    (leftAt : left.val = call.source.parameters.leftVariables.val)
    (widthAt : width.val = call.source.parameters.width.val)
    (colsAt : cols.val = 2 ^ (call.source.parameters.numVariables.val - call.source.parameters.leftVariables.val))
    (groups : Slice Std.Usize) :
    let batch := call.context ctx.tables ctx.fieldFuel before.parent
    ∀ (work : NativeGoldBatchPcsProgram.Prepared),
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared work →
      ∀ (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length),
        (OracleProgram.run (CausalHashWorkerPool.program (choose work) ctx.workerFuel
          (NativeGoldBatchPcsProgram.workers work) before.memory) world).run.1 = pool →
        ∀ (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String),
          RayonRun (List.finRange work.jobs.length) flag drive →
          drive.finished flag →
          (∀ slot flow, (slot, flow) ∈ drive.completed →
            (flow = .Continue () ↔ pool.workers slot = pure true)) →
          groups.val.map UScalar.val = (BatchGrouping.compute
            (NativeGoldQueryGroups.keys batch.parameters.leftVariables.val work.binding.queries)).2 →
          ∃ returned, (do
              let workers ← drive.reduction.returned
              statement.batch_finish_claims
                (batchClaimOperandsCallback (productionMatrixSelectedClaim copy copyStep numVars left width))
                workers queries (alloc.vec.Vec.deref opening.evaluations) values groups ()) = ok returned ∧
            (returned = .Ok () ↔ (nttOpeningStep ctx choose world before call).isSome = true) := by
  intro batch work prepared pool poolRan flag drive run done refines groupsAt
  obtain ⟨workers, returned, workerVerdict⟩ :=
    rayon_batch_worker_return_exact drive pool.workers flag run done refines
  obtain ⟨queriesBound, responsesAt, valuesBound⟩ :=
    ntt_prepared_batch_arrays_exact target ctx world before call queries values opening queriesAt valuesAt openingAt
      work prepared
  have live := prepared_matrix_finish_claims_exact target batch world work prepared queries
    (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound groups groupsAt
    numVars left width numAt leftAt widthAt copy copyStep cols colsAt workers
  have grouped := prepared_grouped_matrix_finish_exact target batch world work prepared queries
    (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound
    numVars left width numAt leftAt widthAt copy copyStep cols colsAt workers
  obtain ⟨result, finished, verdict⟩ := ntt_grouped_matrix_finish_step_exact target ctx world choose before call
    queries values opening queriesAt valuesAt openingAt numVars left copy width cols copyStep
    numAt leftAt widthAt colsAt workers work prepared pool poolRan workerVerdict
  exact ⟨result, by rw [returned, bind_tc_ok, live.trans (grouped.symm.trans finished)], verdict⟩

open OracleSpec OracleComp NativeGoldNttRelationOpenings in
/-- Derive the matrix-backed NTT verdict from a checked Rayon bridge trace
and the interleaved worker observations consumed by the causal scheduler. -/
theorem ntt_matrix_claim_loop_of_recorded_rayon
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (before : Progress RecordedOpeningSchedules) (call : Call)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = call.query.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = call.value.val)
    (openingAt : wireBatchOpeningModel target opening = call.opening)
    (numVars left : Std.Usize) (copy : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (copyStep : core.marker.Copy Unit)
    (numAt : numVars.val = call.source.parameters.numVariables.val)
    (leftAt : left.val = call.source.parameters.leftVariables.val)
    (widthAt : width.val = call.source.parameters.width.val)
    (colsAt : cols.val = 2 ^ (call.source.parameters.numVariables.val - call.source.parameters.leftVariables.val))
    (groups : Slice Std.Usize) :
    let batch := call.context ctx.tables ctx.fieldFuel before.parent
    ∀ (work : NativeGoldBatchPcsProgram.Prepared),
      (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared work →
      ∀ (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String)
        (minimum maximum len threads : Std.Usize)
        (bridge : List (List Bool × RayonBridgeEvent (Fin work.jobs.length) String)),
        replayRayonBridgeEvents (List.finRange work.jobs.length) minimum maximum len threads bridge =
          some (flag, drive) →
        ∀ (events : List (Fin work.jobs.length × NativeTranscript.Observation))
          (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation),
          (∀ slot, (OracleProgram.run
            (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
              (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot)) →
          (∀ slot flow, (slot, flow) ∈ drive.completed →
            remaining slot = [] ∧ (flow = .Continue () ↔ value slot = true)) →
          events.length ≤ ctx.workerFuel →
          before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val) →
          groups.val.map UScalar.val = (BatchGrouping.compute
            (NativeGoldQueryGroups.keys batch.parameters.leftVariables.val work.binding.queries)).2 →
          ∃ returned, (do
              let workers ← drive.reduction.returned
              statement.batch_finish_claims
                (batchClaimOperandsCallback (productionMatrixSelectedClaim copy copyStep numVars left width))
                workers queries (alloc.vec.Vec.deref opening.evaluations) values groups ()) = ok returned ∧
            (returned = .Ok () ↔ (nttOpeningStep ctx recordedBatchOpeningScheduler world before call).isSome = true) := by
  intro batch work prepared flag drive minimum maximum len threads bridge checked events value remaining
    observed callbacks enough pending groupsAt
  obtain ⟨run, done⟩ := replayRayonBridgeEvents_sound (List.finRange work.jobs.length)
    minimum maximum len threads bridge flag drive checked
  obtain ⟨final, trace, residual⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldBatchPcsProgram.workers work) events value remaining observed
  have queued : before.memory (recordedBatchOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  have replay := recorded_opening_schedule_exact world (recordedBatchOpeningScheduleKey work) trace
    (ctx.workerFuel - events.length) before.memory queued
  rw [List.length_map, Nat.sub_add_cancel enough] at replay
  let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
      RecordedOpeningSchedules work.jobs.length :=
    ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
  have poolRan : (OracleProgram.run (CausalHashWorkerPool.program (recordedBatchOpeningScheduler work)
      ctx.workerFuel (NativeGoldBatchPcsProgram.workers work) before.memory) world).run.1 = pool :=
    congrArg Prod.fst replay
  have refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true) := by
    intro slot flow member
    obtain ⟨exhausted, agrees⟩ := callbacks slot flow member
    have localResult := residual slot
    rw [exhausted] at localResult
    change _ ↔ final slot = pure true
    rw [recorded_worker_finished (final slot) world (value slot) localResult, agrees]
    cases value slot <;> simp
  exact ntt_matrix_claim_loop_of_rayon target ctx world recordedBatchOpeningScheduler before call
    queries values opening queriesAt valuesAt openingAt numVars left copy width cols copyStep
    numAt leftAt widthAt colsAt groups work prepared pool poolRan flag drive run done refines groupsAt

end HasteBootsExtractedStatement
