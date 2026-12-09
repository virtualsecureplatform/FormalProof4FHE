namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

open FormalProof4FHE.HasteBoots in
/-- A return from the extracted vector-shaped Goldilocks worker establishes the callback
check once its slices are identified with the prepared operands. -/
theorem prepared_batch_callback_of_vector_return {E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth)
    (authError coordinateError : E) (item : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch item = ok flow) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    random.val = words work.random →
    test.val = words work.test →
    values.val = words job.column.values.val →
    ((structured.val.zip responses.val).map fun group => (group.1.val, group.2.val)) =
      work.groups.map (fun group => (words group.1, words group.2)) →
    statement.batch_gold_vector_authenticated_worker auth random test values structured responses width rows stride index block
      authError coordinateError = ok item →
    PreparedBatchCallbackChecks world work job.index job.column flow := by
  dsimp only
  intro randomRead testRead valuesRead groupsRead returned
  let job := work.jobs.get slot
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  obtain ⟨layout, bounded, randomSize, testSize, columnSize, groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message blockSize blowup constructed job (List.get_mem _ _)
  let groups := work.groups.map (fun group => (words group.1, words group.2))
  have nativeGroups : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val := by
    intro group member
    obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
    simpa only [words, List.length_map, widthAt, rowsAt, strideAt] using groupSizes source present
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
  change statement.batch_gold_vector_authenticated_worker auth random test values structured responses width rows stride index block
    authError coordinateError = ok item at returned
  have checked := batch_gold_vector_authenticated_worker_exact work.geometry random test values structured responses groups width rows
    stride index block auth authError coordinateError rowsAt strideAt blockAt layout (indexAt.symm ▸ bounded)
    (by change random.val.length = _; rw [randomRead, widthAt, rowsAt, List.length_map]; exact randomSize)
    (by change test.val.length = _; rw [testRead, widthAt, strideAt, List.length_map]; exact testSize)
    (by change values.val.length = _; rw [valuesRead, rowsAt, blockAt, List.length_map]; exact columnSize)
    nativeGroups groupsRead
  rw [returned, Result.ok.injEq, randomRead, testRead, valuesRead, widthAt, indexAt] at checked
  exact (rayon_callback_result_success item flow branched).trans checked


private theorem batch_vector_zip_map {A B C D : Type}
    (left : List A) (right : List B) (readLeft : A → C) (readRight : B → D) :
    (left.zip right).map (fun pair => (readLeft pair.1, readRight pair.2)) =
      (left.map readLeft).zip (right.map readRight) := by
  induction left generalizing right with
  | nil => rfl
  | cons entry rest ih =>
    cases right with
    | nil => rfl
    | cons other tail => simp only [List.zip_cons_cons, List.map_cons, ih]

open FormalProof4FHE.HasteBoots in
/-- The independently read buffers and dimensions for one prepared job. -/
structure PreparedBatchVectorOperands (work : NativeGoldBatchPcsProgram.Prepared)
    (slot : Fin work.jobs.length) where
  random : Slice Std.U64
  test : Slice Std.U64
  values : Slice Std.U64
  structured : Slice (alloc.vec.Vec Std.U64)
  responses : Slice (alloc.vec.Vec Std.U64)
  width : Std.Usize
  rows : Std.Usize
  stride : Std.Usize
  index : Std.Usize
  block : Std.Usize
  widthAt : width.val = work.width
  rowsAt : rows.val = work.geometry.rows
  strideAt : stride.val = work.geometry.stride
  indexAt : index.val = (work.jobs.get slot).index
  blockAt : block.val = work.geometry.blockWidth
  randomRead : random.val = work.random.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  testRead : test.val = work.test.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  valuesRead : values.val =
    (work.jobs.get slot).column.values.val.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  structuredRead : structured.val.map (fun row => row.val) =
    work.weights.map (fun row => row.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)))
  responsesRead : responses.val.map (fun row => row.val) =
    work.evaluations.map (fun row => row.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)))

open FormalProof4FHE.HasteBoots in
theorem PreparedBatchVectorOperands.groupsRead {work : NativeGoldBatchPcsProgram.Prepared}
    {slot : Fin work.jobs.length} (native : PreparedBatchVectorOperands work slot) :
    ((native.structured.val.zip native.responses.val).map fun group => (group.1.val, group.2.val)) =
      work.groups.map (fun group => (group.1.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)),
        group.2.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64)))) := by
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  rw [batch_vector_zip_map native.structured.val native.responses.val
    (fun row => row.val) (fun row => row.val), native.structuredRead, native.responsesRead]
  exact (batch_vector_zip_map work.weights work.evaluations words words).symm

open FormalProof4FHE.HasteBoots in
/-- The captured vector worker inputs and return for one prepared job. -/
structure PreparedBatchVectorReturn {E : Type} (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) (slot : Fin work.jobs.length)
    (flow : statement.rayon_control.Flow E) extends PreparedBatchVectorOperands work slot where
  authError : E
  coordinateError : E
  item : core.result.Result Unit E
  returned :
    let job := work.jobs.get slot
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    statement.batch_gold_vector_authenticated_worker auth random test values structured responses width rows stride index block
      authError coordinateError = ok item
  branched : statement.rayon_control.result_branch item = ok flow

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Use the extracted vector callback returns to establish the batch verdict
and interleaved hash history of the checked Rayon capture. -/
theorem replayCapturedRayon_batch_vector_returns {E : Type} [BEq E]
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent E))
    (result : core.result.Result Unit E) (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      remaining slot = [] ∧
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        Nonempty (PreparedBatchVectorReturn world work slot flow))
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  refine replayCapturedRayon_batch_extracted_callbacks target ctx world work prepared workers capture result
    flag drive checked tables message block blowup constructed events value remaining observed
    ?_ extra memory pending c width cols w right
  intro slot flow member
  obtain ⟨exhausted, columnOffset, indexOffset, paired, ⟨native⟩⟩ := callbacks slot flow member
  obtain ⟨_, _, indexRead, columnRead⟩ := prepared_batch_zip_offsets ctx world work prepared
    columnOffset indexOffset slot paired
  refine ⟨exhausted, columnOffset, indexOffset, _, _, paired, indexRead, columnRead, ?_⟩
  exact prepared_batch_callback_of_vector_return ctx world work prepared tables message block blowup
    constructed slot native.random native.test native.values native.structured native.responses
    native.width native.rows native.stride native.index native.block native.widthAt native.rowsAt
    native.strideAt native.indexAt native.blockAt native.authError native.coordinateError native.item
    flow native.branched native.randomRead native.testRead native.valuesRead native.toPreparedBatchVectorOperands.groupsRead native.returned

end HasteBootsExtractedStatement
