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

end HasteBootsExtractedStatement
