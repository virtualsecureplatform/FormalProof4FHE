namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The verified operations inside the live checker, on its dispatched
query, grouped response and claimed value. -/
def productionMatrixSelectedClaim (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (numVars left width : Std.Usize)
    (operands : alloc.vec.Vec (statement.GroupPair Std.U64) × alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U64) :
    Result (core.result.Result Unit String) :=
  let (query, response, value) := operands
  extractedFinishClaim statement.packed_table_validation (productionMatrixFoldCallback copy copyStep width)
    copy numVars left width (alloc.vec.Vec.deref query) (alloc.vec.Vec.deref response) (alloc.vec.Vec.deref value)

open FormalProof4FHE.HasteBoots in
/-- For a reached index in a prepared batch, the native operand selector
and matrix-backed checker produce the modeled claim verdict. -/
theorem prepared_matrix_selected_claim_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64)) (groups : Slice Std.Usize)
    (index : Std.Usize) (slot : Fin work.binding.queries.val.length) (indexAt : index.val = slot.val)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (responsesAt : responses.val.map (batchLiveRowModel target) = ctx.opening.evaluations.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (groupsAt : groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2)
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (numVars left width : Std.Usize)
    (numAt : numVars.val = ctx.parameters.numVariables.val)
    (leftAt : left.val = ctx.parameters.leftVariables.val)
    (widthAt : width.val = ctx.parameters.width.val) :
    (do let operands ← statement.batch_claim_operands queries responses values groups index
        productionMatrixSelectedClaim copy copyStep numVars left width operands) =
      ok (if NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening slot = .ok ()
        then .Ok () else .Err "incorrect batch opening value") := by
  obtain ⟨query, response, value, _, queryAt, responseAt, valueAt, selected⟩ :=
    prepared_batch_claim_operands_exact ctx world work prepared queries responses values
      (batchLiveQueryModel target) (batchLiveRowModel target) (batchLiveRowModel target)
      groups index slot indexAt queriesAt responsesAt valuesAt groupsAt
  have valid := NativeGoldBatchPcsProgram.prepared_query_valid ctx world work prepared slot
  rw [← queryAt] at valid
  simp only [NativeGoldPcsWire.Query.models, batchLiveQueryModel, List.map_map, Function.comp_def] at valid
  have nativeQuery : query.val.map (fun pair =>
      packedRawPair width (pair.zero.values.val, pair.one.values.val)) =
      (work.binding.queries.val.get slot).models := by
    rw [← queryAt]
    simp only [NativeGoldPcsWire.Query.models, batchLiveQueryModel, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro pair member
    have validPair := valid _ (List.mem_map.mpr ⟨pair, member, rfl⟩)
    have zero := (NativeGoldMatrix.validate_iff _ _).mp validPair.1 |>.2.1
    have one := (NativeGoldMatrix.validate_iff _ _).mp validPair.2 |>.2.1
    change pair.zero.width.val = ctx.parameters.width.val at zero
    change pair.one.width.val = ctx.parameters.width.val at one
    simp only [packedRawPair, batchLivePairModel, batchLiveMatrixModel, batchLiveRowModel,
      NativeGoldPcsWire.pairModel, NativeGoldPcsWire.Matrix.model, zero, one, widthAt]
  obtain ⟨stored, claimed, result, storedAt, claimedAt, finished, _⟩ :=
    prepared_batch_claim_finish ctx world work prepared slot
  have storedEq : stored = batchLiveRowModel target response := Option.some.inj (storedAt.symm.trans responseAt)
  have claimedEq : claimed = batchLiveRowModel target value := Option.some.inj (claimedAt.symm.trans valueAt)
  subst stored
  subst claimed
  have checked := extracted_matrix_finish_claim_exact target copyStep ctx.parameters
    (work.binding.queries.val.get slot) (batchLiveRowModel target value)
    copy numVars left width (alloc.vec.Vec.deref query) (alloc.vec.Vec.deref response) (alloc.vec.Vec.deref value)
    numAt leftAt widthAt nativeQuery rfl result finished
  simp only [selected, bind_tc_ok, productionMatrixSelectedClaim]
  rw [checked]
  unfold NativeGoldBatchPcsProgram.claim
  simp only [responseAt, valueAt]
  let verdict := NativeGoldPcsClaim.verify ctx.parameters (work.binding.queries.val.get slot)
    (response.val.map wireWord) (batchLiveRowModel target value)
  change ok (if verdict = .ok () then .Ok () else .Err "incorrect batch opening value" :
      core.result.Result Unit String) =
    ok (if verdict.mapError NativeGoldBatchPcsProgram.ClaimError.claim = .ok () then .Ok ()
      else .Err "incorrect batch opening value" : core.result.Result Unit String)
  cases verdict <;> rfl

end HasteBootsExtractedStatement
