namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Relate the extracted batch prefix to the modeled binding and shape checks.
On success, the prefix returns the bound transcript and prepared operands
without drawing any challenges. -/
theorem production_batch_verify_prefix_exact {S T B P : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : wireBatchOpeningModel target opening = ctx.opening)
    (geometry : NativeBrakedownParameters.Geometry)
    (boundState : NativeGoldBatchBinding.Bound → S)
    (bind : core.ops.function.FnOnce B S (core.result.Result S String))
    (prepare : core.ops.function.FnOnce P Unit T)
    (transcript : S) (binder : B) (preparation : P) (operands : T) (bindingError : String)
    (bindingAt : bind.call_once binder transcript = ok
      (match (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
      | none => .Err bindingError
      | some bound => .Ok (boundState bound)))
    (prepared : prepare.call_once preparation () = ok operands)
    (response groups maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = geometry.responseWords)
    (groupsAt : ∀ bound, (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      groups.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries)
    (maxAt : maxColumns.val = min ctx.parameters.queries.val geometry.blocks)
    (columnAt : columnWords.val = geometry.columnWords)
    (pathAt : pathWords.val = geometry.height + 1) :
    statement.batch_verify_prefix bind prepare (BuiltinFnOnce T Bool) transcript
      "malformed batch opening dimensions" binder preparation
      (fun _ => productionBatchOpeningDimensions opening response groups maxColumns columnWords pathWords) =
      ok (match (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
        | none => .Err bindingError
        | some bound => if NativeGoldBatchOpening.check geometry ctx.parameters.queries
            (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries) ctx.opening
          then .Ok (boundState bound, operands)
          else .Err "malformed batch opening dimensions") := by
  rw [batch_verify_prefix_exact, bindingAt, bind_tc_ok]
  cases boundAt : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
  | none => rfl
  | some bound =>
    have dimensions := production_batch_opening_dimensions_exact target opening geometry ctx.parameters.queries
      (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries)
      response groups maxColumns columnWords pathWords responseAt (groupsAt bound boundAt) maxAt columnAt pathAt
    simp only [prepared, bind_tc_ok, BuiltinFnOnce, dimensions, openingAt]
    split <;> rfl

/-- The prepared batch determines the successful extracted prefix and the
bound transcript handed to its sampler. -/
theorem production_batch_verify_prefix_of_prepared {S T B P : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : wireBatchOpeningModel target opening = ctx.opening)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (preparedWork : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (boundState : NativeGoldBatchBinding.Bound → S)
    (bind : core.ops.function.FnOnce B S (core.result.Result S String))
    (prepare : core.ops.function.FnOnce P Unit T)
    (transcript : S) (binder : B) (preparation : P) (operands : T) (bindingError : String)
    (bindingAt : bind.call_once binder transcript = ok
      (match (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
      | none => .Err bindingError
      | some bound => .Ok (boundState bound)))
    (prepared : prepare.call_once preparation () = ok operands)
    (response groups maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = work.geometry.responseWords)
    (groupsAt : ∀ bound, (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      groups.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries)
    (maxAt : maxColumns.val = min ctx.parameters.queries.val work.geometry.blocks)
    (columnAt : columnWords.val = work.geometry.columnWords)
    (pathAt : pathWords.val = work.geometry.height + 1) :
    statement.batch_verify_prefix bind prepare (BuiltinFnOnce T Bool) transcript
      "malformed batch opening dimensions" binder preparation
      (fun _ => productionBatchOpeningDimensions opening response groups maxColumns columnWords pathWords) =
        ok (.Ok (boundState work.binding, operands)) := by
  obtain ⟨geometry, binding, state, weights, sample, root, test, evaluations, jobs,
    columns, _, _, _, _, rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work preparedWork
  obtain ⟨parent, prelude, _, _, _⟩ := NativeGoldBatchColumns.columns_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world geometry binding state weights sample columns
  obtain ⟨_, bound, shape, _⟩ := NativeGoldBatchPrelude.sampling_origin NativeGoldBlockCode.description
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel world
    geometry binding (.finished state parent) prelude
  rw [production_batch_verify_prefix_exact target ctx world opening openingAt geometry boundState
    bind prepare transcript binder preparation operands bindingError bindingAt prepared
    response groups maxColumns columnWords pathWords responseAt groupsAt maxAt columnAt pathAt]
  simp only [bound, shape, ite_true]

/-- Both prefix rejections avoid the first field callback. On an accepted
prefix, the callback consumes the bound transcript and supplies the random
challenge and next transcript of the modeled prelude. -/
theorem production_batch_prefix_field_exact {S T R B P F : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : wireBatchOpeningModel target opening = ctx.opening)
    (geometry : NativeBrakedownParameters.Geometry)
    (boundState : NativeGoldBatchBinding.Bound → S)
    (bind : core.ops.function.FnOnce B S (core.result.Result S String))
    (prepare : core.ops.function.FnOnce P Unit T)
    (transcript : S) (binder : B) (preparation : P) (operands : T) (bindingError : String)
    (bindingAt : bind.call_once binder transcript = ok
      (match (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
      | none => .Err bindingError
      | some bound => .Ok (boundState bound)))
    (prepared : prepare.call_once preparation () = ok operands)
    (response groups maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = geometry.responseWords)
    (groupsAt : ∀ bound, (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      groups.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries)
    (maxAt : maxColumns.val = min ctx.parameters.queries.val geometry.blocks)
    (columnAt : columnWords.val = geometry.columnWords)
    (pathAt : pathWords.val = geometry.height + 1)
    (constructed : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some geometry)
    (field : core.ops.function.FnOnce F S (R × S)) (fieldFn : F)
    (fieldResult : NativeFieldVector.Status → R × S)
    (fieldAt : ∀ bound, (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound →
      field.call_once fieldFn (boundState bound) = ok
        (fieldResult ((OracleProgram.run (NativeGoldBatchPrelude.sample geometry ctx.fieldFuel bound.parent)
          world).run.1))) :
    (show Result (core.result.Result (T × (R × S)) String) from do
      let prefixResult ← statement.batch_verify_prefix bind prepare (BuiltinFnOnce T Bool) transcript
        "malformed batch opening dimensions" binder preparation
        (fun _ => productionBatchOpeningDimensions opening response groups maxColumns columnWords pathWords)
      match prefixResult with
      | .Err error => ok (.Err error)
      | .Ok (next, ready) =>
        let random ← field.call_once fieldFn next
        ok (.Ok (ready, random))) =
      ok (match (OracleProgram.run (NativeGoldBatchPrelude.protocol NativeGoldBlockCode.description
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening ctx.fieldFuel) world).run.1 with
      | .rejected .parameters _ | .rejected .binding _ => .Err bindingError
      | .rejected .proofShape _ => .Err "malformed batch opening dimensions"
      | .sampling _ _ status => .Ok (operands, fieldResult status)) := by
  rw [production_batch_verify_prefix_exact target ctx world opening openingAt geometry boundState
    bind prepare transcript binder preparation operands bindingError bindingAt prepared
    response groups maxColumns columnWords pathWords responseAt groupsAt maxAt columnAt pathAt,
    bind_tc_ok, NativeGoldBatchPrelude.run_protocol, constructed]
  cases boundAt : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 with
  | none => simp [boundAt]
  | some bound =>
    by_cases valid : NativeGoldBatchOpening.check geometry ctx.parameters.queries
        (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries) ctx.opening = true
    · simp only [boundAt, ite_eq_left valid, fieldAt bound boundAt, bind_tc_ok]
    · simp only [boundAt, ite_eq_right valid]

end HasteBootsExtractedStatement
