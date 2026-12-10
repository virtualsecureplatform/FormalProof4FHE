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

end HasteBootsExtractedStatement
