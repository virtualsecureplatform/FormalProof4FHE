namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The ordered Rust pre-binding checks accept the same caller arrays as
the model when their matrix predicate agrees on stored matrix entries. -/
theorem production_batch_bind_inputs_acceptance {F : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (arity width : Std.Usize)
    (arityAt : arity.val = ctx.parameters.numVariables.val)
    (widthAt : width.val = ctx.parameters.width.val)
    (copy : core.marker.Copy F) (valid : core.ops.function.FnMut F (statement.GroupPair Std.U64) Bool)
    (state : F) (invariant : F → Prop) (initial : invariant state)
    (checked : ∀ current, invariant current → ∀ item,
      let pair := batchLivePairModel target item
      ∃ updated, valid.call_mut current item = ok
        (NativeGoldMatrix.validate pair.1.model width.val &&
          NativeGoldMatrix.validate pair.2.model width.val, updated) ∧ invariant updated) :
    statement.batch_bind_inputs copy valid queries values arity width state = ok (.Ok ()) ↔
      NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true := by
  let matrix := fun item =>
    let pair := batchLivePairModel target item
    NativeGoldMatrix.validate pair.1.model width.val && NativeGoldMatrix.validate pair.2.model width.val
  rw [batch_bind_inputs_acceptance copy valid queries values arity width state matrix invariant initial checked]
  rw [NativeGoldBatchBinding.check, ← queriesAt, ← valuesAt]
  simp [NativeGoldPcsBinding.check, List.zip_map, List.all_map, Function.comp_def,
    batchLiveQueryModel, batchLiveRowModel, matrix, arityAt, widthAt]

/-- A rejected Rust operand check reaches neither the context digest nor
the transcript append in the modeled batch binding. -/
theorem production_batch_rejected_bind_inputs {F : Type}
    (world : InputIndexedOracle.World) (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (arity width : Std.Usize)
    (arityAt : arity.val = ctx.parameters.numVariables.val)
    (widthAt : width.val = ctx.parameters.width.val)
    (copy : core.marker.Copy F) (valid : core.ops.function.FnMut F (statement.GroupPair Std.U64) Bool)
    (state : F) (invariant : F → Prop) (initial : invariant state)
    (checked : ∀ current, invariant current → ∀ item,
      let pair := batchLivePairModel target item
      ∃ updated, valid.call_mut current item = ok
        (NativeGoldMatrix.validate pair.1.model width.val &&
          NativeGoldMatrix.validate pair.2.model width.val, updated) ∧ invariant updated)
    (error : statement.BatchBindRejection)
    (rejected : statement.batch_bind_inputs copy valid queries values arity width state = ok (.Err error)) :
    (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run = (none, []) := by
  have accepts := production_batch_bind_inputs_acceptance target ctx queries values queriesAt valuesAt
    arity width arityAt widthAt copy valid state invariant initial checked
  apply NativeGoldBatchBinding.rejected
  intro modelValid
  have accepted := accepts.mpr modelValid
  rw [rejected] at accepted
  cases accepted

end HasteBootsExtractedStatement
