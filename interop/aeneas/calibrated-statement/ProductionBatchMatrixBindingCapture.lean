namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private theorem batch_live_matrix_dimensions (target : System.Platform.numBits = 64)
    (matrix : statement.GroupMatrix Std.U64) (width : Std.Usize) :
    matrix.dimensions_valid width =
      ok (NativeGoldMatrix.validate (batchLiveMatrixModel target matrix).model width.val) := by
  rw [group_matrix_dimensions_valid_exact target]
  simp [NativeGoldMatrix.validate, NativeGoldPcsWire.Matrix.model, batchLiveMatrixModel, batchLiveRowModel]
  rfl

/-- The concrete pair validator checks both stored matrix shapes against the
caller width and agrees with the Goldilocks binding model on arbitrary words. -/
theorem batch_live_pair_dimensions (target : System.Platform.numBits = 64)
    (pair : statement.GroupPair Std.U64) (width : Std.Usize) :
    pair.dimensions_valid width =
      ok (NativeGoldMatrix.validate (batchLivePairModel target pair).1.model width.val &&
        NativeGoldMatrix.validate (batchLivePairModel target pair).2.model width.val) := by
  simp only [statement.GroupPair.dimensions_valid, batchLivePairModel, batch_live_matrix_dimensions target, bind_tc_ok]
  split <;> simp_all

private def batchMatrixDimensionsCallback (width : Std.Usize) :
    core.ops.function.FnMut Unit (statement.GroupPair Std.U64) Bool :=
  { FnOnceInst := ⟨fun _ pair => pair.dimensions_valid width⟩
    call_mut := fun _ pair => do
      let valid ← pair.dimensions_valid width
      ok (valid, ()) }

private theorem batch_matrix_dimensions_callback_exact (target : System.Platform.numBits = 64) (width : Std.Usize)
    (current : Unit) (pair : statement.GroupPair Std.U64) :
    (batchMatrixDimensionsCallback width).call_mut current pair =
      ok (NativeGoldMatrix.validate (batchLivePairModel target pair).1.model width.val &&
        NativeGoldMatrix.validate (batchLivePairModel target pair).2.model width.val, ()) := by
  simp only [batchMatrixDimensionsCallback, batch_live_pair_dimensions target, bind_tc_ok]

/-- Run the extracted Rust input checks with the concrete matrix validator. -/
def productionBatchBindInputs (copy : core.marker.Copy Unit)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (arity width : Std.Usize) : Result (core.result.Result Unit statement.BatchBindRejection) :=
  statement.batch_bind_inputs copy (batchMatrixDimensionsCallback width) queries values arity width ()

/-- The live Rust binding gate agrees with the batch model, including the
matrix predicate for both branches of every query pair. -/
theorem production_batch_matrix_binding_acceptance
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (arity width : Std.Usize) (arityAt : arity.val = ctx.parameters.numVariables.val)
    (widthAt : width.val = ctx.parameters.width.val) (copy : core.marker.Copy Unit) :
    productionBatchBindInputs copy queries values arity width = ok (.Ok ()) ↔
      NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values = true := by
  exact production_batch_bind_inputs_acceptance target ctx queries values queriesAt valuesAt
    arity width arityAt widthAt copy (batchMatrixDimensionsCallback width) () (fun _ => True) trivial
    (fun current _ pair => ⟨(), batch_matrix_dimensions_callback_exact target width current pair, trivial⟩)

/-- A concrete Rust binding rejection leaves the model's context digest
and batch transcript append unexecuted. -/
theorem production_batch_matrix_binding_rejected
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (arity width : Std.Usize) (arityAt : arity.val = ctx.parameters.numVariables.val)
    (widthAt : width.val = ctx.parameters.width.val) (copy : core.marker.Copy Unit)
    (error : statement.BatchBindRejection)
    (rejected : productionBatchBindInputs copy queries values arity width = ok (.Err error)) :
    (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run = (none, []) := by
  exact production_batch_rejected_bind_inputs world target ctx queries values queriesAt valuesAt
    arity width arityAt widthAt copy (batchMatrixDimensionsCallback width) () (fun _ => True) trivial
    (fun current _ pair => ⟨(), batch_matrix_dimensions_callback_exact target width current pair, trivial⟩)
    error rejected

end HasteBootsExtractedStatement
