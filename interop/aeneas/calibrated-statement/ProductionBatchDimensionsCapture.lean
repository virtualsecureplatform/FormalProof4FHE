namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def batchColumnDimensions (values path : Std.Usize)
    (column : statement.WireColumn statement.native_field.Goldilocks statement.Digest512) : Bool :=
  decide (column.values.val.length = values.val) && decide (column.path.val.length = path.val)

/-- Run the extracted verifier's shape guard on the live batch proof arrays. -/
def productionBatchOpeningDimensions
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (response groups maxColumns columnWords pathWords : Std.Usize) : Result Bool :=
  let check := batchColumnDimensions columnWords pathWords
  let valid : core.ops.function.FnMut Unit _ Bool :=
    { FnOnceInst := ⟨fun _ column => ok (check column)⟩
      call_mut := fun _ column => ok (check column, ()) }
  statement.batch_opening_dimensions valid
    (alloc.vec.Vec.deref opening.test) (alloc.vec.Vec.deref opening.evaluations)
    (alloc.vec.Vec.deref opening.columns) response groups maxColumns ()

/-- The six live shape tests agree exactly with the batch prelude predicate. -/
theorem production_batch_opening_dimensions_exact (target : System.Platform.numBits = 64)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (geometry : NativeBrakedownParameters.Geometry) (queries : NativeUsizeMessage.Usize)
    (groupCount : Nat) (response groups maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = geometry.responseWords)
    (groupsAt : groups.val = groupCount)
    (maxAt : maxColumns.val = min queries.val geometry.blocks)
    (columnAt : columnWords.val = geometry.columnWords)
    (pathAt : pathWords.val = geometry.height + 1) :
    productionBatchOpeningDimensions opening response groups maxColumns columnWords pathWords =
      ok (NativeGoldBatchOpening.check geometry queries groupCount (wireBatchOpeningModel target opening)) := by
  unfold productionBatchOpeningDimensions
  rw [batch_opening_dimensions_exact _ _ _ _ _ _ _ _ (batchColumnDimensions columnWords pathWords)
    (fun _ _ => ⟨(), rfl⟩)]
  have columnCheck : batchColumnDimensions columnWords pathWords = fun column =>
      decide (column.values.val.length = geometry.columnWords) &&
      decide (column.path.val.length = geometry.height + 1) := by
    funext column
    simp only [batchColumnDimensions, columnAt, pathAt]
  rw [columnCheck]
  simp [NativeGoldBatchOpening.check, wireBatchOpeningModel, wireOpeningModel, wireColumnModel,
    goldWireSliceRow, goldWireTable, goldWireRow, wireDigestPath, List.all_map,
    Function.comp_def, responseAt, groupsAt, maxAt]
  rfl

/-- A failed Rust shape test stops the modeled batch immediately after binding,
with no random-test draws or worker observations. -/
theorem production_batch_opening_dimensions_reject {M : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : wireBatchOpeningModel target opening = ctx.opening)
    (geometry : NativeBrakedownParameters.Geometry) (bound : NativeGoldBatchBinding.Bound)
    (constructed : NativeBrakedownParameters.build NativeGoldBlockCode.description
      ctx.parameters = some geometry)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (response groups maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = geometry.responseWords)
    (groupsAt : groups.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries)
    (maxAt : maxColumns.val = min ctx.parameters.queries.val geometry.blocks)
    (columnAt : columnWords.val = geometry.columnWords)
    (pathAt : pathWords.val = geometry.height + 1)
    (rejected : productionBatchOpeningDimensions opening response groups maxColumns columnWords pathWords = ok false) :
    (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run =
      (.prior (.prior (.rejected (.prelude .proofShape) bound.parent)),
        (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
          ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.2) := by
  have checked := production_batch_opening_dimensions_exact target opening geometry ctx.parameters.queries _
    response groups maxColumns columnWords pathWords responseAt groupsAt maxAt columnAt pathAt
  rw [openingAt, rejected, Result.ok.injEq] at checked
  apply batch_program_rejects_opening_shape ctx choose fuel memory world geometry bound constructed binding
  apply (batch_opening_dimension_guard _ _ _ _).mp
  rw [← checked]
  decide

end HasteBootsExtractedStatement
