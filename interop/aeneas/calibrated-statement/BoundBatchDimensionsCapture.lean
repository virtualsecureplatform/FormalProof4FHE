namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Grouping supplies the representative count to the actual shape guard
before any sampling, while retaining the group indices for claim dispatch. -/
theorem bound_batch_grouped_dimensions_exact
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (bound : NativeGoldBatchBinding.Bound)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = bound.queries.val)
    (count : Std.Usize) (leftAt : count.val = ctx.parameters.leftVariables.val)
    (leftFits : ctx.parameters.leftVariables.val ≤ ctx.parameters.numVariables.val)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : wireBatchOpeningModel target opening = ctx.opening)
    (geometry : NativeBrakedownParameters.Geometry)
    (response maxColumns columnWords pathWords : Std.Usize)
    (responseAt : response.val = geometry.responseWords)
    (maxAt : maxColumns.val = min ctx.parameters.queries.val geometry.blocks)
    (columnAt : columnWords.val = geometry.columnWords)
    (pathAt : pathWords.val = geometry.height + 1) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups, statement.batch_group_queries eq queries count = ok (representatives, groups) ∧
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val bound.queries)).2 ∧
      productionBatchOpeningDimensions opening response representatives.len maxColumns columnWords pathWords =
        ok (NativeGoldBatchOpening.check geometry ctx.parameters.queries
          (NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries) ctx.opening) := by
  obtain ⟨representatives, groups, grouped, countAt, groupsAt, _⟩ :=
    bound_batch_groups_exact target ctx world bound binding queries queriesAt count leftAt leftFits
  refine ⟨representatives, groups, grouped, groupsAt, ?_⟩
  rw [← openingAt]
  exact production_batch_opening_dimensions_exact target opening geometry ctx.parameters.queries _
    response representatives.len maxColumns columnWords pathWords responseAt countAt maxAt columnAt pathAt

end HasteBootsExtractedStatement
