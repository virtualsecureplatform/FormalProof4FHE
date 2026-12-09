namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Feed the packed finish output into the extracted Rust claim checker. -/
def productionPackedBatchClaim
    (count : Std.Usize) (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (operands : alloc.vec.Vec (statement.GroupPair Std.U64) × alloc.vec.Vec Std.U64 × alloc.vec.Vec Std.U64) :
    Result (core.result.Result Unit String) := do
  let (query, response, value) := operands
  let initial ← packedResponseBuffer c (alloc.vec.Vec.deref response) width cols
  let out ← packedBufferSuffix c width initial (batchLiveRightCoefficients count query)
  claim_compare.batch_check_finished_claim
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    (.Ok ⟨out.val, out.property⟩) (alloc.vec.Vec.deref value) "incorrect batch opening value"

/-- The finisher uses the extracted grouping, claim dispatch, and claim comparison. -/
def productionNttBatchFinisherWithChecker : NttBatchFinisher where
  run queries responses values count copy width cols workers :=
    productionBatchGroupedFinishWith queries responses values count
      (productionPackedBatchClaim count copy width cols) workers
  run_eq := by
    funext queries responses values count copy width cols workers
    have claimAt : productionPackedBatchClaim count copy width cols =
        checkBatchClaimOperands alloc.vec.Vec.deref alloc.vec.Vec.deref
          (batchLiveRightCoefficients count) copy width cols := by
      funext operands
      obtain ⟨query, response, value⟩ := operands
      exact batch_check_finished_claim_packed_exact alloc.vec.Vec.deref alloc.vec.Vec.deref
        (batchLiveRightCoefficients count) copy width cols query response value
    rw [claimAt]
    exact production_batch_grouped_finish_exact queries responses values count copy width cols workers

/-- Use the extracted claim checker in both reached batch opening callbacks. -/
theorem prepared_ntt_production_checker_from_entry_child {E F M : Type} :
    type_of% (@prepared_ntt_opening_tail_from_entry_child E F M productionNttBatchFinisherWithChecker) :=
  @prepared_ntt_opening_tail_from_entry_child E F M productionNttBatchFinisherWithChecker

end HasteBootsExtractedStatement
