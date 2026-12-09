namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Evaluate one batch response comparison with the extracted Rust
address, dot-product loop, slice read, and field equality. -/
def batchSliceComparison {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (weights encoded values : Slice Std.U64) (lane rows stride index block coordinate : Std.Usize)
    (state : F) : Result Bool := do
  let address ← statement.single_response_address lane stride index block coordinate
  let dot ← statement.single_dot_rows call weights values lane rows block coordinate state
  let expected ← encoded.index_usize address
  statement.native_field.equal_words dot expected

open FormalProof4FHE.HasteBoots in
theorem batchSliceComparison_exact {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (g : NativeBrakedownParameters.Geometry) (weights encoded values : Slice Std.U64)
    (width lane rows stride index block coordinate : Std.Usize) (state : F)
    (rowsAt : rows.val = g.rows) (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (laneBound : lane.val < width.val)
    (indexBound : index.val < g.blocks) (coordinateBound : coordinate.val < block.val)
    (weightsSize : weights.length = width.val * rows.val) (encodedSize : encoded.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (step : ∀ state acc weight value, call.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state)) :
    batchSliceComparison call weights encoded values lane rows stride index block coordinate state =
      batchWordComparison g weights.val encoded.val values.val index.val lane.val coordinate.val := by
  have nativeLayout : stride.val = g.blocks * block.val := by rw [strideAt, blockAt, layout]
  obtain ⟨addr, computed, addrAt, inside, _, read, _⟩ :=
    single_response_reads encoded encoded lane stride index block coordinate width.val g.blocks
      nativeLayout laneBound indexBound coordinateBound encodedSize rfl
  have dot := single_dot_rows_from_arrays call g weights values width lane rows block coordinate state
    laneBound coordinateBound rowsAt blockAt weightsSize valuesSize step
  have expected : encoded.val[lane.val * g.stride + index.val * g.blockWidth + coordinate.val]?.getD 0#u64 =
      encoded.val[addr.val]'inside := by
    rw [← strideAt, ← blockAt, ← addrAt, List.getElem?_eq_getElem inside, Option.getD_some]
  simp only [batchSliceComparison, batchWordComparison, computed, bind_tc_ok, dot, read, expected]

end HasteBootsExtractedStatement
