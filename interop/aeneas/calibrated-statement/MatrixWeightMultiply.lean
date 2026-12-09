namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The matrix width and the raw row-major payload read by the live product. -/
def goldWeightMatrixModel (matrix : statement.GroupMatrix Std.U64) : NativeGoldMatrix.Matrix :=
  ⟨matrix.width.val, matrix.values.val.map (fun word => word.bv.toFin)⟩

private theorem gold_weight_matrix_dimensions_exact (target : System.Platform.numBits = 64)
    (matrix : statement.GroupMatrix Std.U64) (width : Std.Usize) :
    matrix.dimensions_valid width = ok (NativeGoldMatrix.validate (goldWeightMatrixModel matrix) width.val) := by
  rw [group_matrix_dimensions_valid_exact target]
  simp only [goldWeightMatrixModel, NativeGoldMatrix.validate, List.length_map]
  rfl

/-- The checked product method constructs the model matrix on success and
returns no matrix on the same invalid operand dimensions as the model. -/
theorem gold_weight_matrix_multiply_exact
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (left right : statement.GroupMatrix Std.U64) :
    ∃ returned, statement.GroupMatrix.multiply_with copy zero copyOp goldMatrixProductAccumulate
        left right () () = ok returned ∧
      returned.map goldWeightMatrixModel =
        NativeGoldMatrixProduct.mul (goldWeightMatrixModel left) (goldWeightMatrixModel right) := by
  obtain ⟨payload, ran, payloadAt⟩ := gold_matrix_product_checked_exact target copy copyOp cloneZero zero zeroAt
    (alloc.vec.Vec.deref left.values) (alloc.vec.Vec.deref right.values) left.width right.width
  let leftModel := goldWeightMatrixModel left
  let rightModel := goldWeightMatrixModel right
  have modelAt : payload.map (fun words => goldWeightMatrixModel { left with values := words }) =
      NativeGoldMatrixProduct.mul leftModel rightModel := payloadAt
  cases payload with
  | none =>
    refine ⟨none, ?_, modelAt⟩
    simp only [statement.GroupMatrix.multiply_with, ran, bind_tc_ok]
  | some words =>
    let matrix := { left with values := words }
    have validLeft : NativeGoldMatrix.validate leftModel left.width.val = true := by
      by_contra invalid
      have rejected := NativeGoldMatrixProduct.mul_invalid_left leftModel rightModel invalid
      rw [rejected] at modelAt
      contradiction
    have validRight : NativeGoldMatrix.validate rightModel left.width.val = true := by
      by_contra invalid
      have rejected := NativeGoldMatrixProduct.mul_invalid_right leftModel rightModel validLeft invalid
      rw [rejected] at modelAt
      contradiction
    have modeled := NativeGoldMatrixProduct.mul_success left.width.val leftModel rightModel validLeft validRight
    have same : goldWeightMatrixModel matrix =
        NativeGoldMatrixProduct.result left.width.val leftModel rightModel validLeft validRight :=
      Option.some.inj (modelAt.trans modeled)
    have constructed : matrix.dimensions_valid left.width = ok true := by
      rw [gold_weight_matrix_dimensions_exact target, same,
        NativeGoldMatrixProduct.result_valid _ _ _ _ _]
    refine ⟨some matrix, ?_, modelAt⟩
    simp only [statement.GroupMatrix.multiply_with, ran, bind_tc_ok]
    change (do
      let valid ← matrix.dimensions_valid left.width
      if valid then ok (some matrix) else ok none) = ok (some matrix)
    simp only [constructed, bind_tc_ok, ite_true]

/-- A captured left matrix supplies the checked multiplication used by one
expansion branch. The unit error represents the native shape rejection. -/
def goldWeightMultiplyCallback (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (left : statement.GroupMatrix Std.U64) :
    core.ops.function.Fn Unit (statement.GroupMatrix Std.U64)
      (core.result.Result (statement.GroupMatrix Std.U64) Unit) :=
  let run right := do
    let matrix ← statement.GroupMatrix.multiply_with copy zero copyOp goldMatrixProductAccumulate left right () ()
    ok (match matrix with | some value => .Ok value | none => .Err ())
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => run⟩
      call_mut := fun state right => do
        let product ← run right
        ok (product, state) }
    call := fun _ => run }

private theorem gold_weight_multiply_callback_exact
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (left right : statement.GroupMatrix Std.U64) :
    ∃ returned, (goldWeightMultiplyCallback copy copyOp zero left).call () right = ok returned ∧
      (match returned with | .Ok value => some (goldWeightMatrixModel value) | .Err _ => none) =
        NativeGoldMatrixProduct.mul (goldWeightMatrixModel left) (goldWeightMatrixModel right) := by
  obtain ⟨result, ran, modeled⟩ :=
    gold_weight_matrix_multiply_exact target copy copyOp cloneZero zero zeroAt left right
  cases result with
  | none => exact ⟨.Err (), by simp [goldWeightMultiplyCallback, ran], modeled⟩
  | some matrix => exact ⟨.Ok matrix, by simp [goldWeightMultiplyCallback, ran], modeled⟩

/-- Both expansion blocks use the checked native product with the selected
branch matrix as the left operand. -/
theorem gold_matrix_weight_product_blocks_exact
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (weights : Slice (statement.GroupMatrix Std.U64)) (zeroMatrix oneMatrix : statement.GroupMatrix Std.U64)
    (fits : 2 * weights.val.length ≤ Std.Usize.max) :
    ∃ returned, statement.matrix_weight_product_blocks
        (goldWeightMultiplyCallback copy copyOp zero zeroMatrix)
        (goldWeightMultiplyCallback copy copyOp zero oneMatrix) weights () () = ok returned ∧
      decodedWeightProducts goldWeightMatrixModel returned =
        (NativeGoldMatrixWeights.products (goldWeightMatrixModel zeroMatrix)
          (weights.val.map goldWeightMatrixModel)).bind fun zeros =>
          (NativeGoldMatrixWeights.products (goldWeightMatrixModel oneMatrix)
            (weights.val.map goldWeightMatrixModel)).map (zeros ++ ·) :=
  matrix_weight_product_blocks_exact (goldWeightMultiplyCallback copy copyOp zero zeroMatrix)
    (goldWeightMultiplyCallback copy copyOp zero oneMatrix) weights () () goldWeightMatrixModel
    (goldWeightMatrixModel zeroMatrix) (goldWeightMatrixModel oneMatrix) fits
    (by
      intro right _
      obtain ⟨returned, ran, same⟩ :=
        gold_weight_multiply_callback_exact target copy copyOp cloneZero zero zeroAt zeroMatrix right
      exact ⟨returned, ran, by cases returned <;> exact same⟩)
    (by
      intro right _
      obtain ⟨returned, ran, same⟩ :=
        gold_weight_multiply_callback_exact target copy copyOp cloneZero zero zeroAt oneMatrix right
      exact ⟨returned, ran, by cases returned <;> exact same⟩)

end HasteBootsExtractedStatement
