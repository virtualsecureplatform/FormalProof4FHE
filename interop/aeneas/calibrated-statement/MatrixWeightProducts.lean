namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def decodedWeightProducts {W E : Type}
    (decode : W → NativeGoldMatrix.Matrix) (returned : core.result.Result (alloc.vec.Vec W) E) :
    Option (List NativeGoldMatrix.Matrix) :=
  match returned with
  | .Ok weights => some (weights.val.map decode)
  | .Err _ => none

private theorem append_matrix_weight_products_loop_unfold {W E F : Type}
    (call : core.ops.function.Fn F W (core.result.Result W E))
    (weights : Slice W) (output : alloc.vec.Vec W) (multiply : F) (index : Std.Usize) :
    statement.append_matrix_weight_products_loop call weights output multiply index =
      match statement.append_matrix_weight_products_loop.body call weights multiply output index with
      | ok (.cont (updated, next)) =>
        statement.append_matrix_weight_products_loop call weights updated multiply next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.append_matrix_weight_products_loop
  rw [loop]
  dsimp only
  cases statement.append_matrix_weight_products_loop.body call weights multiply output index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The live append loop consumes the input weights in list order, with the
new matrix on the left of each product. -/
theorem append_matrix_weight_products_exact {W E F : Type}
    (call : core.ops.function.Fn F W (core.result.Result W E))
    (weights : Slice W) (initial : alloc.vec.Vec W) (multiply : F)
    (decode : W → NativeGoldMatrix.Matrix) (matrix : NativeGoldMatrix.Matrix)
    (fits : initial.val.length + weights.val.length ≤ Std.Usize.max)
    (calls : ∀ input ∈ weights.val, ∃ result, call.call multiply input = ok result ∧
      (match result with | .Ok value => some (decode value) | .Err _ => none) =
        NativeGoldMatrixProduct.mul matrix (decode input)) :
    ∃ status finished, statement.append_matrix_weight_products call weights initial multiply = ok (status, finished) ∧
      (match status with | .Ok () => some (finished.val.map decode) | .Err _ => none) =
        (NativeGoldMatrixWeights.products matrix (weights.val.map decode)).map (initial.val.map decode ++ ·) ∧
      finished.val.length ≤ initial.val.length + weights.val.length := by
  have traverse (remaining : Nat) (output : alloc.vec.Vec W) (index : Std.Usize)
      (count : weights.val.length - index.val = remaining) (size : output.val.length = initial.val.length + index.val)
      (bound : index.val ≤ weights.val.length) :
      ∃ status finished, statement.append_matrix_weight_products_loop call weights output multiply index =
          ok (status, finished) ∧
        (match status with | .Ok () => some (finished.val.map decode) | .Err _ => none) =
          (NativeGoldMatrixWeights.products matrix ((weights.val.drop index.val).map decode)).map
            (output.val.map decode ++ ·) ∧
        finished.val.length ≤ initial.val.length + weights.val.length := by
    induction remaining generalizing output index with
    | zero =>
      have exhausted : weights.val.length ≤ index.val := by omega
      have guard : ¬ index < Slice.len weights := by
        change ¬ index.val < weights.val.length
        omega
      refine ⟨.Ok (), output, ?_, ?_, by omega⟩
      · rw [append_matrix_weight_products_loop_unfold]
        simp only [statement.append_matrix_weight_products_loop.body, ite_eq_right guard]
      · simp [List.drop_of_length_le exhausted, NativeGoldMatrixWeights.products]
    | succ remaining ih =>
      have inside : index.val < weights.val.length := by omega
      have guard : index < Slice.len weights := inside
      obtain ⟨weight, read, readAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec weights index inside)
      obtain ⟨product, ran, productAt⟩ := calls weight (readAt ▸ List.getElem_mem inside)
      have suffix : weights.val.drop index.val = weight :: weights.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, ← readAt]
      cases product with
      | Err error =>
        refine ⟨.Err error, output, ?_, ?_, by omega⟩
        · rw [append_matrix_weight_products_loop_unfold]
          simp [statement.append_matrix_weight_products_loop.body, guard, read, ran,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · simp [suffix, NativeGoldMatrixWeights.products, ← productAt]
      | Ok product =>
        obtain ⟨appended, pushed, appendedAt⟩ := WP.spec_imp_exists
          (alloc.vec.Vec.push_spec output product (by omega))
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by
            change index.val + 1 ≤ Std.Usize.max
            omega))
        change next.val = index.val + 1 at nextAt
        obtain ⟨status, finished, continued, result, resultBound⟩ :=
          ih appended next (by omega) (by simp [appendedAt, size, nextAt, Nat.add_assoc]) (by omega)
        refine ⟨status, finished, ?_, ?_, resultBound⟩
        · rw [append_matrix_weight_products_loop_unfold]
          simp [statement.append_matrix_weight_products_loop.body, guard, read, ran,
            core.result.Result.Insts.CoreOpsTry.branch, pushed, advanced, continued]
        · rw [result, appendedAt, nextAt, suffix, List.map_cons, NativeGoldMatrixWeights.products, ← productAt]
          cases NativeGoldMatrixWeights.products matrix ((weights.val.drop (index.val + 1)).map decode) <;>
            simp [List.append_assoc]
  simpa only [statement.append_matrix_weight_products, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] using
    traverse weights.val.length initial 0#usize (by simp) (by simp) (by simp)

/-- The live expansion emits the zero block followed by the one block,
and stops when a multiplication fails. -/
theorem matrix_weight_product_blocks_exact {W E Z O : Type}
    (zeroCall : core.ops.function.Fn Z W (core.result.Result W E))
    (oneCall : core.ops.function.Fn O W (core.result.Result W E))
    (weights : Slice W) (zero : Z) (one : O)
    (decode : W → NativeGoldMatrix.Matrix) (zeroMatrix oneMatrix : NativeGoldMatrix.Matrix)
    (fits : 2 * weights.val.length ≤ Std.Usize.max)
    (zeroCalls : ∀ input ∈ weights.val, ∃ result, zeroCall.call zero input = ok result ∧
      (match result with | .Ok value => some (decode value) | .Err _ => none) =
        NativeGoldMatrixProduct.mul zeroMatrix (decode input))
    (oneCalls : ∀ input ∈ weights.val, ∃ result, oneCall.call one input = ok result ∧
      (match result with | .Ok value => some (decode value) | .Err _ => none) =
        NativeGoldMatrixProduct.mul oneMatrix (decode input)) :
    ∃ returned, statement.matrix_weight_product_blocks zeroCall oneCall weights zero one = ok returned ∧
      decodedWeightProducts decode returned =
        (NativeGoldMatrixWeights.products zeroMatrix (weights.val.map decode)).bind fun zeros =>
          (NativeGoldMatrixWeights.products oneMatrix (weights.val.map decode)).map (zeros ++ ·) := by
  obtain ⟨capacity, allocated, _⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := Slice.len weights) (y := 2#usize) (by
      change weights.val.length * 2 ≤ Std.Usize.max
      omega))
  let initial := alloc.vec.Vec.with_capacity W capacity
  have empty : initial.val = [] := rfl
  obtain ⟨zeroStatus, zeroBlock, zeroRan, zeroAt, zeroBound⟩ :=
    append_matrix_weight_products_exact zeroCall weights initial zero decode zeroMatrix
      (by rw [empty]; simp; omega) zeroCalls
  cases zeroStatus with
  | Err error =>
    have rejected : NativeGoldMatrixWeights.products zeroMatrix (weights.val.map decode) = none := by
      cases model : NativeGoldMatrixWeights.products zeroMatrix (weights.val.map decode) <;>
        simp [model] at zeroAt ⊢
    refine ⟨.Err error, ?_, by simp [decodedWeightProducts, rejected]⟩
    simp [statement.matrix_weight_product_blocks, allocated, initial, zeroRan,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok success =>
    cases success
    have zeroModel : NativeGoldMatrixWeights.products zeroMatrix (weights.val.map decode) =
        some (zeroBlock.val.map decode) := by
      cases model : NativeGoldMatrixWeights.products zeroMatrix (weights.val.map decode) with
      | none => simp [model] at zeroAt
      | some _ => simpa [model, empty] using zeroAt.symm
    obtain ⟨oneStatus, both, oneRan, oneAt, _⟩ :=
      append_matrix_weight_products_exact oneCall weights zeroBlock one decode oneMatrix
        (by rw [empty] at zeroBound; simp at zeroBound; omega) oneCalls
    cases oneStatus with
    | Err error =>
      refine ⟨.Err error, ?_, ?_⟩
      · simp [statement.matrix_weight_product_blocks, allocated, initial, zeroRan,
          oneRan, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · simpa only [decodedWeightProducts, zeroModel, Option.bind_some] using oneAt
    | Ok success =>
      cases success
      refine ⟨.Ok both, ?_, ?_⟩
      · simp [statement.matrix_weight_product_blocks, allocated, initial, zeroRan,
          oneRan, core.result.Result.Insts.CoreOpsTry.branch]
      · simpa only [decodedWeightProducts, zeroModel, Option.bind_some] using oneAt

end HasteBootsExtractedStatement
