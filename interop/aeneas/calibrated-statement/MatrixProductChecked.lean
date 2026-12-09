namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots NativeGoldMatrixProductLoop

private theorem matrix_product_view_flatten (width : Nat) (matrix : NativeGoldMatrix.Matrix)
    (valid : NativeGoldMatrix.validate matrix width = true) :
    flatten (NativeGoldMatrixProduct.view width matrix valid) = matrix.values := by
  have size := (NativeGoldMatrix.validate_iff matrix width).mp valid |>.2.2.2
  apply List.ext_getElem (by rw [flatten_length, size])
  intro index inside _
  have fits : index < width * width := by simpa only [flatten_length] using inside
  let coordinates : Fin width × Fin width := finProdFinEquiv.symm ⟨index, fits⟩
  have address : coordinates.1.val * width + coordinates.2.val = index := by
    have got := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨index, fits⟩ : Fin (width * width)))
    change coordinates.2.val + width * coordinates.1.val = index at got
    simpa only [Nat.mul_comm width coordinates.1.val, Nat.add_comm] using got
  have word := flatten_get (NativeGoldMatrixProduct.view width matrix valid) coordinates.1 coordinates.2
  unfold NativeGoldMatrixProduct.view at word
  have readAt (words : List NativeFieldRepresentation.GoldWord) (i j : Nat)
      (hi : i < words.length) (hj : j < words.length) (equal : i = j) :
      words[i] = words[j] := by
    subst j
    rfl
  exact (readAt _ _ _ inside _ address.symm).trans (word.trans (readAt _ _ _ _ _ address))

/-- The live checked product returns the model's raw words on valid operands,
and rejects exactly when the checked model rejects the operand dimensions. -/
theorem gold_matrix_product_checked_exact
    (target : System.Platform.numBits = 64)
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (left right : Slice Std.U64) (width rightWidth : Std.Usize) :
    let modelLeft : NativeGoldMatrix.Matrix := ⟨width.val, left.val.map (fun word => word.bv.toFin)⟩
    let modelRight : NativeGoldMatrix.Matrix := ⟨rightWidth.val, right.val.map (fun word => word.bv.toFin)⟩
    ∃ output, statement.matrix_product_checked copy copyOp goldMatrixProductAccumulate zero
        left right width rightWidth () () = ok output ∧
      output.map (fun words : alloc.vec.Vec Std.U64 => (⟨width.val, words.val.map (fun word => word.bv.toFin)⟩ :
        NativeGoldMatrix.Matrix)) = NativeGoldMatrixProduct.mul modelLeft modelRight := by
  let modelLeft : NativeGoldMatrix.Matrix := ⟨width.val, left.val.map (fun word => word.bv.toFin)⟩
  let modelRight : NativeGoldMatrix.Matrix := ⟨rightWidth.val, right.val.map (fun word => word.bv.toFin)⟩
  have checkLeft : statement.matrix_dimensions_valid width width (Slice.len left) =
      ok (NativeGoldMatrix.validate modelLeft width.val) := by
    rw [matrix_dimensions_valid_exact target]
    simp only [NativeGoldMatrix.validate, modelLeft, List.length_map]
    rfl
  have checkRight : statement.matrix_dimensions_valid rightWidth width (Slice.len right) =
      ok (NativeGoldMatrix.validate modelRight width.val) := by
    rw [matrix_dimensions_valid_exact target]
    simp only [NativeGoldMatrix.validate, modelRight, List.length_map]
    rfl
  by_cases leftValid : NativeGoldMatrix.validate modelLeft width.val = true
  · by_cases rightValid : NativeGoldMatrix.validate modelRight width.val = true
    · have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
      have fits := (NativeGoldMatrix.validate_iff modelLeft width.val).mp leftValid |>.2.2.1
      obtain ⟨size, multiplied, sizeAt⟩ := WP.spec_imp_exists
        (Usize.mul_spec (x := width) (y := width) (by omega))
      obtain ⟨initial, allocated, wordsAt, _⟩ := WP.spec_imp_exists
        (alloc.vec.from_elem_spec copy.cloneInst 0#u64 size cloneZero)
      let buffer : Slice Std.U64 := ⟨initial.val, initial.property⟩
      have bufferAt : buffer.val = List.replicate (width.val * width.val) 0#u64 :=
        wordsAt.trans (congrArg (fun count => List.replicate count 0#u64) sizeAt)
      obtain ⟨finished, executed, payload⟩ := gold_matrix_product_rows_exact copy copyOp
        left right buffer width (NativeGoldMatrixProduct.view _ _ leftValid)
        (NativeGoldMatrixProduct.view _ _ rightValid)
        (matrix_product_view_flatten _ _ leftValid).symm
        (matrix_product_view_flatten _ _ rightValid).symm bufferAt
      refine ⟨some ⟨finished.val, finished.property⟩, ?_, ?_⟩
      · simp only [statement.matrix_product_checked, checkLeft, checkRight, leftValid, rightValid,
          bind_tc_ok, ite_true, zeroAt, multiplied, allocated, alloc.vec.Vec.deref_mut, lift]
        change (do
          let s ← statement.matrix_product_accumulate_rows copy copyOp goldMatrixProductAccumulate
            left right buffer width ()
          ok (some (⟨s.val, s.property⟩ : alloc.vec.Vec Std.U64))) =
            ok (some (⟨finished.val, finished.property⟩ : alloc.vec.Vec Std.U64))
        simp only [executed, bind_tc_ok]
      · rw [NativeGoldMatrixProduct.mul_success width.val modelLeft modelRight leftValid rightValid]
        exact congrArg (fun words => some (NativeGoldMatrix.Matrix.mk width.val words)) payload
    · refine ⟨none, ?_, ?_⟩
      · simp only [statement.matrix_product_checked, checkLeft, checkRight, leftValid,
          bind_tc_ok, ite_true, ite_eq_right rightValid]
      · exact (NativeGoldMatrixProduct.mul_invalid_right modelLeft modelRight leftValid rightValid).symm
  · refine ⟨none, ?_, ?_⟩
    · simp only [statement.matrix_product_checked, checkLeft, bind_tc_ok, ite_eq_right leftValid]
    · exact (NativeGoldMatrixProduct.mul_invalid_left modelLeft modelRight leftValid).symm

end HasteBootsExtractedStatement
