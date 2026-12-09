namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The extracted matrix check includes the target's checked multiplication,
even when the stored length would match a wrapped square. -/
theorem matrix_dimensions_valid_exact (target : System.Platform.numBits = 64)
    (stored width length : Std.Usize) :
    statement.matrix_dimensions_valid stored width length =
      ok (decide (width.val ≠ 0) && decide (stored.val = width.val) &&
        decide (width.val * width.val < 2 ^ 64) && decide (length.val = width.val * width.val)) := by
  have sizeEq (x y : Std.Usize) : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have widthBit : (width != 0#usize) = true ↔ width.val ≠ 0 :=
    bne_iff_ne.trans (not_congr (sizeEq _ _))
  simp only [statement.matrix_dimensions_valid, widthBit, sizeEq]
  by_cases nonzero : width.val ≠ 0
  · by_cases widthMatches : stored.val = width.val
    · have product := Usize.checked_mul_bv_spec width width
      have maximum : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
      rw [ite_eq_left nonzero, ite_eq_left widthMatches]
      rw [show decide (width.val ≠ 0) = true from decide_eq_true nonzero,
        show decide (stored.val = width.val) = true from decide_eq_true widthMatches]
      simp only [lift, bind_tc_ok]
      cases squared : Usize.checked_mul width width with
      | none =>
        rw [squared] at product
        have overflow : ¬ width.val * width.val < 2 ^ 64 := by omega
        rw [show decide (width.val * width.val < 2 ^ 64) = false from decide_eq_false overflow]
        rfl
      | some square =>
        rw [squared] at product
        have fits : width.val * width.val < 2 ^ 64 := by have := product.1; omega
        rw [show decide (width.val * width.val < 2 ^ 64) = true from decide_eq_true fits]
        change ok (decide (length.val = square.val)) = ok (decide (length.val = width.val * width.val))
        rw [product.2.1]
    · simp [nonzero, widthMatches]
  · simp [nonzero]

/-- Check a live matrix without reading its coefficient words. -/
theorem group_matrix_dimensions_valid_exact {F : Type} (target : System.Platform.numBits = 64)
    (matrix : statement.GroupMatrix F) (width : Std.Usize) :
    matrix.dimensions_valid width =
      ok (decide (width.val ≠ 0) && decide (matrix.width.val = width.val) &&
        decide (width.val * width.val < 2 ^ 64) &&
        decide (matrix.values.val.length = width.val * width.val)) := by
  rw [statement.GroupMatrix.dimensions_valid, matrix_dimensions_valid_exact target, alloc.vec.Vec.len_val]

end HasteBootsExtractedStatement
