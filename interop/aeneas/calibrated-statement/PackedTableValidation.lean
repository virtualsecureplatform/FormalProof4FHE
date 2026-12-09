namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- On a 64-bit target the extracted packed-table guard checks the cast,
shift, product, width and stored length, preserving both error codes. -/
theorem packed_table_validation_exact (target : System.Platform.numBits = 64)
    (numVars width length : Std.Usize) :
    statement.packed_table_validation numVars width length =
      ok (if numVars.val > 2 ^ 32 - 1 then 1#u8
          else if numVars.val < 64 ∧ width.val ≠ 0 ∧
            2 ^ numVars.val * width.val < 2 ^ 64 ∧ length.val = 2 ^ numVars.val * width.val
          then 0#u8 else 2#u8) := by
  have cast : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, target, core.num.U32.MAX]
    decide
  have step : statement.packed_table_power numVars = statement.ntt_constructor_shift numVars := rfl
  simp only [statement.packed_table_validation, lift, bind_tc_ok, UScalar.lt_equiv, cast]
  split
  · rfl
  · obtain ⟨shifted, ran, meaning⟩ := ntt_constructor_shift_exact target numVars
    rw [step, ran]
    by_cases shift : numVars.val < 64
    · simp only [shift, ite_true] at meaning
      cases shifted with
      | none => contradiction
      | some rows =>
        have power : rows.val = 2 ^ numVars.val := Option.some.inj meaning
        have product := Usize.checked_mul_bv_spec rows width
        have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
        cases sizeAt : Usize.checked_mul rows width with
        | none =>
          rw [sizeAt, power] at product
          have overflow : ¬ 2 ^ numVars.val * width.val < 2 ^ 64 := by omega
          have rejected : ¬ (numVars.val < 64 ∧ width.val ≠ 0 ∧
              2 ^ numVars.val * width.val < 2 ^ 64 ∧ length.val = 2 ^ numVars.val * width.val) :=
            fun shape => overflow shape.2.2.1
          simp only [bind_tc_ok, sizeAt, ite_eq_right rejected]
        | some actual =>
          rw [sizeAt, power] at product
          have fits : 2 ^ numVars.val * width.val < 2 ^ 64 := by have := product.1; omega
          have widthZero : width = 0#usize ↔ width.val = 0 :=
            ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
          have widthBit : (width != 0#usize) = true ↔ width.val ≠ 0 :=
            bne_iff_ne.trans (not_congr widthZero)
          have equal : actual = length ↔ length.val = 2 ^ numVars.val * width.val :=
            ⟨fun h => h ▸ product.2.1, fun h => UScalar.eq_of_val_eq (product.2.1.trans h.symm)⟩
          simp only [bind_tc_ok, sizeAt, widthBit, equal, shift, fits, true_and]
          rw [apply_ite (fun value : Std.U8 => ok value), ite_and]
    · simp only [shift, ite_false] at meaning
      cases shifted with
      | none => simp [shift]
      | some rows => contradiction

open FormalProof4FHE.HasteBoots in
/-- A represented valid model table passes the actual Rust table guard. -/
theorem packed_table_validation_of_model (target : System.Platform.numBits = 64)
    (numVars width : Std.Usize) (values : Slice Std.U64) (table : NativeGoldPackedFold.Table)
    (varsAt : numVars.val = table.numVars) (widthAt : width.val = table.width)
    (stored : table.values = values.val.map wireWord) (valid : NativeGoldPackedFold.validate table = true) :
    statement.packed_table_validation numVars width (Slice.len values) = ok 0#u8 := by
  have shape := (NativeGoldPackedFold.validate_iff table).mp valid
  rw [packed_table_validation_exact target, varsAt, widthAt, Slice.len_val]
  have castFits : ¬ table.numVars > 2 ^ 32 - 1 := by have := shape.1; omega
  have lengthAt : values.length = 2 ^ table.numVars * table.width := by
    simpa only [stored, List.length_map] using shape.2.2.2
  have accepted : table.numVars < 64 ∧ table.width ≠ 0 ∧
      2 ^ table.numVars * table.width < 2 ^ 64 ∧
      values.length = 2 ^ table.numVars * table.width := ⟨shape.1, shape.2.1, shape.2.2.1, lengthAt⟩
  rw [ite_eq_right castFits, ite_eq_left accepted]

end HasteBootsExtractedStatement
