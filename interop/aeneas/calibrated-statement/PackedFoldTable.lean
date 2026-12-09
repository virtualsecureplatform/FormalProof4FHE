namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The variable-count update shared by both successful Rust fold branches. -/
theorem packed_fold_counter_exact (numVars : Std.Usize) (positive : 0 < numVars.val) :
    ∃ next, statement.packed_fold_counter numVars = ok next ∧ next.val = numVars.val - 1 := by
  obtain ⟨next, sub, value, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := numVars) (y := 1#usize) (by scalar_tac))
  exact ⟨next, by simp only [statement.packed_fold_counter, sub], value⟩

/-- Compose the verified word update with the variable-count update used
by the Rust table, retaining the same width. -/
def foldPackedTableWords (copy : core.marker.Copy Std.U64)
    (numVars width : Std.Usize) (initial : Slice Std.U64) (pair : List Std.U64 × List Std.U64) :
    Result (Std.Usize × Std.Usize × Slice Std.U64) := do
  let rows : Std.Usize := ⟨BitVec.ofNat _ (initial.length / width.val)⟩
  let next ← packedDispatchedFold copy rows width pair.1 pair.2 initial
  let nextVars ← statement.packed_fold_counter numVars
  ok (nextVars, width, next)

open FormalProof4FHE.HasteBoots in
/-- On a valid fold, the Rust updates represent the next packed table,
with one fewer variable and half the original word length. -/
theorem fold_packed_table_words_exact (copy : core.marker.Copy Std.U64)
    (numVars width : Std.Usize) (initial : Slice Std.U64) (pair : List Std.U64 × List Std.U64)
    (table next : NativeGoldPackedFold.Table)
    (varsAt : numVars.val = table.numVars) (widthAt : width.val = table.width)
    (stored : table.values = initial.val.map wireWord)
    (success : NativeGoldPackedFold.fold table
      (packedRawPair width pair) = some next) :
    ∃ nextVars output retained,
      foldPackedTableWords copy numVars width initial pair = ok (nextVars, width, output) ∧
      nextVars.val = next.numVars ∧ width.val = next.width ∧
      output.val.map wireWord = next.values ∧
      statement.packed_remaining initial = ok retained ∧ output.length = retained.val := by
  let modeled := packedRawPair width pair
  change NativeGoldPackedFold.fold table modeled = some next at success
  unfold NativeGoldPackedFold.fold at success
  split at success
  next guards =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at guards
    have valid := guards.1.1.1
    have live := guards.2
    have shape := (NativeGoldPackedFold.validate_iff table).mp valid
    have positive : 0 < width.val := by rw [widthAt]; omega
    have originalSize : initial.length = 2 ^ table.numVars * table.width := by
      simpa only [stored, List.length_map] using shape.2.2.2
    have quotient : initial.length / width.val = 2 ^ table.numVars := by
      rw [originalSize, ← widthAt, Nat.mul_div_cancel _ positive]
    have cap : initial.length < 2 ^ UScalarTy.Usize.numBits := by
      have := initial.length_ineq
      scalar_tac
    have bounded := Nat.div_le_self initial.length width.val
    let rows : Std.Usize := ⟨BitVec.ofNat _ (initial.length / width.val)⟩
    have rowCount : rows.val = 2 ^ table.numVars :=
      (Nat.mod_eq_of_lt (by omega)).trans quotient
    obtain ⟨output, folded, words⟩ := packed_dispatched_fold_exact copy _ width initial table
      valid live stored rowCount widthAt modeled pair.1 pair.2
      rfl rfl rfl rfl
    obtain ⟨nextVars, decremented, nextAt⟩ := packed_fold_counter_exact numVars
      (by rw [varsAt]; omega)
    cases Option.some.inj success
    obtain ⟨retained, divided, retainedAt⟩ := UScalar.div_spec (Slice.len initial) (y := 2#usize) (by decide)
    change retained.val = initial.length / 2 at retainedAt
    refine ⟨nextVars, output, retained, ?_, by simpa only [varsAt] using nextAt, widthAt, words, divided, ?_⟩
    · change (do
        let words ← packedDispatchedFold copy rows width pair.1 pair.2 initial
        let count ← statement.packed_fold_counter numVars
        ok (count, width, words)) = _
      simp only [folded, decremented, bind_tc_ok]
    · have foldedSize := NativeGoldPackedFold.foldedValues_length table modeled
      rw [← words, List.length_map] at foldedSize
      change output.length = _ at foldedSize
      have splitVars : table.numVars = table.numVars - 1 + 1 := by omega
      rw [retainedAt, originalSize, foldedSize]
      conv_rhs => rw [splitVars, pow_succ]
      rw [show 2 ^ (table.numVars - 1) * 2 * table.width =
        (2 ^ (table.numVars - 1) * table.width) * 2 by ring]
      exact (Nat.mul_div_cancel _ (by decide : 0 < 2)).symm
  next => contradiction

end HasteBootsExtractedStatement
