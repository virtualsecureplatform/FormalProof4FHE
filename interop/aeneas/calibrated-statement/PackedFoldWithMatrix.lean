namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Write each nonconstant folded row directly using the extracted
matrix updates, before moving to the next pair of source rows. -/
private def packedLivePrefixWithMatrix (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width : Std.Usize) (zero one initial : Slice Std.U64) : Nat → Result (Slice Std.U64)
  | 0 => ok initial
  | k + 1 => do
    let current ← packedLivePrefixWithMatrix copy copyStep width zero one initial k
    let left ← statement.packed_at current (packedRowIndex (2 * k)) width
    let right ← statement.packed_at current (packedRowIndex (2 * k + 1)) width
    let row ← packedMatrixFoldVector copy copyStep width zero one left right
    statement.packed_copy_row copy current (packedRowIndex k) width row

private theorem packedLivePrefixWithMatrix_exact
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width : Std.Usize) (zero one initial : Slice Std.U64)
    (positive : 0 < width.val)
    (zeroSquare : zero.length = width.val * width.val)
    (oneSquare : one.length = width.val * width.val) (k : Nat) :
    packedLivePrefixWithMatrix copy copyStep width zero one initial k =
      packedLivePrefix copy width zero.val one.val initial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have rowWrite (current left right : Slice Std.U64) :
        (do let row ← packedMatrixFoldVector copy copyStep width zero one left right
            statement.packed_copy_row copy current (packedRowIndex k) width row) =
        (do let raw ← packedComputeRow width.val zero.val one.val left.val right.val
            if cap : raw.length ≤ Usize.max then
              statement.packed_copy_row copy current (packedRowIndex k) width ⟨raw,cap⟩
            else fail .panic) := by
      obtain ⟨row, ran, _⟩ := packed_matrix_fold_vector_exact copy copyStep width zero one left right
        positive zeroSquare oneSquare
      have words := packed_matrix_fold_vector_refines_row copy copyStep width zero one left right
        positive zeroSquare oneSquare
      simp only [ran, bind_tc_ok] at words
      simp only [ran, ← words, bind_tc_ok, dite_eq_left row.property]
      rfl
    change _ = (do
      let current ← packedLivePrefix copy width zero.val one.val initial k
      let words ← (do
        let left ← statement.packed_at current (packedRowIndex (2 * k)) width
        let right ← statement.packed_at current (packedRowIndex (2 * k + 1)) width
        packedComputeRow width.val zero.val one.val left.val right.val)
      if cap : words.length ≤ Usize.max then
        statement.packed_copy_row copy current (packedRowIndex k) width ⟨words, cap⟩
      else fail .panic)
    simp only [packedLivePrefixWithMatrix, ih, bind_assoc_eq, rowWrite]

/-- The packed fold runs the same extracted matrix update in each
dispatch branch. A constant row is computed once and copied throughout. -/
def packedDispatchedFoldWithMatrix (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (rows width : Std.Usize) (zero one initial : Slice Std.U64) : Result (Slice Std.U64) := do
  let constant ← (List.range rows.val).allM (fun i => claim_compare.constant_cell
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    (packedChunk initial width.val i) (packedChunk initial width.val 0))
  if constant then
    let lanes := packedChunk initial width.val 0
    let row ← packedMatrixFoldVector copy copyStep width zero one lanes lanes
    packedNextBuffer copy width initial (List.replicate (rows.val / 2) row)
  else
    let retained ← statement.packed_remaining initial
    let updated ← packedLivePrefixWithMatrix copy copyStep width zero one initial (rows.val / 2)
    ok (packedTruncatedView updated retained)

theorem packed_dispatched_fold_with_matrix_exact
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (rows width : Std.Usize) (zero one initial : Slice Std.U64)
    (positive : 0 < width.val)
    (zeroSquare : zero.length = width.val * width.val)
    (oneSquare : one.length = width.val * width.val) :
    packedDispatchedFoldWithMatrix copy copyStep rows width zero one initial =
      packedDispatchedFold copy rows width zero.val one.val initial := by
  simp only [packedDispatchedFoldWithMatrix, packedDispatchedFold, packedLiveFold, packedConstantFold,
    packedLivePrefixWithMatrix_exact copy copyStep width zero one initial positive zeroSquare oneSquare]
  let lanes := packedChunk initial width.val 0
  have words := packed_matrix_fold_vector_refines_row copy copyStep width zero one lanes lanes
    positive zeroSquare oneSquare
  have constantBranch :
      (do let row ← packedMatrixFoldVector copy copyStep width zero one lanes lanes
          packedNextBuffer copy width initial (List.replicate (rows.val / 2) row)) =
      (do let raw ← packedComputeRow width.val zero.val one.val lanes.val lanes.val
          if cap : raw.length ≤ Usize.max then
            packedNextBuffer copy width initial (List.replicate (rows.val / 2) ⟨raw, cap⟩)
          else fail .panic) := by
    obtain ⟨row, ran, _⟩ := packed_matrix_fold_vector_exact copy copyStep width zero one lanes lanes
      positive zeroSquare oneSquare
    simp only [ran, bind_tc_ok] at words
    simp only [ran, ← words, bind_tc_ok, dite_eq_left row.property]
    rfl
  rw [constantBranch]

end HasteBootsExtractedStatement
