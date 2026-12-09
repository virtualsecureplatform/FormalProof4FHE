namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Compute the output vector shared by the constant-lane and general
branches of the packed Rust fold. -/
def packedMatrixFoldVector (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width : Std.Usize) (zero one left right : Slice Std.U64) : Result (Slice Std.U64) := do
  let initial ← alloc.vec.from_elem core.clone.CloneU64 0#u64 width
  let first ← statement.packed_matrix_accumulate copy copyStep (rowAccumulateCallback singleDotStep)
    zero left (alloc.vec.Vec.deref initial) width ()
  statement.packed_matrix_accumulate copy copyStep (rowAccumulateCallback singleDotStep)
    one right first width ()

open FormalProof4FHE.HasteBoots in
/-- Both extracted matrix updates, in their native order, return exactly
the packed fold's combined word vector. -/
theorem packed_matrix_fold_vector_exact (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width : Std.Usize) (zero one left right : Slice Std.U64)
    (positive : 0 < width.val)
    (zeroSquare : zero.length = width.val * width.val)
    (oneSquare : one.length = width.val * width.val) :
    ∃ output, packedMatrixFoldVector copy copyStep width zero one left right = ok output ∧
      output.val.map wireWord = NativeGoldPackedFold.combine width.val
        (packedRawPair width (zero.val, one.val)) (left.val.map wireWord) (right.val.map wireWord) := by
  obtain ⟨initial, allocated, initialWords, initialLength⟩ := WP.spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 width rfl)
  let start := alloc.vec.Vec.deref initial
  have startWidth : start.length = width.val := initialLength
  obtain ⟨first, ranFirst, firstLength, firstAt⟩ :=
    packed_matrix_accumulate_exact copy copyStep zero left start width positive zeroSquare startWidth
  obtain ⟨out, ranLast, lastLength, lastAt⟩ :=
    packed_matrix_accumulate_exact copy copyStep one right first width positive oneSquare (firstLength.trans startWidth)
  have firstWidth := firstLength.trans startWidth
  have outWidth := lastLength.trans firstWidth
  change statement.packed_matrix_accumulate copy copyStep (rowAccumulateCallback singleDotStep)
    zero left (alloc.vec.Vec.deref initial) width () = ok first at ranFirst
  refine ⟨out, by simp only [packedMatrixFoldVector, allocated, bind_tc_ok, ranFirst, ranLast], ?_⟩
  apply List.ext_getElem?
  intro j
  by_cases inside : j < width.val
  · have startAt : j < start.val.length := by change j < start.length; rwa [startWidth]
    have inputZero : start.val[j] = 0#u64 := by
      have firstWord : start.val[j]? = some (0#u64) := by
        change initial.val[j]? = _
        rw [initialWords]
        simp [inside]
      rw [List.getElem?_eq_getElem startAt] at firstWord
      exact Option.some.inj firstWord
    have firstBound : j < first.val.length := by change j < first.length; rwa [firstWidth]
    obtain ⟨mid, midAt, ranMid⟩ := firstAt j startAt
    have middle : first.val[j] = mid := by
      rw [List.getElem?_eq_getElem firstBound] at midAt
      exact Option.some.inj midAt
    obtain ⟨word, wordAt, ranWord⟩ := lastAt j firstBound
    rw [inputZero] at ranMid
    rw [middle] at ranWord
    let lane : Fin width.val := ⟨j, inside⟩
    let pair := packedRawPair width (zero.val, one.val)
    let zeroRow := zero.val.slice (j * width.val) ((j + 1) * width.val)
    let oneRow := one.val.slice (j * width.val) ((j + 1) * width.val)
    have zeroAt : zeroRow.map wireWord = NativeGoldMatrix.row pair.zero lane.val := by
      simp [zeroRow, pair, lane, packedRawPair, NativeGoldMatrix.row, List.slice, Nat.succ_mul]
    have oneAt : oneRow.map wireWord = NativeGoldMatrix.row pair.one lane.val := by
      simp [oneRow, pair, lane, packedRawPair, NativeGoldMatrix.row, List.slice, Nat.succ_mul]
    obtain ⟨computed, ran, value⟩ :=
      packed_fold_lane_exact width.val pair left.val right.val zeroRow oneRow lane zeroAt oneAt
    change (do let first ← packedRowAccumulate zeroRow left.val 0#u64
               packedRowAccumulate oneRow right.val first) = ok computed at ran
    rw [show packedRowAccumulate zeroRow left.val 0#u64 = ok mid from ranMid, bind_tc_ok,
      show packedRowAccumulate oneRow right.val mid = ok word from ranWord] at ran
    cases Result.ok.inj ran
    have bound : j < (NativeGoldPackedFold.combine width.val pair (left.val.map wireWord) (right.val.map wireWord)).length := by
      rw [NativeGoldPackedFold.combine_length]
      exact inside
    change (out.val.map wireWord)[j]? =
      (NativeGoldPackedFold.combine width.val pair (left.val.map wireWord) (right.val.map wireWord))[j]?
    rw [List.getElem?_map, wordAt, Option.map_some, List.getElem?_eq_getElem bound]
    exact congrArg some value
  · have outside : (out.val.map wireWord).length ≤ j := by
      rw [List.length_map]
      change out.length ≤ j
      rw [outWidth]
      exact Nat.le_of_not_gt inside
    rw [List.getElem?_eq_none outside, List.getElem?_eq_none (by
      rw [NativeGoldPackedFold.combine_length]
      exact Nat.le_of_not_gt inside)]

/-- The extracted double matrix update is interchangeable with the row
operation used in the verified constant and general packed folds. -/
theorem packed_matrix_fold_vector_refines_row (copy : core.marker.Copy Std.U64)
    (copyStep : core.marker.Copy Unit) (width : Std.Usize) (zero one left right : Slice Std.U64)
    (positive : 0 < width.val)
    (zeroSquare : zero.length = width.val * width.val)
    (oneSquare : one.length = width.val * width.val) :
    (do let output ← packedMatrixFoldVector copy copyStep width zero one left right
        ok output.val) =
      packedComputeRow width.val zero.val one.val left.val right.val := by
  obtain ⟨output, ran, represented⟩ :=
    packed_matrix_fold_vector_exact copy copyStep width zero one left right positive zeroSquare oneSquare
  obtain ⟨words, modeled, raw⟩ := packed_compute_row_exact width.val
    (packedRawPair width (zero.val, one.val)) zero.val one.val left.val right.val rfl rfl rfl rfl
  have injective : Function.Injective wireWord := fun _ _ h =>
    UScalar.eq_of_val_eq (congrArg Fin.val h)
  have outputAt := (List.map_injective_iff.mpr injective) (represented.trans raw.symm)
  rw [ran, bind_tc_ok, modeled, outputAt]

end HasteBootsExtractedStatement
