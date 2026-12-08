theorem shake_lane.copy_lane_exact (out : Slice U8) (word : U64) (fits : out.length ≤ 8) :
    ∃ result, copy_lane out word = .ok result ∧
      result.val = (core.num.U64.to_le_bytes word).val.slice 0 out.length := by
  let encoded := core.num.U64.to_le_bytes word
  let range : core.ops.range.RangeTo Usize := { «end» := Slice.len out }
  have bound : range.end ≤ encoded.to_slice.length := by
    change out.length ≤ encoded.val.length
    rw [Array.length_eq]
    exact fits
  obtain ⟨part, cut, contents, size⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec range encoded.to_slice bound)
  obtain ⟨result, copy, rfl⟩ := WP.spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out part (by simpa [range] using size.symm))
  refine ⟨result, ?_, ?_⟩
  · unfold copy_lane
    simp only [lift, bind_tc_ok, Array.index_SliceIndexRangeToUsizeSlice]
    change (do
      let part ← core.slice.index.SliceIndexRangeToUsizeSlice.index range encoded.to_slice
      core.slice.Slice.copy_from_slice core.marker.CopyU8 out part) = .ok result
    rw [cut, bind_tc_ok, copy]
  · exact contents

/-- The lane-copy expression overwrites a complete eight-byte chunk. -/
theorem shake_lane.copy_lane_full (out : Slice U8) (word : U64) (width : out.length = 8) :
    ∃ result, copy_lane out word = .ok result ∧
      result.val = (core.num.U64.to_le_bytes word).val := by
  obtain ⟨result, success, contents⟩ := copy_lane_exact out word width.le
  refine ⟨result, success, ?_⟩
  rw [contents, width, List.slice, List.drop_zero, Nat.sub_zero]
  apply List.take_of_length_le
  exact (Array.length_eq (core.num.U64.to_le_bytes word)).le

/-- Run the extracted copy for each pair in the ordered chunk/lane zip.
For full chunks the resulting list contains exactly the serialized lanes. -/
theorem shake_lane.copy_full_chunks (chunks : List (Slice U8)) (lanes : List U64)
    (same : chunks.length = lanes.length) (width : ∀ chunk ∈ chunks, chunk.length = 8) :
    ∃ result, (chunks.zip lanes).mapM (fun pair => copy_lane pair.1 pair.2) = .ok result ∧
      result.map (fun chunk => chunk.val) = lanes.map (fun lane => (core.num.U64.to_le_bytes lane).val) := by
  induction chunks generalizing lanes with
  | nil =>
    cases lanes with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons lane lanes => simp at same
  | cons chunk chunks ih =>
    cases lanes with
    | nil => simp at same
    | cons lane lanes =>
      have tailLength : chunks.length = lanes.length := by simpa using same
      obtain ⟨first, firstOk, firstBytes⟩ := copy_lane_full chunk lane (width chunk (by simp))
      obtain ⟨rest, restOk, restBytes⟩ := ih lanes tailLength (by
        intro next present
        exact width next (List.mem_cons_of_mem _ present))
      refine ⟨first :: rest, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.mapM_cons, firstOk, restOk, bind_tc_ok, pure]
      · simp only [List.map_cons, firstBytes, restBytes]

/-- The specialized Rust zip pairs the 17 eight-byte mutable chunks with
the first 17 lanes. Each chunk is in bounds and disjoint from later chunks. -/
theorem shake_lane.rate_chunk_bounds (index : Fin 17) :
    8 * index.val + 8 ≤ 136 ∧ min (136 - 8 * index.val) 8 = 8 ∧
      ∀ later : Fin 17, index.val < later.val → 8 * index.val + 8 ≤ 8 * later.val := by
  have valid := index.isLt
  refine ⟨by omega, Nat.min_eq_right (by omega), ?_⟩
  intro later after
  omega

theorem shake_lane.rate_chunk_cover (position : Fin 136) :
    ∃! index : Fin 17, 8 * index.val ≤ position.val ∧ position.val < 8 * index.val + 8 := by
  have valid := position.isLt
  refine ⟨⟨position.val / 8, by omega⟩, ?_, ?_⟩
  · change 8 * (position.val / 8) ≤ position.val ∧ position.val < 8 * (position.val / 8) + 8
    omega
  · intro index inside
    apply Fin.ext
    change index.val = position.val / 8
    omega

/-- Value view of the unchecked mutable chunk at the specialized zip index.
The source uses a minimum for the last chunk, which is full at this rate. -/
def shake_lane.rateChunk (out : Slice U8) (index : Fin 17) : Slice U8 :=
  ⟨out.val.slice (8 * index.val) (8 * index.val + 8),
    (List.slice_length_le _ _ _).trans out.property⟩

theorem shake_lane.rate_chunk_length (out : Slice U8) (size : out.length = 136)
    (index : Fin 17) : (rateChunk out index).length = 8 := by
  change (out.val.slice (8 * index.val) (8 * index.val + 8)).length = 8
  rw [List.slice_length]
  change out.val.length = 136 at size
  rw [size, Nat.add_sub_cancel_left]
  exact (rate_chunk_bounds index).2.1
