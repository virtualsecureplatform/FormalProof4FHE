namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem copy_response_rows_loop_unfold {T : Type} (copy : core.marker.Copy T)
    (response : Slice T) (cols width : Std.Usize) (values : Slice T) (right start : Std.Usize) :
    response_transpose.copy_response_rows_loop copy response cols width values right start =
      match response_transpose.copy_response_rows_loop.body copy response cols width values right start with
      | ok (.cont (updated, next, offset)) =>
        response_transpose.copy_response_rows_loop copy response cols width updated next offset
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold response_transpose.copy_response_rows_loop
  rw [loop]
  dsimp only
  cases response_transpose.copy_response_rows_loop.body copy response cols width values right start with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The live transpose writes each lane from its lane-major source
address to its right-index-major destination address. -/
theorem copy_response_rows_exact {T : Type} (copy : core.marker.Copy T)
    (response values : Slice T) (cols width : Std.Usize)
    (sourceLength : response.length = width.val * cols.val)
    (destLength : values.length = cols.val * width.val) :
    ∃ packed, response_transpose.copy_response_rows copy response cols width values = ok packed ∧
      packed.length = values.length ∧
      ∀ r < cols.val, ∀ j < width.val,
        packed.val[r * width.val + j]? = response.val[j * cols.val + r]? := by
  have run (n : Nat) (values : Slice T) (right start : Std.Usize)
      (destLength : values.length = cols.val * width.val)
      (rightBound : right.val ≤ cols.val) (remaining : cols.val - right.val = n)
      (offset : start.val = right.val * width.val)
      (copied : ∀ r < right.val, ∀ j < width.val,
        values.val[r * width.val + j]? = response.val[j * cols.val + r]?) :
      ∃ packed, response_transpose.copy_response_rows_loop copy response cols width values right start = ok packed ∧
        packed.length = values.length ∧
        ∀ r < cols.val, ∀ j < width.val,
          packed.val[r * width.val + j]? = response.val[j * cols.val + r]? := by
    induction n generalizing values right start with
    | zero =>
      have done : ¬ right < cols := by
        change ¬ right.val < cols.val
        omega
      refine ⟨values, ?_, rfl, fun r hr j hj => copied r (by omega) j hj⟩
      rw [copy_response_rows_loop_unfold]
      simp only [response_transpose.copy_response_rows_loop.body, ite_eq_right done]
    | succ n ih =>
      have active : right < cols := by change right.val < cols.val; omega
      have fits := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt (show right.val < cols.val by exact active))
      rw [Nat.succ_mul, ← offset, ← destLength] at fits
      have capacity := values.length_ineq
      change values.length ≤ Usize.max at capacity
      obtain ⟨stop, added, stopAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := start) (y := width) (by omega))
      obtain ⟨⟨row, restore⟩, sliced, _, rowSize, restored⟩ := WP.spec_imp_exists
        (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨start, stop⟩ values
          (by change start.val ≤ stop.val; omega) (by change stop.val ≤ values.length; omega))
      change row.length = stop.val - start.val at rowSize
      change ∀ s2, restore s2 = values.setSlice! start.val s2 at restored
      have rowWidth : row.length = width.val := by omega
      obtain ⟨written, copiedRow, writtenSize, writtenAt⟩ :=
        copy_response_row_exact copy response cols right row active (by rw [rowWidth, sourceLength])
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := right) (y := 1#usize) (by scalar_tac))
      have nextValue : next.val = right.val + 1 := nextAt
      have nextOffset : stop.val = next.val * width.val := by rw [nextValue, Nat.succ_mul, ← offset, stopAt]
      have newSize : (restore written).length = values.length := by rw [restored]; simp
      have copiedNext : ∀ r < next.val, ∀ j < width.val,
          (restore written).val[r * width.val + j]? = response.val[j * cols.val + r]? := by
        intro r hr j hj
        rw [restored, Slice.setSlice!_val]
        have writtenWidth : written.length = width.val := writtenSize.trans rowWidth
        by_cases current : r = right.val
        · subst r
          rw [← offset]
          have inRow : start.val ≤ start.val + j ∧
              start.val + j - start.val < written.val.length ∧ start.val + j < values.val.length := by
            change start.val ≤ start.val + j ∧ start.val + j - start.val < written.length ∧
              start.val + j < values.length
            omega
          rw [List.setSlice!_getElem?_middle _ _ _ _ inRow, Nat.add_sub_cancel_left]
          exact writtenAt j (by omega)
        · have prior : r < right.val := by omega
          have before := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt prior)
          rw [Nat.succ_mul, ← offset] at before
          rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega)]
          exact copied r prior j hj
      obtain ⟨packed, ran, size, words⟩ := ih (restore written) next stop
        (by rwa [newSize]) (by omega) (by omega) nextOffset copiedNext
      refine ⟨packed, ?_, size.trans newSize, words⟩
      rw [copy_response_rows_loop_unfold]
      simp only [response_transpose.copy_response_rows_loop.body, ite_eq_left active, added,
        Slice.index_mut_SliceIndexRangeUsizeSliceInst, sliced, copiedRow, advanced, bind_tc_ok, ran]
  exact run cols.val values 0#usize 0#usize destLength (by scalar_tac) (by simp) (by simp) (by simp)

open FormalProof4FHE.HasteBoots in
/-- The concrete Rust transpose supplies exactly the word list consumed by
the packed suffix model. -/
theorem copy_response_rows_model {T : Type} (copy : core.marker.Copy T)
    (response values : Slice T) (cols width : Std.Usize) (project : T → NativeFieldRepresentation.GoldWord)
    (sourceLength : response.length = width.val * cols.val)
    (destLength : values.length = cols.val * width.val) :
    ∃ packed, response_transpose.copy_response_rows copy response cols width values = ok packed ∧
      packed.val.map project = NativeGoldPcsArithmetic.transpose width.val cols.val (response.val.map project) := by
  obtain ⟨packed, ran, size, reads⟩ := copy_response_rows_exact copy response values cols width sourceLength destLength
  refine ⟨packed, ran, List.ext_getElem? ?_⟩
  intro address
  by_cases inside : address < cols.val * width.val
  · let k : Fin (cols.val * width.val) := ⟨address, inside⟩
    let pair := (finProdFinEquiv.symm k : Fin cols.val × Fin width.val)
    have atPair : pair.1.val * width.val + pair.2.val = address :=
      (RowLayout.address pair.1 pair.2).symm.trans (congrArg Fin.val (finProdFinEquiv.apply_symm_apply k))
    rw [← atPair, List.getElem?_map, reads pair.1.val pair.1.isLt pair.2.val pair.2.isLt,
      ← List.getElem?_map]
    let rows := List.ofFn (fun r : Fin cols.val => List.ofFn (fun j : Fin width.val =>
      (response.val.map project)[j.val * cols.val + r.val]?.getD 0))
    have rowRead := encoded_rows_flat_read rows width.val (by
      intro row member
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp member
      simp)
      pair.1.val (by simp [rows]) pair.2.val pair.2.isLt
    change (response.val.map project)[pair.2.val * cols.val + pair.1.val]? =
      rows.flatten[pair.1.val * width.val + pair.2.val]?
    rw [rowRead]
    have sourceAt : pair.2.val * cols.val + pair.1.val < response.val.length := by
      have bound := NativeGoldPcsArithmetic.transpose_address width.val cols.val
        (response.val.map project) (by simpa using sourceLength) pair.1 pair.2
      simpa only [List.length_map] using bound
    simp [rows, List.getElem?_eq_getElem sourceAt, pair.2.isLt]
  · have leftOutside : (packed.val.map project).length ≤ address := by
      rw [List.length_map]
      change packed.length ≤ address
      rw [size, destLength]
      omega
    have rightOutside : (NativeGoldPcsArithmetic.transpose width.val cols.val (response.val.map project)).length ≤ address := by
      simpa only [NativeGoldPcsArithmetic.transpose_length] using Nat.le_of_not_gt inside
    rw [List.getElem?_eq_none leftOutside, List.getElem?_eq_none rightOutside]

end HasteBootsExtractedStatement
