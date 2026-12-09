namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem copy_structured_weight_row_loop_unfold {T : Type} (source output : Slice T)
    (width sourceStart targetStart channel : Std.Usize) :
    statement.copy_structured_weight_row_loop source output width sourceStart targetStart channel =
      match statement.copy_structured_weight_row_loop.body source width sourceStart targetStart output channel with
      | ok (.cont (updated, next)) =>
        statement.copy_structured_weight_row_loop source updated width sourceStart targetStart next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.copy_structured_weight_row_loop
  rw [loop]
  dsimp only
  cases statement.copy_structured_weight_row_loop.body source width sourceStart targetStart output channel with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted inner Rust loop copies the contiguous row without changing
the size of its destination or writing outside the selected block. -/
theorem copy_structured_weight_row_exact {T : Type} (copy : core.marker.Copy T)
    (source output : Slice T) (width rows left lane : Std.Usize)
    (sourceFits : lane.val * width.val + width.val ≤ source.val.length)
    (targetFits : lane.val * rows.val + left.val * width.val + width.val ≤ output.val.length) :
    ∃ finished, statement.copy_structured_weight_row copy source output width rows left lane = ok finished ∧
      finished.val.length = output.val.length ∧
      (∀ channel < width.val,
        finished.val[lane.val * rows.val + left.val * width.val + channel]? =
          source.val[lane.val * width.val + channel]?) ∧
      ∀ index, index < lane.val * rows.val + left.val * width.val ∨
          lane.val * rows.val + left.val * width.val + width.val ≤ index →
        finished.val[index]? = output.val[index]? := by
  have sourceRoom := source.length_ineq
  have targetRoom := output.length_ineq
  change source.val.length ≤ Std.Usize.max at sourceRoom
  change output.val.length ≤ Std.Usize.max at targetRoom
  obtain ⟨sourceStart, sourceMul, sourceAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := lane) (y := width) (by omega))
  obtain ⟨laneStart, laneMul, laneAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := lane) (y := rows) (by omega))
  obtain ⟨cellStart, cellMul, cellAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := left) (y := width) (by omega))
  obtain ⟨targetStart, targetAdd, targetAt⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := laneStart) (y := cellStart) (by
      omega))
  have startAt : targetStart.val = lane.val * rows.val + left.val * width.val := by omega
  have traverse (remaining : Nat) (current : Slice T) (slot : Std.Usize)
      (lengthAt : current.val.length = output.val.length)
      (slotBound : slot.val ≤ width.val) (count : width.val - slot.val = remaining)
      (written : ∀ j < slot.val, current.val[targetStart.val + j]? = source.val[sourceStart.val + j]?)
      (outside : ∀ index, index < targetStart.val ∨ targetStart.val + slot.val ≤ index →
        current.val[index]? = output.val[index]?) :
      ∃ finished, statement.copy_structured_weight_row_loop source current width sourceStart targetStart slot = ok finished ∧
        finished.val.length = output.val.length ∧
        (∀ j < width.val, finished.val[targetStart.val + j]? = source.val[sourceStart.val + j]?) ∧
        ∀ index, index < targetStart.val ∨ targetStart.val + width.val ≤ index →
          finished.val[index]? = output.val[index]? := by
    induction remaining generalizing current slot with
    | zero =>
      have inactive : ¬ slot < width := by change ¬ slot.val < width.val; omega
      refine ⟨current, ?_, lengthAt, fun j inside => written j (by omega), ?_⟩
      · rw [copy_structured_weight_row_loop_unfold]
        simp only [statement.copy_structured_weight_row_loop.body, ite_eq_right inactive]
      · intro index indexOutside
        exact outside index (indexOutside.imp_right (by omega))
    | succ remaining ih =>
      have inside : slot.val < width.val := by omega
      have active : slot < width := inside
      obtain ⟨src, addedSrc, srcAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := sourceStart) (y := slot) (by
          omega))
      have srcFits : src.val < source.val.length := by omega
      obtain ⟨word, read, wordAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec source src srcFits)
      obtain ⟨dst, addedDst, dstAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := targetStart) (y := slot) (by
          omega))
      have dstFits : dst.val < current.val.length := by omega
      obtain ⟨updated, wrote, rfl⟩ := WP.spec_imp_exists (Slice.update_spec current dst word dstFits)
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      change next.val = slot.val + 1 at nextAt
      have nextLength : (current.set dst word).val.length = output.val.length := by
        simpa only [Slice.set_val_eq, List.length_set] using lengthAt
      have nextWritten : ∀ j < next.val,
          (current.set dst word).val[targetStart.val + j]? = source.val[sourceStart.val + j]? := by
        intro j bound
        rw [Slice.set_val_eq, List.getElem?_set]
        by_cases same : j = slot.val
        · subst j
          rw [← dstAt, ← srcAt, List.getElem?_eq_getElem srcFits, ← wordAt]
          simp [dstFits]
        · have other : targetStart.val + j ≠ dst.val := by omega
          simp [Ne.symm other, written j (by omega)]
      have nextOutside : ∀ index, index < targetStart.val ∨ targetStart.val + next.val ≤ index →
          (current.set dst word).val[index]? = output.val[index]? := by
        intro index location
        have other : index ≠ dst.val := by rcases location with h | h <;> omega
        rw [Slice.set_val_eq, List.getElem?_set]
        simp [Ne.symm other, outside index (location.imp_right (by omega))]
      obtain ⟨finished, ran, length, copied, unchanged⟩ := ih (current.set dst word) next
        nextLength (by omega) (by omega) nextWritten nextOutside
      refine ⟨finished, ?_, length, copied, unchanged⟩
      rw [copy_structured_weight_row_loop_unfold]
      simp only [statement.copy_structured_weight_row_loop.body, ite_eq_left active, addedSrc, read,
        addedDst, wrote, advanced, bind_tc_ok, ran]
  obtain ⟨finished, ran, length, copied, unchanged⟩ := traverse width.val output 0#usize rfl
    (by simp) (by simp) (by intro j inside; change j < 0 at inside; omega) (by intro _ _; rfl)
  refine ⟨finished, ?_, length, ?_, ?_⟩
  · simp only [statement.copy_structured_weight_row, sourceMul, laneMul, cellMul, targetAdd, bind_tc_ok, ran]
  · simpa only [startAt, sourceAt] using copied
  · simpa only [startAt] using unchanged

open FormalProof4FHE.HasteBoots in
/-- A production row write puts each original matrix word at the address
used by the batch checker, retaining the raw Goldilocks representation. -/
theorem production_structured_weight_row_exact {T : Type} (copy : core.marker.Copy T)
    (source output : Slice T) (width rows left lane : Std.Usize)
    (matrices : List NativeGoldMatrix.Matrix) (valid : NativeGoldMatrixWeights.Valid width.val matrices)
    (laneIn : lane.val < width.val) (leftIn : left.val < matrices.length)
    (rowsAt : rows.val = matrices.length * width.val)
    (outputAt : output.val.length = width.val * rows.val)
    (decode : T → NativeFieldRepresentation.GoldWord)
    (sourceAt : source.val.map decode = (matrices.get ⟨left.val, leftIn⟩).values) :
    ∃ finished, statement.copy_structured_weight_row copy source output width rows left lane = ok finished ∧
      finished.val.length = output.val.length ∧
      (∀ channel < width.val, (finished.val[lane.val * rows.val + left.val * width.val + channel]?).map decode =
        (NativeGoldPcsArithmetic.layout width.val matrices)[lane.val * rows.val + left.val * width.val + channel]?) ∧
      ∀ index, index < lane.val * rows.val + left.val * width.val ∨
        lane.val * rows.val + left.val * width.val + width.val ≤ index →
        finished.val[index]? = output.val[index]? := by
  let cell : Fin matrices.length := ⟨left.val, leftIn⟩
  have matrixValid := (NativeGoldMatrix.validate_iff _ _).mp (valid _ (List.get_mem matrices cell))
  have sourceLength : source.val.length = width.val * width.val := by
    rw [← List.length_map (f := decode), sourceAt]
    exact matrixValid.2.2.2
  have sourceFits : lane.val * width.val + width.val ≤ source.val.length := by
    have extent := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt laneIn)
    rwa [Nat.succ_mul, ← sourceLength] at extent
  have targetFits : lane.val * rows.val + left.val * width.val + width.val ≤ output.val.length := by
    have cellExtent := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt leftIn)
    have laneExtent := Nat.mul_le_mul_right rows.val (Nat.succ_le_of_lt laneIn)
    rw [Nat.succ_mul, ← rowsAt] at cellExtent
    rw [Nat.succ_mul, ← outputAt] at laneExtent
    omega
  obtain ⟨finished, ran, length, copied, unchanged⟩ :=
    copy_structured_weight_row_exact copy source output width rows left lane sourceFits targetFits
  refine ⟨finished, ran, length, ?_, unchanged⟩
  intro channel inside
  rw [copied channel inside, ← List.getElem?_map, sourceAt, rowsAt]
  exact (NativeGoldWeightLayout.layout_raw_word width.val matrices valid
    ⟨lane.val, laneIn⟩ cell ⟨channel, inside⟩).symm

end HasteBootsExtractedStatement
