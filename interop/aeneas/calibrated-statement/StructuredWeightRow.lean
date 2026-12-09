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

/-- A write to one lane and left cell preserves the address of every
channel belonging to a different lane or left cell. -/
theorem structured_weight_blocks_disjoint (width cells : Nat)
    (lane otherLane : Fin width) (left otherLeft : Fin cells) (channel : Fin width)
    (different : lane ≠ otherLane ∨ left ≠ otherLeft) :
    otherLane.val * (cells * width) + otherLeft.val * width + channel.val <
        lane.val * (cells * width) + left.val * width ∨
      lane.val * (cells * width) + left.val * width + width ≤
        otherLane.val * (cells * width) + otherLeft.val * width + channel.val := by
  have leftExtent := Nat.mul_le_mul_right width (Nat.succ_le_of_lt left.isLt)
  have otherExtent := Nat.mul_le_mul_right width (Nat.succ_le_of_lt otherLeft.isLt)
  rw [Nat.succ_mul] at leftExtent otherExtent
  have channelIn := channel.isLt
  rcases lt_trichotomy otherLane.val lane.val with earlier | same | later
  · have before := Nat.mul_le_mul_right (cells * width) (Nat.succ_le_of_lt earlier)
    rw [Nat.succ_mul] at before
    omega
  · have sameStart := congrArg (fun a => a * (cells * width)) same
    have distinct : otherLeft.val ≠ left.val := by
      intro equal
      rcases different with h | h
      · exact h (Fin.ext same.symm)
      · exact h (Fin.ext equal.symm)
    rcases lt_or_gt_of_ne distinct with earlier | later
    · have before := Nat.mul_le_mul_right width (Nat.succ_le_of_lt earlier)
      rw [Nat.succ_mul] at before
      omega
    · have after := Nat.mul_le_mul_right width (Nat.succ_le_of_lt later)
      rw [Nat.succ_mul] at after
      omega
  · have after := Nat.mul_le_mul_right (cells * width) (Nat.succ_le_of_lt later)
    rw [Nat.succ_mul] at after
    omega

open FormalProof4FHE.HasteBoots in
/-- Correct words at every lane, cell and channel determine the entire
flat buffer, including when the layout has no entries. -/
theorem structured_weight_layout_of_words {T : Type} (output : Slice T) (width : Nat)
    (matrices : List NativeGoldMatrix.Matrix)
    (valid : NativeGoldMatrixWeights.Valid width matrices)
    (decode : T → NativeFieldRepresentation.GoldWord)
    (outputSize : output.val.length = width * (matrices.length * width))
    (words : ∀ (lane : Fin width) (left : Fin matrices.length) (channel : Fin width),
      (output.val[lane.val * (matrices.length * width) + left.val * width + channel.val]?).map decode =
        (NativeGoldPcsArithmetic.layout width matrices)[lane.val * (matrices.length * width) + left.val * width + channel.val]?) :
    output.val.map decode = NativeGoldPcsArithmetic.layout width matrices := by
  apply List.ext_getElem?
  intro index
  rw [List.getElem?_map]
  have layoutSize := NativeGoldPcsArithmetic.layout_length width matrices valid
  by_cases inside : index < output.val.length
  · let rows := matrices.length * width
    have extent : index < width * rows := inside.trans_eq outputSize
    have widthPos : 0 < width := by
      by_contra! zero
      have : width = 0 := by omega
      simp [this] at extent
    have rowsPos : 0 < rows := by
      by_contra! zero
      have : rows = 0 := by omega
      simp [this] at extent
    let lane : Fin width := ⟨index / rows, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using extent)⟩
    have offset := Nat.mod_lt index rowsPos
    let left : Fin matrices.length :=
      ⟨index % rows / width, Nat.div_lt_of_lt_mul (by simpa [rows, Nat.mul_comm] using offset)⟩
    let channel : Fin width := ⟨index % rows % width, Nat.mod_lt _ widthPos⟩
    have address : lane.val * rows + left.val * width + channel.val = index := by
      dsimp only [lane, left, channel]
      rw [Nat.add_assoc, Nat.mul_comm (_ / width), Nat.div_add_mod,
        Nat.mul_comm (_ / rows), Nat.div_add_mod]
    have word := words lane left channel
    change (output.val[lane.val * rows + left.val * width + channel.val]?).map decode =
      (NativeGoldPcsArithmetic.layout width matrices)[lane.val * rows + left.val * width + channel.val]? at word
    rwa [address] at word
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

private theorem copy_structured_weight_matrix_loop_unfold {T : Type} (copy : core.marker.Copy T)
    (source output : Slice T) (width rows left lane : Std.Usize) :
    statement.copy_structured_weight_matrix_loop copy source output width rows left lane =
      match statement.copy_structured_weight_matrix_loop.body copy source width rows left output lane with
      | ok (.cont (updated, next)) =>
        statement.copy_structured_weight_matrix_loop copy source updated width rows left next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.copy_structured_weight_matrix_loop
  rw [loop]
  dsimp only
  cases statement.copy_structured_weight_matrix_loop.body copy source width rows left output lane with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

open FormalProof4FHE.HasteBoots in
/-- The extracted lane traversal places every word of one matrix in the
checker layout and preserves all words belonging to the other matrices. -/
theorem production_structured_weight_matrix_exact {T : Type} (copy : core.marker.Copy T)
    (source output : Slice T) (width rows left : Std.Usize)
    (matrices : List NativeGoldMatrix.Matrix) (valid : NativeGoldMatrixWeights.Valid width.val matrices)
    (leftIn : left.val < matrices.length)
    (rowsAt : rows.val = matrices.length * width.val)
    (outputAt : output.val.length = width.val * rows.val)
    (decode : T → NativeFieldRepresentation.GoldWord)
    (sourceAt : source.val.map decode = (matrices.get ⟨left.val, leftIn⟩).values) :
    let address (lane : Fin width.val) (cell : Fin matrices.length) (channel : Fin width.val) :=
      lane.val * rows.val + cell.val * width.val + channel.val
    ∃ finished, statement.copy_structured_weight_matrix copy source output width rows left = ok finished ∧
      finished.val.length = output.val.length ∧
      (∀ lane channel, (finished.val[address lane ⟨left.val, leftIn⟩ channel]?).map decode =
        (NativeGoldPcsArithmetic.layout width.val matrices)[address lane ⟨left.val, leftIn⟩ channel]?) ∧
      ∀ lane cell channel, cell.val ≠ left.val →
        finished.val[address lane cell channel]? = output.val[address lane cell channel]? := by
  let address (lane : Fin width.val) (cell : Fin matrices.length) (channel : Fin width.val) :=
    lane.val * rows.val + cell.val * width.val + channel.val
  let target : Fin matrices.length := ⟨left.val, leftIn⟩
  let correct (buffer : Slice T) (lane channel : Fin width.val) :=
    (buffer.val[address lane target channel]?).map decode =
      (NativeGoldPcsArithmetic.layout width.val matrices)[address lane target channel]?
  let preserved (buffer : Slice T) :=
    ∀ lane cell channel, cell.val ≠ left.val →
      buffer.val[address lane cell channel]? = output.val[address lane cell channel]?
  have traverse (remaining : Nat) (current : Slice T) (slot : Std.Usize)
      (lengthAt : current.val.length = output.val.length)
      (slotBound : slot.val ≤ width.val) (count : width.val - slot.val = remaining)
      (written : ∀ lane : Fin width.val, lane.val < slot.val → ∀ channel, correct current lane channel)
      (outside : preserved current) :
      ∃ finished, statement.copy_structured_weight_matrix_loop copy source current width rows left slot = ok finished ∧
        finished.val.length = output.val.length ∧ (∀ lane channel, correct finished lane channel) ∧
        preserved finished := by
    induction remaining generalizing current slot with
    | zero =>
      have inactive : ¬ slot < width := by change ¬ slot.val < width.val; omega
      refine ⟨current, ?_, lengthAt, fun lane channel => written lane (by have := lane.isLt; omega) channel, outside⟩
      rw [copy_structured_weight_matrix_loop_unfold]
      simp only [statement.copy_structured_weight_matrix_loop.body, ite_eq_right inactive]
    | succ remaining ih =>
      have inside : slot.val < width.val := by omega
      have active : slot < width := inside
      let lane : Fin width.val := ⟨slot.val, inside⟩
      obtain ⟨updated, copied, sameSize, rowWords, unchanged⟩ :=
        production_structured_weight_row_exact copy source current width rows left slot matrices valid
          inside leftIn rowsAt (lengthAt.trans outputAt) decode sourceAt
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      change next.val = slot.val + 1 at nextAt
      have keep (oldLane : Fin width.val) (cell : Fin matrices.length) (channel : Fin width.val)
          (different : lane ≠ oldLane ∨ target ≠ cell) :
          updated.val[address oldLane cell channel]? = current.val[address oldLane cell channel]? := by
        apply unchanged
        simpa only [address, rowsAt, lane, target] using
          structured_weight_blocks_disjoint width.val matrices.length lane oldLane target cell channel different
      have nextWritten (oldLane : Fin width.val) (earlier : oldLane.val < next.val)
          (channel : Fin width.val) : correct updated oldLane channel := by
        by_cases same : lane = oldLane
        · subst oldLane
          exact rowWords channel.val channel.isLt
        · have strict : oldLane.val < slot.val := by
            have different : oldLane.val ≠ slot.val := fun equal => same (Fin.ext equal.symm)
            omega
          unfold correct
          rw [keep oldLane target channel (Or.inl same)]
          exact written oldLane strict channel
      have nextOutside : preserved updated := by
        intro oldLane cell channel different
        rw [keep oldLane cell channel (Or.inr (fun same => different (congrArg Fin.val same.symm)))]
        exact outside oldLane cell channel different
      obtain ⟨finished, ran, size, words, unchanged⟩ := ih updated next (sameSize.trans lengthAt)
        (by omega) (by omega) nextWritten nextOutside
      refine ⟨finished, ?_, size, words, unchanged⟩
      rw [copy_structured_weight_matrix_loop_unfold]
      simp only [statement.copy_structured_weight_matrix_loop.body, ite_eq_left active, copied, advanced, bind_tc_ok, ran]
  simpa only [statement.copy_structured_weight_matrix] using
    traverse width.val output 0#usize rfl (by simp) (by simp)
      (by intro _ h; change _ < 0 at h; omega) (by intro _ _ _ _; rfl)

private theorem copy_structured_weight_buffer_loop_unfold {T M Access : Type} (copy : core.marker.Copy T)
    (access : core.ops.function.Fn Access M (Slice T)) (weights : Slice M)
    (output : Slice T) (width rows : Std.Usize) (values : Access) (left : Std.Usize) :
    statement.copy_structured_weight_buffer_loop copy access weights output width rows values left =
      match statement.copy_structured_weight_buffer_loop.body copy access weights width rows values output left with
      | ok (.cont (updated, next)) =>
        statement.copy_structured_weight_buffer_loop copy access weights updated width rows values next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.copy_structured_weight_buffer_loop
  rw [loop]
  dsimp only
  cases statement.copy_structured_weight_buffer_loop.body copy access weights width rows values output left with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

open FormalProof4FHE.HasteBoots in
/-- The complete extracted layout traversal writes exactly the checker’s flat
word list when the native matrix accessor supplies the model’s raw words. -/
theorem production_structured_weight_buffer_exact {T M Access : Type} (copy : core.marker.Copy T)
    (access : core.ops.function.Fn Access M (Slice T)) (weights : Slice M)
    (output : Slice T) (width rows : Std.Usize) (values : Access)
    (matrices : List NativeGoldMatrix.Matrix) (valid : NativeGoldMatrixWeights.Valid width.val matrices)
    (weightsAt : weights.val.length = matrices.length)
    (rowsAt : rows.val = matrices.length * width.val)
    (outputAt : output.val.length = width.val * rows.val)
    (decode : T → NativeFieldRepresentation.GoldWord)
    (sourceAt : ∀ index : Fin weights.val.length, ∃ source,
      access.call values (weights.val.get index) = ok source ∧
        source.val.map decode = (matrices.get ⟨index.val, index.isLt.trans_eq weightsAt⟩).values) :
    ∃ finished, statement.copy_structured_weight_buffer copy access weights output width rows values = ok finished ∧
      finished.val.map decode = NativeGoldPcsArithmetic.layout width.val matrices := by
  let address (lane : Fin width.val) (cell : Fin matrices.length) (channel : Fin width.val) :=
    lane.val * rows.val + cell.val * width.val + channel.val
  let correct (buffer : Slice T) (cell : Fin matrices.length) (lane channel : Fin width.val) :=
    (buffer.val[address lane cell channel]?).map decode =
      (NativeGoldPcsArithmetic.layout width.val matrices)[address lane cell channel]?
  have traverse (remaining : Nat) (current : Slice T) (left : Std.Usize)
      (lengthAt : current.val.length = output.val.length)
      (leftBound : left.val ≤ weights.val.length) (count : weights.val.length - left.val = remaining)
      (written : ∀ cell : Fin matrices.length, cell.val < left.val → ∀ lane channel, correct current cell lane channel) :
      ∃ finished, statement.copy_structured_weight_buffer_loop copy access weights current width rows values left = ok finished ∧
        finished.val.length = output.val.length ∧ ∀ cell lane channel, correct finished cell lane channel := by
    induction remaining generalizing current left with
    | zero =>
      have inactive : ¬ left < Slice.len weights := by
        change ¬ left.val < weights.val.length
        omega
      refine ⟨current, ?_, lengthAt, fun cell lane channel =>
        written cell (by have := cell.isLt; omega) lane channel⟩
      rw [copy_structured_weight_buffer_loop_unfold]
      simp only [statement.copy_structured_weight_buffer_loop.body, ite_eq_right inactive]
    | succ remaining ih =>
      have inside : left.val < weights.val.length := by omega
      have active : left < Slice.len weights := inside
      have leftIn : left.val < matrices.length := inside.trans_eq weightsAt
      let cell : Fin matrices.length := ⟨left.val, leftIn⟩
      obtain ⟨weight, read, weightAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec weights left inside)
      obtain ⟨source, gotSource, wordsAt⟩ := sourceAt ⟨left.val, inside⟩
      change access.call values (weights.val[left.val]'inside) = ok source at gotSource
      rw [← weightAt] at gotSource
      obtain ⟨updated, copied, sameSize, matrixWords, unchanged⟩ :=
        production_structured_weight_matrix_exact copy source current width rows left matrices valid
          leftIn rowsAt (lengthAt.trans outputAt) decode wordsAt
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := left) (y := 1#usize) (by
          have room := weights.length_ineq
          change weights.val.length ≤ Std.Usize.max at room
          exact (Nat.succ_le_of_lt inside).trans room))
      change next.val = left.val + 1 at nextAt
      have nextWritten (oldCell : Fin matrices.length) (earlier : oldCell.val < next.val)
          (lane channel : Fin width.val) : correct updated oldCell lane channel := by
        by_cases same : oldCell.val = left.val
        · have eqCell : oldCell = cell := Fin.ext same
          subst oldCell
          exact matrixWords lane channel
        · unfold correct
          rw [unchanged lane oldCell channel same]
          exact written oldCell (by omega) lane channel
      obtain ⟨finished, ran, size, words⟩ := ih updated next (sameSize.trans lengthAt)
        (by omega) (by omega) nextWritten
      refine ⟨finished, ?_, size, words⟩
      rw [copy_structured_weight_buffer_loop_unfold]
      simp only [statement.copy_structured_weight_buffer_loop.body, ite_eq_left active, read, gotSource,
        copied, advanced, bind_tc_ok, ran]
  obtain ⟨finished, ran, lengthAt, words⟩ := traverse weights.val.length output 0#usize rfl
    (by simp) (by simp) (by intro _ h; change _ < 0 at h; omega)
  refine ⟨finished, ran, structured_weight_layout_of_words finished width.val matrices valid decode ?_ ?_⟩
  · rw [lengthAt, outputAt, rowsAt]
  · intro lane cell channel
    simpa only [correct, address, rowsAt] using words cell lane channel

end HasteBootsExtractedStatement
