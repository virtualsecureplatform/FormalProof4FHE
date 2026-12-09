namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private theorem write_matrix_identity_diagonal_loop_unfold {T F : Type}
    (call : core.ops.function.Fn F Unit T) (output : Slice T) (width : Std.Usize) (one : F) (index : Std.Usize) :
    statement.write_matrix_identity_diagonal_loop call output width one index =
      match statement.write_matrix_identity_diagonal_loop.body call width one output index with
      | ok (.cont (updated, next)) =>
        statement.write_matrix_identity_diagonal_loop call updated width one next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.write_matrix_identity_diagonal_loop
  rw [loop]
  dsimp only
  cases statement.write_matrix_identity_diagonal_loop.body call width one output index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private theorem gold_identity_diagonal_exact {F : Type} (copy : core.marker.Copy Std.U64)
    (call : core.ops.function.Fn F Unit Std.U64) (output : Slice Std.U64)
    (width : Std.Usize) (one : F) (oneAt : call.call one () = ok 1#u64)
    (zeros : output.val = List.replicate (width.val * width.val) 0#u64) :
    ∃ finished, statement.write_matrix_identity_diagonal copy call output width one = ok finished ∧
      finished.val.length = width.val * width.val ∧
      ∀ row column : Fin width.val, finished.val[row.val * width.val + column.val]? =
        some (if row = column then 1#u64 else 0#u64) := by
  have outputSize : output.val.length = width.val * width.val := by rw [zeros, List.length_replicate]
  have room : width.val * width.val ≤ Std.Usize.max := outputSize ▸ output.length_ineq
  have traverse (remaining : Nat) (current : Slice Std.U64) (index : Std.Usize)
      (bound : index.val ≤ width.val) (count : width.val - index.val = remaining)
      (lengthAt : current.val.length = width.val * width.val)
      (written : ∀ row column : Fin width.val, current.val[row.val * width.val + column.val]? =
        some (if row = column ∧ row.val < index.val then 1#u64 else 0#u64)) :
      ∃ finished, statement.write_matrix_identity_diagonal_loop call current width one index = ok finished ∧
        finished.val.length = width.val * width.val ∧
        ∀ row column : Fin width.val, finished.val[row.val * width.val + column.val]? =
          some (if row = column then 1#u64 else 0#u64) := by
    induction remaining generalizing current index with
    | zero =>
      have done : index.val = width.val := by omega
      have inactive : ¬ index < width := by change ¬ index.val < width.val; omega
      refine ⟨current, ?_, lengthAt, ?_⟩
      · rw [write_matrix_identity_diagonal_loop_unfold]
        simp only [statement.write_matrix_identity_diagonal_loop.body, ite_eq_right inactive]
      · intro row column
        simpa only [done, row.isLt, and_true] using written row column
    | succ remaining ih =>
      have inside : index.val < width.val := by omega
      have active : index < width := inside
      let diagonal : Fin width.val := ⟨index.val, inside⟩
      have diagonalFits := NativeGoldMatrixMeaning.address_bound width.val diagonal diagonal
      change index.val * width.val + index.val < width.val * width.val at diagonalFits
      obtain ⟨start, multiplied, startAt⟩ := WP.spec_imp_exists
        (Usize.mul_spec (x := index) (y := width) (by omega))
      obtain ⟨slot, added, slotAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := start) (y := index) (by omega))
      have slotFits : slot.val < current.val.length := by omega
      obtain ⟨_, wrote, rfl⟩ := WP.spec_imp_exists (Slice.update_spec current slot 1#u64 slotFits)
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      change next.val = index.val + 1 at nextAt
      have nextWords (row column : Fin width.val) :
          (current.set slot 1#u64).val[row.val * width.val + column.val]? =
            some (if row = column ∧ row.val < next.val then 1#u64 else 0#u64) := by
        have equal : slot.val = row.val * width.val + column.val ↔
            row = column ∧ row.val = index.val := by
          have addr : slot.val = index.val * width.val + index.val := by omega
          rw [addr, NativeGoldMatrixFill.address_eq_iff width.val index.val row.val index.val column.val
            inside column.isLt]
          constructor
          · intro h
            exact ⟨Fin.ext (h.1.symm.trans h.2), h.1.symm⟩
          · rintro ⟨rfl, same⟩
            exact ⟨same.symm, same.symm⟩
        rw [Slice.set_val_eq, List.getElem?_set]
        by_cases here : slot.val = row.val * width.val + column.val
        · obtain ⟨same, atRow⟩ := equal.mp here
          have before : row.val < next.val := by omega
          rw [ite_eq_left here, ite_eq_left slotFits, ite_eq_left ⟨same, before⟩]
        · rw [ite_eq_right here, written]
          have before : (row = column ∧ row.val < next.val) ↔ (row = column ∧ row.val < index.val) := by
            constructor
            · rintro ⟨same, bound⟩
              have different : row.val ≠ index.val := fun h => here (equal.mpr ⟨same,h⟩)
              exact ⟨same, by omega⟩
            · rintro ⟨same, bound⟩
              exact ⟨same, by omega⟩
          simp only [before]
      obtain ⟨finished, ran, size, words⟩ := ih (current.set slot 1#u64) next (by omega) (by omega)
        (by simpa only [Slice.set_val_eq, List.length_set] using lengthAt) nextWords
      refine ⟨finished, ?_, size, words⟩
      rw [write_matrix_identity_diagonal_loop_unfold]
      simp only [statement.write_matrix_identity_diagonal_loop.body, ite_eq_left active, oneAt,
        multiplied, added, wrote, advanced, bind_tc_ok, ran]
  simpa only [statement.write_matrix_identity_diagonal] using
    traverse width.val output 0#usize (by simp) (by simp) outputSize (by
      intro row column
      have fits := NativeGoldMatrixMeaning.address_bound width.val row column
      simp [zeros, fits])

/-- The extracted allocator and diagonal traversal produce the exact raw
identity used by the ordered matrix weight model. -/
theorem gold_matrix_identity_values_exact {Z O : Type}
    (copy : core.marker.Copy Std.U64) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zeroCall : core.ops.function.FnOnce Z Unit Std.U64) (oneCall : core.ops.function.Fn O Unit Std.U64)
    (zero : Z) (one : O) (width : Std.Usize)
    (zeroAt : zeroCall.call_once zero () = ok 0#u64) (oneAt : oneCall.call one () = ok 1#u64)
    (fits : width.val * width.val ≤ Std.Usize.max) :
    ∃ values, statement.matrix_identity_values copy zeroCall oneCall width zero one = ok (some values) ∧
      values.val.map (fun word => word.bv.toFin) = (NativeGoldMatrixWeights.identity width.val).values := by
  have spec := Usize.checked_mul_bv_spec width width
  cases checked : Usize.checked_mul width width with
  | none =>
    rw [checked] at spec
    omega
  | some size =>
    rw [checked] at spec
    obtain ⟨initial, allocated, wordsAt, _⟩ := WP.spec_imp_exists
      (alloc.vec.from_elem_spec copy.cloneInst 0#u64 size cloneZero)
    let buffer : Slice Std.U64 := ⟨initial.val, initial.property⟩
    have bufferAt : buffer.val = List.replicate (width.val * width.val) 0#u64 :=
      wordsAt.trans (congrArg (fun count => List.replicate count 0#u64) spec.2.1)
    obtain ⟨finished, ran, lengthAt, words⟩ :=
      gold_identity_diagonal_exact copy oneCall buffer width one oneAt bufferAt
    refine ⟨⟨finished.val, finished.property⟩, ?_, ?_⟩
    · simp only [statement.matrix_identity_values, checked, zeroAt, allocated, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      change (do
        let s ← statement.write_matrix_identity_diagonal copy oneCall buffer width one
        ok (some (⟨s.val, s.property⟩ : alloc.vec.Vec Std.U64))) =
          ok (some (⟨finished.val, finished.property⟩ : alloc.vec.Vec Std.U64))
      simp only [ran, bind_tc_ok]
    · let entry : Nat → Nat → NativeFieldRepresentation.GoldWord :=
        fun row column => if row = column then 1 else 0
      change finished.val.map (fun word => word.bv.toFin) =
        NativeGoldMatrixFill.fill width.val width.val width.val entry
      apply List.ext_getElem?
      intro index
      rw [List.getElem?_map]
      by_cases inside : index < width.val * width.val
      · let coordinate : Fin width.val × Fin width.val := finProdFinEquiv.symm ⟨index, inside⟩
        have address : coordinate.1.val * width.val + coordinate.2.val = index := by
          have got := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨index, inside⟩ : Fin (width.val * width.val)))
          change coordinate.2.val + width.val * coordinate.1.val = index at got
          simpa only [Nat.mul_comm width.val coordinate.1.val, Nat.add_comm] using got
        rw [← address, words, List.getElem?_eq_getElem (by rw [NativeGoldMatrixFill.fill_length]; omega),
          NativeGoldMatrixFill.fill_get _ _ _ _ (Nat.le_refl _) (Nat.le_refl _)]
        by_cases same : coordinate.1 = coordinate.2
        · simp [same, coordinate.2.isLt, entry]
          rfl
        · have distinct : coordinate.1.val ≠ coordinate.2.val := fun equal => same (Fin.ext equal)
          simp [same, distinct, coordinate.1.isLt, coordinate.2.isLt, entry]
      · rw [List.getElem?_eq_none (by rw [lengthAt]; omega),
          List.getElem?_eq_none (by rw [NativeGoldMatrixFill.fill_length]; omega)]
        rfl

end HasteBootsExtractedStatement
