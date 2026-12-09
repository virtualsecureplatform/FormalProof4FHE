namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots NativeGoldMatrixProductLoop

private theorem matrix_product_accumulate_coefficients_loop_unfold
    (copy : core.marker.Copy Std.U64) (left right output : Slice Std.U64)
    (width outputStart shared : Std.Usize) :
    statement.matrix_product_accumulate_coefficients_loop copy goldMatrixProductAccumulate
        left right output width outputStart () shared =
      match statement.matrix_product_accumulate_coefficients_loop.body copy goldMatrixProductAccumulate
          left right width outputStart () output shared with
      | ok (.cont (updated, next)) =>
        statement.matrix_product_accumulate_coefficients_loop copy goldMatrixProductAccumulate
          left right updated width outputStart () next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.matrix_product_accumulate_coefficients_loop
  rw [loop]
  dsimp only
  cases statement.matrix_product_accumulate_coefficients_loop.body copy goldMatrixProductAccumulate
      left right width outputStart () output shared with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted Rust loop visits the shared dimension in ascending order,
accumulating the exact raw Goldilocks payload for one output row. -/
theorem gold_matrix_product_cLoop_exact
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (left right output : Slice Std.U64) (width outputStart : Std.Usize)
    (leftState rightState outState : State width.val) (a : Fin width.val)
    (leftAt : left.val.map (fun word => word.bv.toFin) = flatten leftState)
    (rightAt : right.val.map (fun word => word.bv.toFin) = flatten rightState)
    (outputAt : output.val.map (fun word => word.bv.toFin) = flatten outState)
    (outputStartAt : outputStart.val = a.val * width.val) :
    ∃ finished, statement.matrix_product_accumulate_coefficients copy copyOp goldMatrixProductAccumulate
        left right output width outputStart () = ok finished ∧
      finished.val.map (fun word => word.bv.toFin) =
        flatten (cLoop leftState rightState a width.val (Nat.le_refl _) outState) := by
  have leftLength : left.val.length = width.val * width.val := by
    rw [← List.length_map (f := fun (word : Std.U64) => word.bv.toFin), leftAt, flatten_length]
  have leftRoom := left.length_ineq
  change left.val.length ≤ Std.Usize.max at leftRoom
  have rowExtent : outputStart.val + width.val ≤ left.val.length := by
    rw [outputStartAt, leftLength]
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt a.isLt)
  have stateAt (x y : Nat) (hx : x ≤ width.val) (hy : y ≤ width.val) (same : x = y) :
      cLoop leftState rightState a x hx outState = cLoop leftState rightState a y hy outState := by
    subst y
    rfl
  have traverse (remaining : Nat) (current : Slice Std.U64) (shared : Std.Usize)
      (bound : shared.val ≤ width.val) (count : width.val - shared.val = remaining)
      (invariant : current.val.map (fun word => word.bv.toFin) =
        flatten (cLoop leftState rightState a shared.val bound outState)) :
      ∃ finished, statement.matrix_product_accumulate_coefficients_loop copy goldMatrixProductAccumulate
          left right current width outputStart () shared = ok finished ∧
        finished.val.map (fun word => word.bv.toFin) =
          flatten (cLoop leftState rightState a width.val (Nat.le_refl _) outState) := by
    induction remaining generalizing current shared with
    | zero =>
      have inactive : ¬ shared < width := by change ¬ shared.val < width.val; omega
      have done : shared.val = width.val := by omega
      refine ⟨current, ?_, ?_⟩
      · rw [matrix_product_accumulate_coefficients_loop_unfold]
        simp only [statement.matrix_product_accumulate_coefficients_loop.body, ite_eq_right inactive]
      · exact invariant.trans (congrArg flatten (stateAt _ _ bound (Nat.le_refl _) done))
    | succ remaining ih =>
      have inside : shared.val < width.val := by omega
      have active : shared < width := inside
      let c : Fin width.val := ⟨shared.val, inside⟩
      obtain ⟨rightStart, multiplied, rightStartAt⟩ := WP.spec_imp_exists
        (Usize.mul_spec (x := shared) (y := width) (by
          have limit := Nat.mul_le_mul_right width.val bound
          omega))
      obtain ⟨slot, added, slotAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := outputStart) (y := shared) (by omega))
      have slotFits : slot.val < left.val.length := by omega
      obtain ⟨coefficient, read, readAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec left slot slotFits)
      have coefficientAt : coefficient.bv.toFin = leftState a c := by
        have word := congrArg (fun words : List NativeFieldRepresentation.GoldWord => words[slot.val]?) leftAt
        have address : slot.val = a.val * width.val + c.val := by
          simpa only [outputStartAt, c] using slotAt
        rw [List.getElem?_map, List.getElem?_eq_getElem slotFits, ← readAt, address,
          List.getElem?_eq_getElem (by rw [flatten_length]; exact NativeGoldMatrixMeaning.address_bound width.val a c),
          flatten_get] at word
        exact Option.some.inj word
      obtain ⟨updated, accumulated, words⟩ :=
        gold_matrix_product_bLoop_exact copy right current width rightStart outputStart coefficient
          leftState rightState (cLoop leftState rightState a shared.val bound outState) a c
          rightAt invariant rightStartAt outputStartAt coefficientAt
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := shared) (y := 1#usize) (by scalar_tac))
      change next.val = shared.val + 1 at nextAt
      have nextBound : next.val ≤ width.val := by omega
      have nextInvariant : updated.val.map (fun word => word.bv.toFin) =
          flatten (cLoop leftState rightState a next.val nextBound outState) := by
        rw [stateAt next.val (shared.val + 1) nextBound (by omega) nextAt]
        exact words
      obtain ⟨finished, ran, result⟩ := ih updated next nextBound (by omega) nextInvariant
      refine ⟨finished, ?_, result⟩
      rw [matrix_product_accumulate_coefficients_loop_unfold]
      simp only [statement.matrix_product_accumulate_coefficients_loop.body, ite_eq_left active,
        multiplied, added, read, accumulated, advanced, bind_tc_ok, ran]
  simpa only [statement.matrix_product_accumulate_coefficients] using
    traverse width.val output 0#usize (by simp) (by simp) outputAt

end HasteBootsExtractedStatement
