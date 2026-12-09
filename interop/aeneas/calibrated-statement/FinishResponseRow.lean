namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem copy_response_row_loop_unfold {T : Type}
    (response : Slice T) (cols right : Std.Usize) (out : Slice T) (lane : Std.Usize) :
    response_transpose.copy_response_row_loop response cols right out lane =
      match response_transpose.copy_response_row_loop.body response cols right out lane with
      | ok (.cont (updated, next)) => response_transpose.copy_response_row_loop response cols right updated next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold response_transpose.copy_response_row_loop
  rw [loop]
  dsimp only
  cases response_transpose.copy_response_row_loop.body response cols right out lane with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The Rust row copy preserves the output extent and writes every lane
from its lane-major address in the response. -/
theorem copy_response_row_exact {T : Type} (copy : core.marker.Copy T)
    (response : Slice T) (cols right : Std.Usize) (out : Slice T)
    (rightAt : right.val < cols.val) (extent : response.length = out.length * cols.val) :
    ∃ packed, response_transpose.copy_response_row copy response cols right out = ok packed ∧
      packed.length = out.length ∧
      ∀ j < out.length, packed.val[j]? = response.val[j * cols.val + right.val]? := by
  have run (n : Nat) (out : Slice T) (lane : Std.Usize)
      (extent : response.length = out.length * cols.val)
      (bound : lane.val ≤ out.length) (remaining : out.length - lane.val = n)
      (copiedPrefix : ∀ j < lane.val, out.val[j]? = response.val[j * cols.val + right.val]?) :
      ∃ packed, response_transpose.copy_response_row_loop response cols right out lane = ok packed ∧
        packed.length = out.length ∧
        ∀ j < out.length, packed.val[j]? = response.val[j * cols.val + right.val]? := by
    induction n generalizing out lane with
    | zero =>
      have done : ¬ lane < Slice.len out := by
        change ¬ lane.val < (Slice.len out).val
        rw [Slice.len_val]
        omega
      refine ⟨out, ?_, rfl, fun j hj => copiedPrefix j (by omega)⟩
      rw [copy_response_row_loop_unfold]
      simp only [response_transpose.copy_response_row_loop.body, ite_eq_right done]
    | succ n ih =>
      have inside : lane.val < out.length := by omega
      have rowFits := Nat.mul_le_mul_right cols.val (Nat.succ_le_of_lt inside)
      rw [Nat.succ_mul, ← extent] at rowFits
      have addressFits : lane.val * cols.val + right.val < response.length := by omega
      change lane.val * cols.val + right.val < response.val.length at addressFits
      have cap := response.length_ineq
      obtain ⟨base, multiplied, baseAt⟩ := WP.spec_imp_exists
        (Usize.mul_spec (x := lane) (y := cols) (by omega))
      obtain ⟨slot, added, slotAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := base) (y := right) (by omega))
      have slotFits : slot.val < response.val.length := by change slot.val < response.length; omega
      obtain ⟨value, read, valueAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec response slot slotFits)
      obtain ⟨updated, wrote, rfl⟩ := WP.spec_imp_exists (Slice.update_spec out lane value inside)
      have room := out.length_ineq
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      have nextValue : next.val = lane.val + 1 := nextAt
      have size : (out.set lane value).length = out.length := by simp
      have updatedPrefix : ∀ j < next.val,
          (out.set lane value).val[j]? = response.val[j * cols.val + right.val]? := by
        intro j hj
        rw [Slice.set_val_eq, List.getElem?_set]
        by_cases same : j = lane.val
        · subst j
          have address : slot.val = lane.val * cols.val + right.val := by omega
          rw [← address, List.getElem?_eq_getElem slotFits, ← valueAt]
          simp [inside]
        · simp [Ne.symm same, copiedPrefix j (by omega)]
      obtain ⟨packed, ran, lengthAt, wordsAt⟩ := ih (out.set lane value) next
        (by rwa [size]) (by rw [size]; omega) (by rw [size]; omega) updatedPrefix
      refine ⟨packed, ?_, lengthAt.trans size, ?_⟩
      · have active : lane < Slice.len out := by
          change lane.val < (Slice.len out).val
          rwa [Slice.len_val]
        rw [copy_response_row_loop_unfold]
        simp only [response_transpose.copy_response_row_loop.body, ite_eq_left active, multiplied, added, read,
          wrote, advanced, bind_tc_ok, ran]
      · intro j hj
        exact wordsAt j (size ▸ hj)
  exact run out.length out 0#usize extent (by scalar_tac) (by simp) (by simp)

end HasteBootsExtractedStatement
