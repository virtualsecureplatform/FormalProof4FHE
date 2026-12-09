namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem batch_decode_atomic_indices_loop_unfold
    (chunks : Slice (Array Std.U8 8#usize)) (domain : Std.Usize)
    (draws : alloc.vec.Vec Std.Usize) (slot : Std.Usize) :
    statement.batch_decode_atomic_indices_loop chunks domain draws slot =
      match statement.batch_decode_atomic_indices_loop.body chunks domain draws slot with
      | ok (.cont (updated, next)) =>
        statement.batch_decode_atomic_indices_loop chunks domain updated next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.batch_decode_atomic_indices_loop
  rw [loop]
  dsimp only
  cases statement.batch_decode_atomic_indices_loop.body chunks domain draws slot with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The native decoder preserves every ordered atomic draw, including repeats. -/
theorem batch_decode_atomic_indices_exact (chunks : Slice (Array Std.U8 8#usize))
    (domain : Std.Usize) (expected : List Std.Usize)
    (decoded : List.Forall₂ (fun bytes draw => statement.batch_atomic_index_word bytes domain = ok draw)
      chunks.val expected) :
    ∃ draws, statement.batch_decode_atomic_indices chunks domain = ok draws ∧ draws.val = expected := by
  have traverse (remaining : Nat) (draws : alloc.vec.Vec Std.Usize) (slot : Std.Usize)
      (count : chunks.val.length - slot.val = remaining) (lengthAt : draws.val.length = slot.val)
      (suffix : List Std.Usize)
      (rel : List.Forall₂ (fun bytes draw => statement.batch_atomic_index_word bytes domain = ok draw)
        (chunks.val.drop slot.val) suffix) :
      ∃ result, statement.batch_decode_atomic_indices_loop chunks domain draws slot = ok result ∧
        result.val = draws.val ++ suffix := by
    induction remaining generalizing draws slot suffix with
    | zero =>
      have done : chunks.val.length ≤ slot.val := by omega
      have inactive : ¬ slot < Slice.len chunks := by
        change ¬ slot.val < chunks.val.length
        omega
      rw [List.drop_of_length_le done] at rel
      cases rel
      refine ⟨draws, ?_, by simp⟩
      rw [batch_decode_atomic_indices_loop_unfold]
      simp only [statement.batch_decode_atomic_indices_loop.body, ite_eq_right inactive]
    | succ remaining ih =>
      have inside : slot.val < chunks.val.length := by omega
      have active : slot < Slice.len chunks := inside
      obtain ⟨bytes, read, atSlot⟩ := WP.spec_imp_exists (Slice.index_usize_spec chunks slot inside)
      rw [List.drop_eq_getElem_cons inside, ← atSlot, List.forall₂_cons_left_iff] at rel
      obtain ⟨draw, tail, word, rest, rfl⟩ := rel
      have room := chunks.length_ineq
      change chunks.val.length ≤ Std.Usize.max at room
      obtain ⟨updated, pushed, updatedAt⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec draws draw (by omega))
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := slot) (y := 1#usize) (by exact (Nat.succ_le_of_lt inside).trans room))
      change next.val = slot.val + 1 at nextAt
      obtain ⟨result, ran, contents⟩ := ih updated next (by omega)
        (by rw [updatedAt, nextAt]; simp [lengthAt]) tail (by rwa [nextAt])
      refine ⟨result, ?_, ?_⟩
      · rw [batch_decode_atomic_indices_loop_unfold]
        simp only [statement.batch_decode_atomic_indices_loop.body, ite_eq_left active, read, word,
          pushed, advanced, bind_tc_ok, ran]
      · simp only [contents, updatedAt, List.append_assoc, List.singleton_append]
  obtain ⟨draws, ran, result⟩ := traverse chunks.val.length
    (alloc.vec.Vec.with_capacity Std.Usize (Slice.len chunks)) 0#usize (by simp) rfl expected decoded
  exact ⟨draws, ran, result⟩

end HasteBootsExtractedStatement
