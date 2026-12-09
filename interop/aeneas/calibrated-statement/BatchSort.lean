namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem batch_merge_loop_unfold (left right : Slice Std.Usize) (merged : alloc.vec.Vec Std.Usize)
    (i j : Std.Usize) :
    statement.batch_merge_indices_loop left right merged i j =
      match statement.batch_merge_indices_loop.body left right merged i j with
      | ok (.cont (output, nextLeft, nextRight)) =>
        statement.batch_merge_indices_loop left right output nextLeft nextRight
      | ok (.done output) => ok output
      | fail error => fail error
      | div => div := by
  unfold statement.batch_merge_indices_loop
  rw [loop]
  dsimp only
  cases statement.batch_merge_indices_loop.body left right merged i j with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The Rust merge consumes every word from both input slices in the order
specified by list merge. The bound ensures all pushes fit a native vector. -/
theorem batch_merge_indices_exact (left right : Slice Std.Usize)
    (fits : left.val.length + right.val.length ≤ Std.Usize.max) :
    ∃ returned, statement.batch_merge_indices left right = ok returned ∧
      returned.val = List.merge left.val right.val (fun a b => decide (a ≤ b)) := by
  let cmp := fun a b : Std.Usize => decide (a ≤ b)
  have traverse (remaining : Nat) (merged : alloc.vec.Vec Std.Usize) (i j : Std.Usize)
      (li : i.val ≤ left.val.length) (rj : j.val ≤ right.val.length)
      (count : left.val.length - i.val + (right.val.length - j.val) = remaining)
      (size : merged.val.length = i.val + j.val) :
      ∃ returned, statement.batch_merge_indices_loop left right merged i j = ok returned ∧
        returned.val = merged.val ++ List.merge (left.val.drop i.val) (right.val.drop j.val) cmp := by
    induction remaining generalizing merged i j with
    | zero =>
      have lEnd : left.val.length ≤ i.val := by omega
      have rEnd : right.val.length ≤ j.val := by omega
      have noLeft : ¬ i < Slice.len left := by
        change ¬ i.val < (Slice.len left).val
        rw [Slice.len_val]
        change ¬ i.val < left.val.length
        omega
      have noRight : ¬ j < Slice.len right := by
        change ¬ j.val < (Slice.len right).val
        rw [Slice.len_val]
        change ¬ j.val < right.val.length
        omega
      refine ⟨merged, ?_, ?_⟩
      · rw [batch_merge_loop_unfold]
        simp only [statement.batch_merge_indices_loop.body, ite_eq_right noLeft, ite_eq_right noRight]
      · simp [List.drop_of_length_le lEnd, List.drop_of_length_le rEnd]
    | succ remaining ih =>
      have lGuard : i < Slice.len left ↔ i.val < left.val.length := by
        change i.val < (Slice.len left).val ↔ _
        rw [Slice.len_val]
      have rGuard : j < Slice.len right ↔ j.val < right.val.length := by
        change j.val < (Slice.len right).val ↔ _
        rw [Slice.len_val]
      have room : merged.val.length < Std.Usize.max := by omega
      have stepLeft (inside : i.val < left.val.length) (word : Std.Usize)
          (atWord : word = left.val[i.val])
          (chosen : ∀ output next, alloc.vec.Vec.push merged word = ok output →
            i + 1#usize = ok next →
            statement.batch_merge_indices_loop.body left right merged i j = ok (.cont (output, next, j)))
          (mergedAt : ∀ tail, left.val.drop i.val = word :: tail →
            List.merge (left.val.drop i.val) (right.val.drop j.val) cmp =
              word :: List.merge tail (right.val.drop j.val) cmp) :
          ∃ returned, statement.batch_merge_indices_loop left right merged i j = ok returned ∧
            returned.val = merged.val ++ List.merge (left.val.drop i.val) (right.val.drop j.val) cmp := by
        obtain ⟨output, pushed, outputAt⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec merged word room)
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by
            change i.val + 1 ≤ Std.Usize.max
            omega))
        change next.val = i.val + 1 at nextAt
        have suffix : left.val.drop i.val = word :: left.val.drop next.val := by
          rw [List.drop_eq_getElem_cons inside, ← atWord, nextAt]
        obtain ⟨returned, ran, value⟩ := ih output next j (by omega) rj (by omega)
          (by simp [outputAt, size, nextAt, Nat.add_right_comm])
        refine ⟨returned, ?_, ?_⟩
        · rw [batch_merge_loop_unfold, chosen output next pushed advanced]
          exact ran
        · rw [value, outputAt, mergedAt _ suffix, List.append_assoc, List.singleton_append]
      have stepRight (inside : j.val < right.val.length) (word : Std.Usize)
          (atWord : word = right.val[j.val])
          (chosen : ∀ output next, alloc.vec.Vec.push merged word = ok output →
            j + 1#usize = ok next →
            statement.batch_merge_indices_loop.body left right merged i j = ok (.cont (output, i, next)))
          (mergedAt : ∀ tail, right.val.drop j.val = word :: tail →
            List.merge (left.val.drop i.val) (right.val.drop j.val) cmp =
              word :: List.merge (left.val.drop i.val) tail cmp) :
          ∃ returned, statement.batch_merge_indices_loop left right merged i j = ok returned ∧
            returned.val = merged.val ++ List.merge (left.val.drop i.val) (right.val.drop j.val) cmp := by
        obtain ⟨output, pushed, outputAt⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec merged word room)
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := j) (y := 1#usize) (by
            change j.val + 1 ≤ Std.Usize.max
            omega))
        change next.val = j.val + 1 at nextAt
        have suffix : right.val.drop j.val = word :: right.val.drop next.val := by
          rw [List.drop_eq_getElem_cons inside, ← atWord, nextAt]
        obtain ⟨returned, ran, value⟩ := ih output i next li (by omega) (by omega)
          (by simp [outputAt, size, nextAt, Nat.add_assoc])
        refine ⟨returned, ?_, ?_⟩
        · rw [batch_merge_loop_unfold, chosen output next pushed advanced]
          exact ran
        · rw [value, outputAt, mergedAt _ suffix, List.append_assoc, List.singleton_append]
      by_cases hasLeft : i.val < left.val.length
      · obtain ⟨a, readA, aAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec left i hasLeft)
        by_cases hasRight : j.val < right.val.length
        · obtain ⟨b, readB, bAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec right j hasRight)
          have notEnd : j ≠ Slice.len right := fun eq => by
            have length := congrArg UScalar.val eq
            rw [Slice.len_val] at length
            change j.val = right.val.length at length
            omega
          have lHead : left.val.drop i.val = a :: left.val.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons hasLeft, ← aAt]
          have rHead : right.val.drop j.val = b :: right.val.drop (j.val + 1) := by
            rw [List.drop_eq_getElem_cons hasRight, ← bAt]
          by_cases take : a.val ≤ b.val
          · have compare : a ≤ b := take
            apply stepLeft hasLeft a aAt
            · intro output next pushed advanced
              simp [statement.batch_merge_indices_loop.body, lGuard.mpr hasLeft, notEnd, readA, readB,
                take, pushed, advanced]
            · intro tail suffix
              rw [suffix, rHead]
              simp only [List.merge, cmp, decide_eq_true compare, ite_true]
          · have compare : ¬ a ≤ b := take
            apply stepRight hasRight b bAt
            · intro output next pushed advanced
              simp [statement.batch_merge_indices_loop.body, lGuard.mpr hasLeft, notEnd, readA, readB,
                take, pushed, advanced]
            · intro tail suffix
              rw [lHead, suffix]
              simp only [List.merge, cmp, decide_eq_false_iff_not.mpr compare, Bool.false_eq_true, ite_false]
        · have atEnd : j = Slice.len right := by
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            change j.val = right.val.length
            omega
          have empty : right.val.drop j.val = [] := List.drop_of_length_le (by omega)
          apply stepLeft hasLeft a aAt
          · intro output next pushed advanced
            simp [statement.batch_merge_indices_loop.body, lGuard.mpr hasLeft, atEnd, readA, pushed, advanced]
          · intro tail suffix
            simp only [suffix, empty, List.merge_right]
      · have hasRight : j.val < right.val.length := by omega
        obtain ⟨b, readB, bAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec right j hasRight)
        have empty : left.val.drop i.val = [] := List.drop_of_length_le (by omega)
        apply stepRight hasRight b bAt
        · intro output next pushed advanced
          simp [statement.batch_merge_indices_loop.body, lGuard.not.mpr hasLeft, rGuard.mpr hasRight,
            readB, pushed, advanced]
        · intro tail suffix
          simp only [suffix, empty, List.merge]
  obtain ⟨returned, ran, value⟩ := traverse (left.val.length + right.val.length)
    (alloc.vec.Vec.new Std.Usize) 0#usize 0#usize (by simp) (by simp) (by simp) (by simp)
  refine ⟨returned, ran, ?_⟩
  change returned.val = [] ++ List.merge (left.val.drop 0) (right.val.drop 0) cmp at value
  simpa only [List.nil_append, List.drop_zero, cmp] using value

/-- The extracted merge sort returns an ordered permutation of the sampled
machine words, preserving every repeated draw before deduplication. -/
theorem batch_sort_indices_exact (values : Slice Std.Usize) :
    ∃ returned, statement.batch_sort_indices values = ok returned ∧
      returned.val.Perm values.val ∧ (returned.val.map UScalar.val).Pairwise (· ≤ ·) := by
  let cmp := fun a b : Std.Usize => decide (a ≤ b)
  have sort (n : Nat) (input : Slice Std.Usize) (count : input.val.length = n) :
      ∃ returned, statement.batch_sort_indices input = ok returned ∧
        returned.val.Perm input.val ∧ returned.val.Pairwise (fun a b => cmp a b = true) := by
    induction n using Nat.strong_induction_on generalizing input with
    | h n ih =>
      have lengthAt : (Slice.len input).val = n := (Slice.len_val input).trans count
      have cap : n ≤ Std.Usize.max := input.length_ineq
        |> fun bounded => count ▸ bounded
      have guard : Slice.len input < 2#usize ↔ n < 2 := by
        change (Slice.len input).val < 2 ↔ n < 2
        rw [lengthAt]
      by_cases small : n < 2
      · let empty := Array.to_slice (Std.Array.empty Std.Usize)
        have emptyAt : empty.val = [] := rfl
        obtain ⟨returned, merged, exactAt⟩ := batch_merge_indices_exact input empty
          (by rw [emptyAt, List.length_nil, Nat.add_zero, count]; exact cap)
        rw [emptyAt, List.merge_right] at exactAt
        refine ⟨returned, ?_, exactAt ▸ List.Perm.refl input.val, ?_⟩
        · rw [statement.batch_sort_indices]
          simp only [ite_eq_left (guard.mpr small), lift, bind_tc_ok, empty, merged]
        · rw [exactAt]
          have len : input.val.length < 2 := by rwa [count]
          generalize input.val = words at len ⊢
          cases words with
          | nil => exact .nil
          | cons head tail =>
            cases tail with
            | nil => exact List.pairwise_singleton _ _
            | cons second rest => simp at len
      · obtain ⟨mid, halved, midAt⟩ := WP.spec_imp_exists
          (Usize.div_spec (Slice.len input) (by decide : (2#usize : Std.Usize).val ≠ 0))
        change mid.val = (Slice.len input).val / 2 at midAt
        rw [lengthAt] at midAt
        obtain ⟨⟨left, right⟩, split, llen, rlen, leftAt, rightAt⟩ := WP.spec_imp_exists
          (core.slice.Slice.split_at.spec input mid (by
            change mid.val ≤ input.val.length
            rw [count]
            omega))
        have ltLeft : left.val.length < n := by
          change left.length < n
          rw [llen]
          omega
        have ltRight : right.val.length < n := by
          change right.length < n
          rw [rlen]
          change input.val.length - mid.val < n
          rw [count]
          omega
        obtain ⟨a, sortedA, permA, orderA⟩ := ih left.val.length ltLeft left rfl
        obtain ⟨b, sortedB, permB, orderB⟩ := ih right.val.length ltRight right rfl
        have lengthA := permA.length_eq
        have lengthB := permB.length_eq
        have splitAt : left.val ++ right.val = input.val := by
          rw [leftAt, rightAt, List.take_append_drop]
        have fit : a.val.length + b.val.length ≤ Std.Usize.max := by
          rw [lengthA, lengthB, ← List.length_append, splitAt, count]
          exact cap
        obtain ⟨returned, merged, mergedAt⟩ := batch_merge_indices_exact (alloc.vec.Vec.deref a)
          (alloc.vec.Vec.deref b) fit
        change returned.val = List.merge a.val b.val cmp at mergedAt
        refine ⟨returned, ?_, ?_, ?_⟩
        · rw [statement.batch_sort_indices]
          simp only [ite_eq_right (guard.not.mpr small), halved, split, sortedA, sortedB, bind_tc_ok, merged]
        · rw [mergedAt, ← splitAt]
          exact (List.merge_perm_append (le := cmp)).trans (permA.append permB)
        · rw [mergedAt]
          apply List.pairwise_merge (le := cmp) _ _ _ _ orderA orderB
          · intro a b c first second
            have ab : a.val ≤ b.val := of_decide_eq_true first
            have bc : b.val ≤ c.val := of_decide_eq_true second
            exact decide_eq_true (ab.trans bc)
          · intro a b
            exact Bool.or_eq_true_iff.mpr ((Nat.le_total a.val b.val).imp decide_eq_true decide_eq_true)
  obtain ⟨returned, ran, permuted, ordered⟩ := sort values.val.length values rfl
  exact ⟨returned, ran, permuted, ordered.map _ (fun _ _ h => of_decide_eq_true h)⟩

/-- The production sort borrows the decoded vector for the merge sort. -/
def batchSortCallback : alloc.vec.Vec Std.Usize → Result (alloc.vec.Vec Std.Usize) :=
  fun draws => statement.batch_sort_indices (alloc.vec.Vec.deref draws)

theorem batch_sort_callback_spec (draws : alloc.vec.Vec Std.Usize) :
    ∃ sorted, batchSortCallback draws = ok sorted ∧ sorted.val.Perm draws.val ∧
      (sorted.val.map UScalar.val).Pairwise (· ≤ ·) :=
  batch_sort_indices_exact (alloc.vec.Vec.deref draws)

end HasteBootsExtractedStatement
