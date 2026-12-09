namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private def remainingDistinct (previous : Option Std.Usize) : List Std.Usize → List Std.Usize
  | [] => []
  | word :: tail =>
    if previous = some word then remainingDistinct (some word) tail
    else word :: remainingDistinct (some word) tail

private theorem destutter_from_previous (word : Std.Usize) (tail : List Std.Usize) :
    tail.destutter' (· ≠ ·) word = word :: remainingDistinct (some word) tail := by
  induction tail generalizing word with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : word = head
    · subst head
      rw [List.destutter'_cons_neg tail (not_not_intro rfl), ih, remainingDistinct, ite_eq_left rfl]
    · rw [List.destutter'_cons_pos tail same, ih, remainingDistinct,
        ite_eq_right (fun eq => same (Option.some.inj eq))]

private theorem batch_dedup_loop_unfold (sorted : Slice Std.Usize) (selected : alloc.vec.Vec Std.Usize)
    (previous : Option Std.Usize) (index : Std.Usize) :
    statement.batch_dedup_sorted_indices_loop sorted selected previous index =
      match statement.batch_dedup_sorted_indices_loop.body sorted selected previous index with
      | ok (.cont (output, last, next)) => statement.batch_dedup_sorted_indices_loop sorted output last next
      | ok (.done output) => ok output
      | fail error => fail error
      | div => div := by
  unfold statement.batch_dedup_sorted_indices_loop
  rw [loop]
  dsimp only
  cases statement.batch_dedup_sorted_indices_loop.body sorted selected previous index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted Rust traversal retains the first word of each adjacent run,
including the empty slice and the final run. -/
theorem batch_dedup_sorted_indices_exact (sorted : Slice Std.Usize) :
    ∃ returned, statement.batch_dedup_sorted_indices sorted = ok returned ∧
      returned.val = sorted.val.destutter (· ≠ ·) := by
  have traverse (remaining : Nat) (selected : alloc.vec.Vec Std.Usize)
      (previous : Option Std.Usize) (index : Std.Usize)
      (count : sorted.val.length - index.val = remaining) (size : selected.val.length ≤ index.val) :
      ∃ returned, statement.batch_dedup_sorted_indices_loop sorted selected previous index = ok returned ∧
        returned.val = selected.val ++ remainingDistinct previous (sorted.val.drop index.val) := by
    induction remaining generalizing selected previous index with
    | zero =>
      have exhausted : sorted.val.length ≤ index.val := by omega
      have guard : ¬ index < Slice.len sorted := by
        change ¬ index.val < (Slice.len sorted).val
        rw [Slice.len_val]
        change ¬ index.val < sorted.val.length
        omega
      refine ⟨selected, ?_, ?_⟩
      · rw [batch_dedup_loop_unfold]
        simp only [statement.batch_dedup_sorted_indices_loop.body, ite_eq_right guard]
      · simp [List.drop_of_length_le exhausted, remainingDistinct]
    | succ remaining ih =>
      have inside : index.val < sorted.val.length := by omega
      have guard : index < Slice.len sorted := by
        change index.val < (Slice.len sorted).val
        rwa [Slice.len_val]
      obtain ⟨word, read, wordAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec sorted index inside)
      have cap := sorted.length_ineq
      obtain ⟨next, advance, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by
          change index.val + 1 ≤ Usize.max
          omega))
      change next.val = index.val + 1 at nextAt
      have suffix : sorted.val.drop index.val = word :: sorted.val.drop next.val := by
        rw [List.drop_eq_getElem_cons inside, ← wordAt, nextAt]
      have continued : sorted.val.length - next.val = remaining := by omega
      by_cases same : previous = some word
      · obtain ⟨returned, ran, result⟩ := ih selected (some word) next continued (by omega)
        refine ⟨returned, ?_, ?_⟩
        · subst previous
          rw [batch_dedup_loop_unfold]
          simp [statement.batch_dedup_sorted_indices_loop.body, guard, read, advance, ran]
        · simpa only [suffix, remainingDistinct, ite_eq_left same] using result
      · obtain ⟨updated, pushed, pushedAt⟩ := WP.spec_imp_exists
          (alloc.vec.Vec.push_spec selected word (by omega))
        have updatedSize : updated.val.length ≤ next.val := by
          rw [pushedAt, List.length_append, List.length_singleton]
          omega
        obtain ⟨returned, ran, result⟩ := ih updated (some word) next continued updatedSize
        refine ⟨returned, ?_, ?_⟩
        · rw [batch_dedup_loop_unfold]
          cases previous with
          | none => simp [statement.batch_dedup_sorted_indices_loop.body, guard, read, pushed, advance, ran]
          | some last =>
            have different : last ≠ word := fun eq => same (congrArg some eq)
            simp [statement.batch_dedup_sorted_indices_loop.body, guard, read,
              different, pushed, advance, ran]
        · simpa only [pushedAt, List.append_assoc, List.singleton_append, suffix, remainingDistinct,
            ite_eq_right same] using result
  obtain ⟨returned, ran, result⟩ := traverse sorted.val.length (alloc.vec.Vec.new Std.Usize)
    none 0#usize (by simp) (by simp)
  refine ⟨returned, ran, ?_⟩
  change returned.val = [] ++ remainingDistinct none (sorted.val.drop 0) at result
  simp only [List.nil_append, List.drop_zero] at result
  rw [result]
  cases sorted.val with
  | nil => rfl
  | cons word tail => simpa [List.destutter, remainingDistinct] using (destutter_from_previous word tail).symm

/-- For sorted input, adjacent-run elimination returns exactly the distinct
values. The result remains sorted and contains no duplicate index. -/
theorem batch_dedup_sorted_indices_spec (sorted : Slice Std.Usize)
    (ordered : (sorted.val.map UScalar.val).Pairwise (· ≤ ·)) :
    ∃ returned, statement.batch_dedup_sorted_indices sorted = ok returned ∧
      returned.val.map UScalar.val = (sorted.val.map UScalar.val).dedup := by
  obtain ⟨returned, ran, result⟩ := batch_dedup_sorted_indices_exact sorted
  refine ⟨returned, ran, ?_⟩
  rw [result, List.map_destutter_ne _ (f := UScalar.val) (fun _ _ => UScalar.eq_of_val_eq), ordered.destutter_eq_dedup]

/-- The callback installed after the production sort. -/
def batchDedupCallback : alloc.vec.Vec Std.Usize → Result (alloc.vec.Vec Std.Usize) :=
  fun sorted => statement.batch_dedup_sorted_indices (alloc.vec.Vec.deref sorted)

theorem batch_dedup_callback_spec (sorted : alloc.vec.Vec Std.Usize)
    (ordered : (sorted.val.map UScalar.val).Pairwise (· ≤ ·)) :
    ∃ selected, batchDedupCallback sorted = ok selected ∧
      (selected.val.map UScalar.val).Pairwise (· < ·) ∧
      ∀ index, index ∈ selected.val ↔ index ∈ sorted.val := by
  obtain ⟨selected, ran, result⟩ := batch_dedup_sorted_indices_spec (alloc.vec.Vec.deref sorted) ordered
  have strict {values : List Nat} (inOrder : values.Pairwise (· ≤ ·)) (unique : values.Nodup) :
      values.Pairwise (· < ·) := by
    induction values with
    | nil => exact .nil
    | cons head tail ih =>
      rw [List.pairwise_cons] at inOrder ⊢
      rw [List.nodup_cons] at unique
      exact ⟨fun word member => Nat.lt_of_le_of_ne (inOrder.1 word member)
        (fun eq => unique.1 (eq ▸ member)), ih inOrder.2 unique.2⟩
  change selected.val.map UScalar.val = (sorted.val.map UScalar.val).dedup at result
  refine ⟨selected, ran, ?_, ?_⟩
  · rw [result]
    exact strict (ordered.sublist (List.dedup_sublist _)) (List.nodup_dedup _)
  · intro index
    have membership (values : List Std.Usize) : index.val ∈ values.map UScalar.val ↔ index ∈ values := by
      rw [List.mem_map]
      exact ⟨fun ⟨word, member, same⟩ => (UScalar.eq_of_val_eq same) ▸ member,
        fun member => ⟨index, member, rfl⟩⟩
    rw [← membership selected.val, result, List.mem_dedup, membership]

end HasteBootsExtractedStatement
