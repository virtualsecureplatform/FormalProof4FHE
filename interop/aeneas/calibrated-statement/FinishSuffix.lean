namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Rust borrows exactly the query suffix and returns the fold loop's
result, including the first fold error. -/
theorem finish_fold_suffix_exact {T B E F : Type}
    (fold : core.ops.function.FnMut F (B × T) (core.result.Result B E))
    (query : Slice T) (left : Std.Usize) (buffer : B) (state : F)
    (inside : left.val ≤ query.length) :
    ∃ suffix, suffix.val = query.val.drop left.val ∧
      statement.finish_fold_suffix fold query left buffer state =
        statement.ntt_packed_fold_loop fold suffix buffer state := by
  obtain ⟨suffix, sliced, words, _⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨left⟩ query inside)
  exact ⟨suffix, words, by
    simp only [statement.finish_fold_suffix, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      sliced, bind_tc_ok]⟩

end HasteBootsExtractedStatement
