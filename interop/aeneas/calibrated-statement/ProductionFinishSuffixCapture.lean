namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live suffix traversal with the packed fold callback produces the
same completed buffer as the packed evaluator. -/
theorem finish_packed_fold_suffix_exact (copy : core.marker.Copy Std.U64) (width left : Std.Usize)
    (query : Slice (statement.GroupPair Std.U64)) (input output : Slice Std.U64)
    (inside : left.val ≤ query.length)
    (evaluated : packedBufferSuffix copy width input
      ((query.val.drop left.val).map (fun pair => (pair.zero.values.val, pair.one.values.val))) = ok output) :
    statement.finish_fold_suffix (nttPackedFoldCallback copy width) query left input () = ok (.Ok output) := by
  obtain ⟨suffix, words, ran⟩ :=
    finish_fold_suffix_exact (nttPackedFoldCallback copy width) query left input () inside
  rw [ran]
  exact ntt_packed_fold_loop_exact copy width suffix input output (by simpa only [words] using evaluated)

end HasteBootsExtractedStatement
