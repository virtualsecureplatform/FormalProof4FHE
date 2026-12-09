namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- A complete atomic reply supplies the eight-byte chunks read by the Rust
decoder. The resulting vector, including repeated draws, is the input to
the extracted sort-and-deduplication call. -/
theorem batch_atomic_reply_dispatch_exact (target : System.Platform.numBits = 64)
    (reply : InputIndexedOracle.Input) (count domain : Std.Usize)
    (lengthAt : reply.length = 8 * count.val) (positive : 0 < domain.val) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    ∃ (chunks : Slice (Array Std.U8 8#usize)) (draws selected : alloc.vec.Vec Std.Usize),
      chunks.val.length = count.val ∧ chunks.val.flatMap (fun bytes => bytes.val.map wireByte) = reply ∧
      statement.batch_decode_atomic_indices chunks domain = ok draws ∧
      draws.val.map UScalar.val = NativeIndexRequest.ordered domain.val count.val reply ∧
      (do
        let decoded ← statement.batch_decode_atomic_indices chunks domain
        statement.batch_atomic_sort_dedup callback callback decoded batchSortCallback batchDedupCallback) =
          ok selected ∧
      selected.val.map UScalar.val = NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val count.val reply) := by
  intro callback
  obtain ⟨words, expected, serialized, aligned, ordered⟩ :=
    batch_atomic_index_reply_exact target reply count.val lengthAt domain positive
  have countAt : words.length = count.val := by
    have size := congrArg List.length ordered
    rw [List.length_map, NativeIndexRequest.ordered_length] at size
    exact aligned.length_eq.trans size
  let chunks : Slice (Array Std.U8 8#usize) := ⟨words, by
    rw [countAt]
    scalar_tac⟩
  obtain ⟨draws, decoded, drawsAt⟩ := batch_decode_atomic_indices_exact chunks domain expected aligned
  obtain ⟨sorted, sortedAt, permuted, ascending⟩ := batch_sort_callback_spec draws
  obtain ⟨selected, selectedAt, strict, retained⟩ := batch_dedup_callback_spec sorted ascending
  have decodedWords : List.Forall₂ (fun bytes index => statement.batch_atomic_index_word bytes domain = ok index)
      words draws.val := by rwa [drawsAt]
  obtain ⟨ran, indices⟩ := batch_atomic_sort_dedup_exact target words domain positive draws sorted selected
    callback callback batchSortCallback batchDedupCallback decodedWords sortedAt permuted selectedAt strict retained
  refine ⟨chunks, draws, selected, countAt, serialized, decoded, ?_, ?_, ?_⟩
  · exact (congrArg (List.map UScalar.val) drawsAt).trans ordered
  · simp only [decoded, bind_tc_ok, ran]
  · simpa only [countAt, serialized] using indices

/-- The live distinct-count guard rejects exactly when the transmitted count
disagrees with the worklist computed from the atomic reply. -/
theorem batch_atomic_reply_count_exact (target : System.Platform.numBits = 64)
    (reply : InputIndexedOracle.Input) (count domain columns : Std.Usize)
    (lengthAt : reply.length = 8 * count.val) (positive : 0 < domain.val) :
    let callback := BuiltinFnOnce (alloc.vec.Vec Std.Usize) (alloc.vec.Vec Std.Usize)
    let indices := NativeIndexRequest.distinct (NativeIndexRequest.ordered domain.val count.val reply)
    ∃ chunks : Slice (Array Std.U8 8#usize),
      chunks.val.length = count.val ∧
      chunks.val.flatMap (fun bytes => bytes.val.map wireByte) = reply ∧
      (do
        let draws ← statement.batch_decode_atomic_indices chunks domain
        let selected ← statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback
        statement.batch_column_count_mismatch selected.len columns) =
          ok (decide (indices.length ≠ columns.val)) := by
  intro callback indices
  obtain ⟨chunks, draws, selected, sizeAt, bytesAt, decoded, _, sorted, selectedAt⟩ :=
    batch_atomic_reply_dispatch_exact target reply count domain lengthAt positive
  have selectedSize := congrArg List.length selectedAt
  simp only [List.length_map] at selectedSize
  have normalized :
      statement.batch_atomic_sort_dedup callback callback draws batchSortCallback batchDedupCallback =
        ok selected := by
    simpa only [decoded, bind_tc_ok] using sorted
  refine ⟨chunks, sizeAt, bytesAt, ?_⟩
  simp only [decoded, bind_tc_ok, normalized, batch_column_count_mismatch_exact,
    alloc.vec.Vec.len_val, selectedSize, indices]

end HasteBootsExtractedStatement
