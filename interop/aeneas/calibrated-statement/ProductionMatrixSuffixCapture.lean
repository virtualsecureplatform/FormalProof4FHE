namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- This callback runs both extracted matrix updates when the packed fold
computes a row, then passes the updated word buffer to the next pair. -/
def productionMatrixFoldCallback (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width : Std.Usize) :
    core.ops.function.FnMut Unit (Slice Std.U64 × statement.GroupPair Std.U64)
      (core.result.Result (Slice Std.U64) String) :=
  let run := fun args : Slice Std.U64 × statement.GroupPair Std.U64 => do
    let output ← packedDispatchedFoldWithMatrix copy copyStep
      ⟨BitVec.ofNat _ (args.1.length / width.val)⟩ width
      (alloc.vec.Vec.deref args.2.zero.values) (alloc.vec.Vec.deref args.2.one.values) args.1
    ok (.Ok output)
  { FnOnceInst := ⟨fun _ => run⟩
    call_mut := fun state args => do
      let result ← run args
      ok (result, state) }

private theorem packed_fold_loop_congr {T B E : Type}
    (first second : core.ops.function.FnMut Unit (B × T) (core.result.Result B E))
    (query : Slice T)
    (agree : ∀ buffer pair, pair ∈ query.val → first.call_mut () (buffer, pair) = second.call_mut () (buffer, pair))
    (input : B) :
    statement.ntt_packed_fold_loop first query input () =
      statement.ntt_packed_fold_loop second query input () := by
  have run (remaining : Nat) (index : Std.Usize) (buffer : B)
      (count : query.length - index.val = remaining) :
      statement.ntt_packed_fold_loop_loop first query buffer () index =
        statement.ntt_packed_fold_loop_loop second query buffer () index := by
    induction remaining generalizing index buffer with
    | zero =>
      have done : ¬ index < Slice.len query := by
        change ¬ index.val < (Slice.len query).val
        rw [Slice.len_val]
        omega
      rw [ntt_packed_fold_loop_unfold, ntt_packed_fold_loop_unfold]
      simp only [statement.ntt_packed_fold_loop_loop.body, ite_eq_right done]
    | succ remaining ih =>
      have inside : index.val < query.val.length := by change index.val < query.length; omega
      have active : index < Slice.len query := by
        change index.val < (Slice.len query).val
        rwa [Slice.len_val]
      obtain ⟨pair, read, pairAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec query index inside)
      have member : pair ∈ query.val := pairAt ▸ List.getElem_mem inside
      have capacity := query.length_ineq
      have room : index.val + 1 ≤ Usize.max := by
        change query.length ≤ Usize.max at capacity
        change index.val < query.length at inside
        omega
      obtain ⟨advanced, incremented, advancedAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by exact room))
      change advanced.val = index.val + 1 at advancedAt
      rw [ntt_packed_fold_loop_unfold, ntt_packed_fold_loop_unfold]
      simp only [statement.ntt_packed_fold_loop_loop.body, ite_eq_left active, read, bind_tc_ok,
        agree buffer pair member]
      cases second.call_mut () (buffer, pair) with
      | fail _ | div => rfl
      | ok returned =>
        obtain ⟨returned, state⟩ := returned
        cases state
        cases returned with
        | Err _ => rfl
        | Ok next =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, incremented]
          exact ih advanced next (by omega)
  exact run query.length 0#usize input (by simp)

/-- Only the pairs actually reached by the suffix traversal need square
matrix representations. The extracted matrix callback keeps the loop result. -/
theorem production_matrix_fold_suffix_exact
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width left : Std.Usize) (query : Slice (statement.GroupPair Std.U64)) (input : Slice Std.U64)
    (inside : left.val ≤ query.length) (positive : 0 < width.val)
    (square : ∀ pair ∈ query.val.drop left.val,
      pair.zero.values.val.length = width.val * width.val ∧
      pair.one.values.val.length = width.val * width.val) :
    statement.finish_fold_suffix (productionMatrixFoldCallback copy copyStep width) query left input () =
      statement.finish_fold_suffix (nttPackedFoldCallback copy width) query left input () := by
  obtain ⟨suffix, sliced, words, _⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨left⟩ query inside)
  simp only [statement.finish_fold_suffix, Slice.index_SliceIndexRangeFromUsizeSliceInst, sliced, bind_tc_ok]
  apply packed_fold_loop_congr
  intro buffer pair member
  rw [words] at member
  obtain ⟨zeroSquare, oneSquare⟩ := square pair member
  have folded := packed_dispatched_fold_with_matrix_exact copy copyStep
    ⟨BitVec.ofNat _ (buffer.length / width.val)⟩ width
    (alloc.vec.Vec.deref pair.zero.values) (alloc.vec.Vec.deref pair.one.values) buffer
    positive zeroSquare oneSquare
  change _ = packedDispatchedFold copy ⟨BitVec.ofNat _ (buffer.length / width.val)⟩ width
    pair.zero.values.val pair.one.values.val buffer at folded
  simp only [productionMatrixFoldCallback, nttPackedFoldCallback, nttPackedFoldStep, folded]

open FormalProof4FHE.HasteBoots in
/-- A successful modeled suffix fold supplies the matrix dimensions for
every pair visited by the extracted Rust traversal. -/
theorem production_matrix_fold_suffix_of_model
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (width left : Std.Usize) (query : Slice (statement.GroupPair Std.U64)) (input : Slice Std.U64)
    (inside : left.val ≤ query.length) (positive : 0 < width.val)
    (table final : NativeGoldPackedFold.Table) (widthAt : width.val = table.width)
    (success : NativeGoldPackedFold.loop table
      ((query.val.drop left.val).map (fun pair => packedRawPair width
        (pair.zero.values.val, pair.one.values.val))) = some final) :
    statement.finish_fold_suffix (productionMatrixFoldCallback copy copyStep width) query left input () =
      statement.finish_fold_suffix (nttPackedFoldCallback copy width) query left input () := by
  let model := fun pair : statement.GroupPair Std.U64 =>
    packedRawPair width (pair.zero.values.val, pair.one.values.val)
  have square (pairs : List (statement.GroupPair Std.U64)) (table : NativeGoldPackedFold.Table)
      (widthAt : width.val = table.width)
      (success : NativeGoldPackedFold.loop table (pairs.map model) = some final) :
      ∀ pair ∈ pairs, pair.zero.values.val.length = width.val * width.val ∧
        pair.one.values.val.length = width.val * width.val := by
    induction pairs generalizing table with
    | nil => simp
    | cons head tail ih =>
      obtain ⟨middle, advanced, rest⟩ := Option.bind_eq_some_iff.mp success
      have maintained := (NativeGoldPackedFold.fold_spec table middle (model head) advanced).2.2
      intro pair member
      rcases List.mem_cons.mp member with rfl | member
      · unfold NativeGoldPackedFold.fold at advanced
        split at advanced
        next guards =>
          have facts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guards).1
          have zero := ((NativeGoldMatrix.validate_iff _ _).mp (Bool.and_eq_true_iff.mp facts.1).2).2.2.2
          have one := ((NativeGoldMatrix.validate_iff _ _).mp facts.2).2.2.2
          simpa only [model, packedRawPair, List.length_map, ← widthAt] using And.intro zero one
        next => contradiction
      · exact ih middle (widthAt.trans maintained.symm) rest pair member
  exact production_matrix_fold_suffix_exact copy copyStep width left query input inside positive
    (square (query.val.drop left.val) table widthAt success)

end HasteBootsExtractedStatement
