namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result ControlFlow

/-- Flattening equal-width groups preserves every group as a contiguous
slice at its original position. -/
theorem batch_flat_group_slice {A : Type} (groups : List (List A)) (width slot : Nat)
    (within : slot < groups.length) (uniform : ∀ group ∈ groups, group.length = width) :
    groups.flatten.slice (slot * width) ((slot + 1) * width) = groups[slot] := by
  induction groups generalizing slot with
  | nil => simp at within
  | cons group rest ih =>
    have size := uniform group List.mem_cons_self
    cases slot with
    | zero =>
      simp only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.slice_zero_j,
        List.getElem_cons_zero]
      rw [← size]
      simp
    | succ slot =>
      have bounded : slot < rest.length := by simpa using within
      have tail := ih slot bounded (fun row member => uniform row (List.mem_cons_of_mem _ member))
      have start : (slot + 1) * width = group.length + slot * width := by
        rw [Nat.add_mul, Nat.one_mul, size, Nat.add_comm]
      simp only [List.flatten_cons, List.getElem_cons_succ, List.slice] at tail ⊢
      rw [start, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, Nat.add_mul, Nat.one_mul]
      change (List.drop (slot * width) rest.flatten).take
        ((slot + 1) * width + width - (group.length + slot * width)) = rest[slot]
      rw [show (slot + 1) * width + width - (group.length + slot * width) =
          (slot + 1) * width - slot * width by omega]
      exact tail

private theorem batch_gold_coordinate_loop_unfold
    (iter : core.ops.range.Range Std.Usize) (values structured responses : Slice Std.U64)
    (lane rows stride index block coordinate weightWidth responseWidth : Std.Usize) :
    statement.batch_gold_coordinate_worker_loop iter values structured responses
      lane rows stride index block coordinate weightWidth responseWidth =
      match statement.batch_gold_coordinate_worker_loop.body values structured responses
          lane rows stride index block coordinate weightWidth responseWidth iter with
      | ok (.cont next) => statement.batch_gold_coordinate_worker_loop next values structured responses
          lane rows stride index block coordinate weightWidth responseWidth
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.batch_gold_coordinate_worker_loop
  rw [loop]
  cases statement.batch_gold_coordinate_worker_loop.body values structured responses
      lane rows stride index block coordinate weightWidth responseWidth iter with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The extracted loop reads contiguous, equal-width response groups in
order and stops at the first failed comparison. -/
theorem batch_gold_coordinate_groups_exact
    (iter : core.ops.range.Range Std.Usize) (values structured responses : Slice Std.U64)
    (lane rows stride index block coordinate weightWidth responseWidth : Std.Usize)
    (weightsSize : structured.length = iter.end.val * weightWidth.val)
    (responsesSize : responses.length = iter.end.val * responseWidth.val)
    (valid : Nat → Bool)
    (agrees : ∀ group : Nat, iter.start.val ≤ group → group < iter.end.val →
      ∀ weights encoded : Slice Std.U64,
      weights.val = structured.val.slice (group * weightWidth.val) ((group + 1) * weightWidth.val) →
      encoded.val = responses.val.slice (group * responseWidth.val) ((group + 1) * responseWidth.val) →
      statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
        ok (valid group)) :
    ∃ success, statement.batch_gold_coordinate_worker_loop iter values structured responses
      lane rows stride index block coordinate weightWidth responseWidth = ok success ∧
      (success = true ↔ ∀ group, iter.start.val ≤ group → group < iter.end.val → valid group = true) := by
  rw [batch_gold_coordinate_loop_unfold]
  by_cases nonempty : iter.start.val < iter.end.val
  · obtain ⟨⟨group, next⟩, fetched, groupAt, startAt, endAt⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec iter nonempty)
    subst group
    have weightEnd := Nat.mul_le_mul_right weightWidth.val (Nat.succ_le_of_lt nonempty)
    rw [← weightsSize] at weightEnd
    have responseEnd := Nat.mul_le_mul_right responseWidth.val (Nat.succ_le_of_lt nonempty)
    rw [← responsesSize] at responseEnd
    have maxWeights : structured.length ≤ Usize.max := structured.length_ineq
    have maxResponses : responses.length ≤ Usize.max := responses.length_ineq
    have weightEdge : (iter.start.val + 1) * weightWidth.val =
        iter.start.val * weightWidth.val + weightWidth.val := Nat.succ_mul _ _
    have responseEdge : (iter.start.val + 1) * responseWidth.val =
        iter.start.val * responseWidth.val + responseWidth.val := Nat.succ_mul _ _
    rw [weightEdge] at weightEnd
    rw [responseEdge] at responseEnd
    obtain ⟨nextGroup, incremented, incrementAt⟩ :=
      WP.spec_imp_exists (Usize.add_spec (x := iter.start) (y := 1#usize) (by scalar_tac))
    change nextGroup.val = iter.start.val + 1 at incrementAt
    obtain ⟨loWeight, weightLo, loWeightAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := iter.start) (y := weightWidth) (by omega))
    obtain ⟨hiWeight, weightHi, hiWeightAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := nextGroup) (y := weightWidth) (by rw [incrementAt, weightEdge]; omega))
    obtain ⟨loResponse, responseLo, loResponseAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := iter.start) (y := responseWidth) (by omega))
    obtain ⟨hiResponse, responseHi, hiResponseAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := nextGroup) (y := responseWidth) (by rw [incrementAt, responseEdge]; omega))
    rw [incrementAt, weightEdge] at hiWeightAt
    rw [incrementAt, responseEdge] at hiResponseAt
    obtain ⟨weights, readWeight, weightData, _⟩ := WP.spec_imp_exists
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        {start := loWeight, «end» := hiWeight} structured
        (by change loWeight.val ≤ hiWeight.val; omega)
        (by change hiWeight.val ≤ structured.length; omega))
    obtain ⟨encoded, readResponse, responseData, _⟩ := WP.spec_imp_exists
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        {start := loResponse, «end» := hiResponse} responses
        (by change loResponse.val ≤ hiResponse.val; omega)
        (by change hiResponse.val ≤ responses.length; omega))
    change weights.val = structured.val.slice loWeight.val hiWeight.val at weightData
    change encoded.val = responses.val.slice loResponse.val hiResponse.val at responseData
    have compared := agrees iter.start.val (Nat.le_refl _) nonempty weights encoded
      (by simpa only [loWeightAt, hiWeightAt, weightEdge] using weightData)
      (by simpa only [loResponseAt, hiResponseAt, responseEdge] using responseData)
    simp only [statement.batch_gold_coordinate_worker_loop.body, fetched, weightLo, incremented, weightHi,
      responseLo, responseHi, core.slice.index.Slice.index,
      readWeight, readResponse, compared, bind_tc_ok]
    cases first : valid iter.start.val with
    | false =>
      refine ⟨false, rfl, ⟨?_, ?_⟩⟩
      · intro impossible
        cases impossible
      · exact fun all => first.symm.trans (all _ (Nat.le_refl _) nonempty)
    | true =>
      have later : ∀ group : Nat, next.start.val ≤ group → group < next.end.val →
          ∀ weights encoded : Slice Std.U64,
          weights.val = structured.val.slice (group * weightWidth.val) ((group + 1) * weightWidth.val) →
          encoded.val = responses.val.slice (group * responseWidth.val) ((group + 1) * responseWidth.val) →
          statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
            ok (valid group) := by
        intro group after before
        exact agrees group (by omega) (by rwa [endAt] at before)
      obtain ⟨success, executed, correct⟩ := batch_gold_coordinate_groups_exact next values structured responses
        lane rows stride index block coordinate weightWidth responseWidth
        (by rwa [endAt]) (by rwa [endAt]) valid later
      refine ⟨success, executed, correct.trans ⟨?_, ?_⟩⟩
      · intro tail group after before
        by_cases head : group = iter.start.val
        · simpa only [head] using first
        · exact tail group (by omega) (by rwa [endAt])
      · intro all group after before
        exact all group (by omega) (by rwa [← endAt])
  · obtain ⟨⟨group, next⟩, exhausted, groupAt, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec iter (Nat.le_of_not_gt nonempty))
    subst group
    simp only [statement.batch_gold_coordinate_worker_loop.body, exhausted, bind_tc_ok]
    exact ⟨true, rfl, ⟨fun _ _ after before => (nonempty (after.trans_lt before)).elim, fun _ => rfl⟩⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [endAt, startAt]; omega

end HasteBootsExtractedStatement
