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

open FormalProof4FHE.HasteBoots in
/-- The complete extracted coordinate check agrees with the batch model
on flat buffers formed from its equal-width response groups. -/
theorem batch_gold_coordinate_worker_exact
    (g : NativeBrakedownParameters.Geometry) (random test values structured responses : Slice Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (count width lane rows stride index block coordinate : Std.Usize)
    (countAt : count.val = groups.length) (rowsAt : rows.val = g.rows)
    (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (laneBound : lane.val < width.val)
    (indexBound : index.val < g.blocks) (coordinateBound : coordinate.val < block.val)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (structuredAt : structured.val = (groups.map Prod.fst).flatten)
    (responsesAt : responses.val = (groups.map Prod.snd).flatten) :
    statement.batch_gold_coordinate_worker random test values structured responses count width
      lane rows stride index block coordinate =
      batchRawCoordinate g random.val test.val values.val groups index.val lane.val coordinate.val := by
  let stepCall := statement.single_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTupleTupleU64U64U64U64 Unit
  have step (state : Unit) (acc weight value : Std.U64) :
      stepCall.call_mut state (acc, weight, value) = (do
        let result ← singleDotStep acc weight value
        ok (result, state)) := by
    change (do let result ← statement.single_gold_dot_step (acc, weight, value)
               ok (result, state)) = _
    rw [single_gold_dot_step_extracted_exact]
  have compare (weights encoded : Slice Std.U64)
      (weightSize : weights.length = width.val * rows.val) (encodedSize : encoded.length = width.val * stride.val) :
      statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
        batchWordComparison g weights.val encoded.val values.val index.val lane.val coordinate.val := by
    rw [batch_gold_response_comparison_extracted]
    exact batchSliceComparison_exact stepCall g weights encoded values width lane rows stride index block coordinate
      () rowsAt strideAt blockAt layout laneBound indexBound coordinateBound weightSize encodedSize valuesSize step
  let valid := fun group : List Std.U64 × List Std.U64 =>
    NativeGoldColumnChecks.equal
      (NativeGoldColumnChecks.dot g.rows g.blockWidth (group.1.map wireWord) (values.val.map wireWord)
        lane.val coordinate.val)
      ((group.2.map wireWord)[lane.val * g.stride + index.val * g.blockWidth + coordinate.val]?.getD 0)
  have correct (group : List Std.U64 × List Std.U64)
      (weightSize : group.1.length = width.val * rows.val) (encodedSize : group.2.length = width.val * stride.val) :
      batchWordComparison g group.1 group.2 values.val index.val lane.val coordinate.val = ok (valid group) :=
    batch_word_comparison_exact g group.1 group.2 values.val width.val index.val lane.val coordinate.val
      layout indexBound laneBound (blockAt ▸ coordinateBound) (rowsAt ▸ weightSize)
      (strideAt ▸ encodedSize) (blockAt ▸ (rowsAt ▸ valuesSize))
  have randomCorrect := correct (random.val, test.val) randomSize testSize
  have groupsCorrect := single_all_exact groups
    (fun group => batchWordComparison g group.1 group.2 values.val index.val lane.val coordinate.val) valid
    (fun group member => correct group (groupSizes group member).1 (groupSizes group member).2)
  rw [statement.batch_gold_coordinate_worker, batchRawCoordinate, compare random test randomSize testSize]
  change batchWordComparison g random.val test.val values.val index.val lane.val coordinate.val =
    ok (valid (random.val, test.val)) at randomCorrect
  simp only [randomCorrect, bind_tc_ok]
  cases valid (random.val, test.val) with
  | false => rfl
  | true =>
    simp only [ite_true, eq_self]
    have weightCap : width.val * rows.val ≤ Usize.max := randomSize ▸ random.length_ineq
    have responseCap : width.val * stride.val ≤ Usize.max := testSize ▸ test.length_ineq
    obtain ⟨weightWidth, weightComputed, weightAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := width) (y := rows) weightCap)
    obtain ⟨responseWidth, responseComputed, responseAt⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := width) (y := stride) responseCap)
    have uniformWeights : ∀ row ∈ groups.map Prod.fst, row.length = weightWidth.val := by
      intro row member
      obtain ⟨group, present, rfl⟩ := List.mem_map.mp member
      exact (groupSizes group present).1.trans weightAt.symm
    have uniformResponses : ∀ row ∈ groups.map Prod.snd, row.length = responseWidth.val := by
      intro row member
      obtain ⟨group, present, rfl⟩ := List.mem_map.mp member
      exact (groupSizes group present).2.trans responseAt.symm
    have flatLength (chunks : List (List Std.U64)) (n : Nat)
        (uniform : ∀ row ∈ chunks, row.length = n) : chunks.flatten.length = chunks.length * n := by
      induction chunks with
      | nil => simp
      | cons row tail ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
          uniform row List.mem_cons_self, ih (fun x member => uniform x (List.mem_cons_of_mem _ member))]
        omega
    have weightsSize : structured.length = count.val * weightWidth.val := by
      change structured.val.length = _
      rw [structuredAt, flatLength _ _ uniformWeights, List.length_map, countAt]
    have responsesSize : responses.length = count.val * responseWidth.val := by
      change responses.val.length = _
      rw [responsesAt, flatLength _ _ uniformResponses, List.length_map, countAt]
    let atGroup := fun (i : Nat) => valid (groups[i]?.getD ([], []))
    obtain ⟨success, returned, coverage⟩ := batch_gold_coordinate_groups_exact ⟨0#usize, count⟩ values
      structured responses lane rows stride index block coordinate weightWidth responseWidth
      weightsSize responsesSize atGroup (by
        intro i _ inside weights encoded weightRead responseRead
        have within : i < groups.length := by simpa only [← countAt] using inside
        have perGroup := groupSizes groups[i] (List.getElem_mem within)
        have weightData : weights.val = groups[i].1 := by
          rw [weightRead, structuredAt, batch_flat_group_slice _ _ i (by simpa using within) uniformWeights, List.getElem_map]
        have responseData : encoded.val = groups[i].2 := by
          rw [responseRead, responsesAt, batch_flat_group_slice _ _ i (by simpa using within) uniformResponses, List.getElem_map]
        rw [compare weights encoded (by change weights.val.length = _; rw [weightData]; exact perGroup.1)
          (by change encoded.val.length = _; rw [responseData]; exact perGroup.2), weightData, responseData,
          correct groups[i] perGroup.1 perGroup.2]
        simp only [atGroup, List.getElem?_eq_getElem within, Option.getD_some])
    simp only [weightComputed, responseComputed, bind_tc_ok, returned, groupsCorrect, Result.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [coverage, List.all_eq_true]
    constructor
    · intro each group member
      obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
      simpa only [atGroup, List.getElem?_eq_getElem inside, Option.getD_some] using
        each i (Nat.zero_le _) (countAt.symm ▸ inside)
    · intro each i _ inside
      have bounded : i < groups.length := countAt ▸ inside
      simpa only [atGroup, List.getElem?_eq_getElem bounded, Option.getD_some] using
        each groups[i] (List.getElem_mem bounded)

open FormalProof4FHE.HasteBoots in
/-- The Aeneas-extracted worker accepts exactly when authentication
and the modeled coordinate checks pass on the supplied response groups. -/
theorem batch_gold_authenticated_worker_exact {E : Type}
    (g : NativeBrakedownParameters.Geometry) (random test values structured responses : Slice Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (count width rows stride index block : Std.Usize)
    (authenticated : Bool) (authenticationError coordinateError : E)
    (countAt : count.val = groups.length) (rowsAt : rows.val = g.rows)
    (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (indexBound : index.val < g.blocks)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (structuredAt : structured.val = (groups.map Prod.fst).flatten)
    (responsesAt : responses.val = (groups.map Prod.snd).flatten) :
    statement.batch_gold_authenticated_worker authenticated random test values structured responses count
      width rows stride index block authenticationError coordinateError = ok (.Ok ()) ↔
      (if authenticated then (List.range width.val).allM (fun lane => (List.range g.blockWidth).allM
        (batchRawCoordinate g random.val test.val values.val groups index.val lane)) else ok false) = ok true := by
  let call := statement.batch_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeBool E
  let state : statement.batch_gold_authenticated_worker.closure E :=
    (random, test, values, structured, responses, count, width, rows, stride, index, block)
  unfold statement.batch_gold_authenticated_worker
  apply batch_check_authenticated_from_arrays call g random.val test.val values.val groups width block
    index.val state authenticationError coordinateError authenticated blockAt layout indexBound
    (by simpa only [← rowsAt] using randomSize) (by simpa only [← strideAt] using testSize)
    (by simpa only [← rowsAt, ← blockAt] using valuesSize)
    (fun group member => by simpa only [← rowsAt, ← strideAt] using groupSizes group member)
  intro _ lane coordinate laneBound coordinateBound
  change (do
    let passed ← statement.batch_gold_coordinate_worker random test values structured responses count width
      lane rows stride index block coordinate
    ok (passed, state)) = _
  rw [batch_gold_coordinate_worker_exact g random test values structured responses groups count width lane rows
    stride index block coordinate countAt rowsAt strideAt blockAt layout laneBound indexBound coordinateBound
    randomSize testSize valuesSize groupSizes structuredAt responsesAt]

end HasteBootsExtractedStatement
