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

/-- The unconsumed entries of the extracted zip retain the input order
and end at the shorter slice. -/
private def batchZipRemaining {A B : Type}
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)) :
    List (A × B) :=
  (iter.fst.slice.val.drop iter.fst.i).zip (iter.snd.slice.val.drop iter.snd.i)

/-- One standard-library zip step takes the next paired entries, or
returns none when there are no pairs left. -/
theorem batch_zip_next_exact {A B : Type}
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)) :
    (do
      let (item, next) ← core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter A) (core.iter.traits.iterator.IteratorSliceIter B) iter
      ok (item, batchZipRemaining next)) =
      ok ((batchZipRemaining iter).head?, (batchZipRemaining iter).tail) := by
  obtain ⟨⟨left, i⟩, ⟨right, j⟩⟩ := iter
  by_cases hasLeft : i < left.val.length
  · by_cases hasRight : j < right.val.length
    · simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next, batchZipRemaining, Slice.len_val,
        dite_eq_left hasLeft, dite_eq_left hasRight, bind_tc_ok,
        List.drop_eq_getElem_cons hasLeft, List.drop_eq_getElem_cons hasRight,
        List.zip_cons_cons, List.head?_cons, List.tail_cons]
      rfl
    · have exhausted : right.val.drop j = [] := List.drop_of_length_le (Nat.le_of_not_gt hasRight)
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next, batchZipRemaining, hasLeft, hasRight,
        exhausted, bind_tc_ok]
  · have exhausted : left.val.drop i = [] := List.drop_of_length_le (Nat.le_of_not_gt hasLeft)
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorSliceIter.next, batchZipRemaining, hasLeft, exhausted, bind_tc_ok]

/-- Taking the full range of a response vector preserves its elements. -/
theorem batch_group_full_slice {T : Type} (group : alloc.vec.Vec T) :
    ∃ view, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) group
      { start := 0#usize, «end» := group.len } = ok view ∧ view.val = group.val := by
  obtain ⟨view, read, contents, _⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_Range_spec group { start := 0#usize, «end» := group.len }
      (by change (0#usize).val ≤ group.len.val; simp) (by rw [alloc.vec.Vec.len_val]))
  exact ⟨view, read, by simpa [alloc.vec.Vec.len_val] using contents⟩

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

/-- The extracted loop accepts exactly when each remaining pair passes its comparison. -/
theorem batch_gold_vector_groups_exact
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter (alloc.vec.Vec U64))
      (core.slice.iter.Iter (alloc.vec.Vec U64)))
    (values : Slice U64) (lane rows stride index block coordinate : Usize)
    (valid : alloc.vec.Vec U64 × alloc.vec.Vec U64 → Bool)
    (agrees : ∀ pair ∈ batchZipRemaining iter, ∀ weights encoded : Slice U64,
      weights.val = pair.1.val → encoded.val = pair.2.val →
      statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
        ok (valid pair)) :
    ∃ success, statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate =
      ok success ∧ (success = true ↔ ∀ pair ∈ batchZipRemaining iter, valid pair = true) := by
  have step := batch_zip_next_exact iter
  generalize fetched : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64))
    (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64)) iter = result at step
  cases result with
  | fail error => simp at step
  | div => simp at step
  | ok item =>
    obtain ⟨item, next⟩ := item
    simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at step
    have unfoldLoop :
        statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate =
        match statement.batch_gold_vector_coordinate_worker_loop.body values lane rows stride index block coordinate iter with
        | ok (.cont next) => statement.batch_gold_vector_coordinate_worker_loop next values lane rows stride index block coordinate
        | ok (.done success) => ok success
        | fail error => fail error
        | div => div := by
      unfold statement.batch_gold_vector_coordinate_worker_loop
      rw [loop]
      cases statement.batch_gold_vector_coordinate_worker_loop.body values lane rows stride index block coordinate iter with
      | ok action => cases action <;> rfl
      | fail _ | div => rfl
    rw [unfoldLoop]
    cases remaining : batchZipRemaining iter with
    | nil =>
      have empty : item = none := step.1.trans (by rw [remaining]; rfl)
      simp [statement.batch_gold_vector_coordinate_worker_loop.body, fetched, empty, bind_tc_ok]
    | cons pair rest =>
      have current : item = some pair := step.1.trans (by rw [remaining]; rfl)
      have later : batchZipRemaining next = rest := step.2.trans (by rw [remaining]; rfl)
      obtain ⟨weights, readWeights, weightData⟩ := batch_group_full_slice pair.1
      obtain ⟨encoded, readEncoded, encodedData⟩ := batch_group_full_slice pair.2
      have comparison := agrees pair (by simp [remaining]) weights encoded weightData encodedData
      obtain ⟨weightGroup, responseGroup⟩ := pair
      simp only [statement.batch_gold_vector_coordinate_worker_loop.body, fetched, current, bind_tc_ok,
        readWeights, readEncoded, comparison]
      cases first : valid (weightGroup, responseGroup) with
      | false =>
        simp [first]
      | true =>
        have tailAgrees : ∀ pair ∈ batchZipRemaining next, ∀ weights encoded : Slice U64,
            weights.val = pair.1.val → encoded.val = pair.2.val →
            statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
              ok (valid pair) := by
          intro pair member
          exact agrees pair (by rw [remaining]; exact List.mem_cons_of_mem _ (later ▸ member))
        obtain ⟨success, executed, correct⟩ :=
          batch_gold_vector_groups_exact next values lane rows stride index block coordinate valid tailAgrees
        simpa [first, executed, later] using correct
termination_by (batchZipRemaining iter).length
decreasing_by rw [later, remaining]; simp

open FormalProof4FHE.HasteBoots in
/-- The extracted vector worker implements the modeled coordinate check on zipped response pairs. -/
theorem batch_gold_vector_coordinate_worker_exact
    (g : NativeBrakedownParameters.Geometry) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (groups : List (List Std.U64 × List Std.U64)) (width lane rows stride index block coordinate : Std.Usize)
    (rowsAt : rows.val = g.rows)
    (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (laneBound : lane.val < width.val)
    (indexBound : index.val < g.blocks) (coordinateBound : coordinate.val < block.val)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (groupsAt : (structured.val.zip responses.val).map (fun pair => (pair.1.val, pair.2.val)) = groups) :
    statement.batch_gold_vector_coordinate_worker random test values structured responses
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
  rw [statement.batch_gold_vector_coordinate_worker, batchRawCoordinate, compare random test randomSize testSize]
  change batchWordComparison g random.val test.val values.val index.val lane.val coordinate.val =
    ok (valid (random.val, test.val)) at randomCorrect
  simp only [randomCorrect, bind_tc_ok]
  cases valid (random.val, test.val) with
  | false => rfl
  | true =>
    simp only [ite_true, eq_self]

    let iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter (alloc.vec.Vec Std.U64))
        (core.slice.iter.Iter (alloc.vec.Vec Std.U64)) := ⟨⟨structured, 0⟩, ⟨responses, 0⟩⟩
    have remaining : (batchZipRemaining iter).map (fun pair => (pair.1.val, pair.2.val)) = groups := by
      simpa [iter, batchZipRemaining] using groupsAt
    obtain ⟨success, executed, coverage⟩ := batch_gold_vector_groups_exact iter values lane rows stride index block coordinate
      (fun pair => valid (pair.1.val, pair.2.val)) (by
        intro pair member weights encoded weightData encodedData
        have present : (pair.1.val, pair.2.val) ∈ groups := remaining ▸ List.mem_map_of_mem member
        have sizes := groupSizes _ present
        rw [compare weights encoded (by change weights.val.length = _; rw [weightData]; exact sizes.1)
          (by change encoded.val.length = _; rw [encodedData]; exact sizes.2), weightData, encodedData,
          correct _ sizes.1 sizes.2])
    change statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate = _
    rw [executed, groupsCorrect, Result.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [coverage, List.all_eq_true, ← remaining]
    simp only [List.mem_map]
    constructor
    · rintro all _ ⟨pair, member, rfl⟩
      exact all pair member
    · intro all pair member
      exact all _ ⟨pair, member, rfl⟩

open FormalProof4FHE.HasteBoots in
/-- The authenticated vector worker accepts precisely when the modeled batch check passes. -/
theorem batch_gold_vector_authenticated_worker_exact {E : Type}
    (g : NativeBrakedownParameters.Geometry) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (groups : List (List Std.U64 × List Std.U64)) (width rows stride index block : Std.Usize)
    (authenticated : Bool) (authenticationError coordinateError : E)
    (rowsAt : rows.val = g.rows)
    (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (indexBound : index.val < g.blocks)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (groupsAt : (structured.val.zip responses.val).map (fun pair => (pair.1.val, pair.2.val)) = groups) :
    statement.batch_gold_vector_authenticated_worker authenticated random test values structured responses
      width rows stride index block authenticationError coordinateError = ok (.Ok ()) ↔
      (if authenticated then (List.range width.val).allM (fun lane => (List.range g.blockWidth).allM
        (batchRawCoordinate g random.val test.val values.val groups index.val lane)) else ok false) = ok true := by
  let call := statement.batch_gold_vector_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeBool E
  let state : statement.batch_gold_vector_authenticated_worker.closure E :=
    (random, test, values, structured, responses, rows, stride, index, block)
  unfold statement.batch_gold_vector_authenticated_worker
  apply batch_check_authenticated_from_arrays call g random.val test.val values.val groups width block
    index.val state authenticationError coordinateError authenticated blockAt layout indexBound
    (by simpa only [← rowsAt] using randomSize) (by simpa only [← strideAt] using testSize)
    (by simpa only [← rowsAt, ← blockAt] using valuesSize)
    (fun group member => by simpa only [← rowsAt, ← strideAt] using groupSizes group member)
  intro _ lane coordinate laneBound coordinateBound
  change (do
    let passed ← statement.batch_gold_vector_coordinate_worker random test values structured responses
      lane rows stride index block coordinate
    ok (passed, state)) = _
  rw [batch_gold_vector_coordinate_worker_exact g random test values structured responses groups width lane rows
    stride index block coordinate rowsAt strideAt blockAt layout laneBound indexBound coordinateBound
    randomSize testSize valuesSize groupSizes groupsAt]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- For a prepared batch job, the extracted callback returns success exactly
when the worker replays to true under the same authentication cache. -/
theorem prepared_batch_vector_worker_exact {E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (cache : (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest).QueryCache)
    (authenticated : Bool) (authenticationError coordinateError : E)
    (random test values : Slice U64) (structured responses : Slice (alloc.vec.Vec U64))
    (width rows stride index block : Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (indexAt : index.val = (work.jobs.get slot).index)
    (observed : simulateQ cache.toPartialImpl (NativeGoldColumnWorker.authentication work.geometry.height
      (work.jobs.get slot).index work.root (work.jobs.get slot).column) = some authenticated)
    (randomAt : random.val = work.random.map (fun word => (⟨BitVec.ofFin word⟩ : U64)))
    (testAt : test.val = work.test.map (fun word => (⟨BitVec.ofFin word⟩ : U64)))
    (valuesAt : values.val = (work.jobs.get slot).column.values.val.map (fun word => (⟨BitVec.ofFin word⟩ : U64)))
    (groupsAt : (structured.val.zip responses.val).map (fun pair => (pair.1.val, pair.2.val)) =
      work.groups.map (fun pair => (pair.1.map (fun word => (⟨BitVec.ofFin word⟩ : U64)),
        pair.2.map (fun word => (⟨BitVec.ofFin word⟩ : U64))))) :
    statement.batch_gold_vector_authenticated_worker authenticated random test values structured responses
        width rows stride index block authenticationError coordinateError = ok (.Ok ()) ↔
      simulateQ cache.toPartialImpl (NativeGoldBatchPcsProgram.workers work slot) = some true := by
  obtain ⟨layout, bounded, randomSize, testSize, columnSize, groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message blockSize blowup constructed
      (work.jobs.get slot) (List.get_mem _ _)
  obtain ⟨verdict, scanned, replayed⟩ :=
    prepared_batch_worker_verdict ctx world work prepared tables message blockSize blowup constructed
      slot cache authenticated observed
  rw [batch_gold_vector_authenticated_worker_exact work.geometry random test values structured responses
    _ width rows stride index block authenticated authenticationError coordinateError rowsAt strideAt blockAt layout
    (indexAt.symm ▸ bounded) (by change random.val.length = _; rw [randomAt, List.length_map, widthAt, rowsAt]; exact randomSize)
    (by change test.val.length = _; rw [testAt, List.length_map, widthAt, strideAt]; exact testSize)
    (by change values.val.length = _; rw [valuesAt, List.length_map, rowsAt, blockAt]; exact columnSize)
    (by
      intro group member
      obtain ⟨pair, present, rfl⟩ := List.mem_map.mp member
      simpa only [List.length_map, widthAt, rowsAt, strideAt] using groupSizes pair present)
    groupsAt]
  rw [randomAt, testAt, valuesAt, widthAt, indexAt, scanned, replayed]
  simp only [Result.ok.injEq, Option.some.injEq]

/-- The error-preserving worker rejects failed authentication before reading any coordinate. -/
theorem batch_gold_vector_native_authentication_error
    (random test values : Slice U64) (structured responses : Slice (alloc.vec.Vec U64))
    (width rows stride index block : Usize) :
    statement.batch_gold_vector_native_worker false random test values structured responses
      width rows stride index block = ok (.Err .Authentication) := by
  rfl

/-- A failed random comparison aborts the coordinate before the structured responses. -/
theorem batch_gold_vector_native_random_error
    (random test values : Slice U64) (structured responses : Slice (alloc.vec.Vec U64))
    (lane rows stride index block coordinate : Usize)
    (rejected : statement.batch_gold_response_comparison random test values lane rows stride index block coordinate =
      ok false) :
    statement.batch_gold_vector_native_coordinate random test values structured responses
      lane rows stride index block coordinate = ok (.Err .Random) := by
  simp [statement.batch_gold_vector_native_coordinate, rejected]

/-- The first failed structured comparison exits the response scan with its own error. -/
theorem batch_gold_vector_native_structured_error
    (values weights encoded : Slice U64) (lane rows stride index block coordinate : Usize)
    (iter next : core.iter.adapters.zip.Zip (core.slice.iter.Iter (alloc.vec.Vec U64))
      (core.slice.iter.Iter (alloc.vec.Vec U64)))
    (weightGroup responseGroup : alloc.vec.Vec U64)
    (fetched : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64))
      (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64)) iter =
        ok (some (weightGroup, responseGroup), next))
    (weightsRead : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64)
      weightGroup { start := 0#usize, «end» := weightGroup.len } = ok weights)
    (encodedRead : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64)
      responseGroup { start := 0#usize, «end» := responseGroup.len } = ok encoded)
    (rejected : statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate =
      ok false) :
    statement.batch_gold_vector_native_coordinate_loop iter values lane rows stride index block coordinate =
      ok (.Err .Structured) := by
  unfold statement.batch_gold_vector_native_coordinate_loop
  rw [loop]
  simp [statement.batch_gold_vector_native_coordinate_loop.body, fetched, weightsRead, encodedRead, rejected]

private theorem batch_loop_unfold {State Output : Type} (body : State → Result (ControlFlow State Output))
    (state : State) :
    loop body state = match body state with
      | ok (.cont next) => loop body next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  rw [loop]
  cases body state with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- Erasing the error payload of the structured-response scan preserves every verdict. -/
theorem batch_gold_vector_native_groups_erasure
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter (alloc.vec.Vec U64))
      (core.slice.iter.Iter (alloc.vec.Vec U64)))
    (values : Slice U64) (lane rows stride index block coordinate : Usize) :
    statement.batch_gold_vector_native_coordinate_loop iter values lane rows stride index block coordinate =
      (do
        let passed ← statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate
        ok (if passed then .Ok () else .Err .Structured)) := by
  unfold statement.batch_gold_vector_native_coordinate_loop statement.batch_gold_vector_coordinate_worker_loop
  rw [batch_loop_unfold (statement.batch_gold_vector_native_coordinate_loop.body values lane rows stride index block coordinate),
    batch_loop_unfold (statement.batch_gold_vector_coordinate_worker_loop.body values lane rows stride index block coordinate)]
  have step := batch_zip_next_exact iter
  generalize fetched : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64))
    (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec U64)) iter = result at step
  cases result with
  | fail error => simp at step
  | div => simp at step
  | ok item =>
    obtain ⟨item, next⟩ := item
    simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at step
    cases remaining : batchZipRemaining iter with
    | nil =>
      have empty : item = none := step.1.trans (by rw [remaining]; rfl)
      simp [statement.batch_gold_vector_native_coordinate_loop.body,
        statement.batch_gold_vector_coordinate_worker_loop.body, fetched, empty, bind_tc_ok]
    | cons pair rest =>
      have current : item = some pair := step.1.trans (by rw [remaining]; rfl)
      have later : batchZipRemaining next = rest := step.2.trans (by rw [remaining]; rfl)
      obtain ⟨weights, readWeights, _⟩ := batch_group_full_slice pair.1
      obtain ⟨encoded, readEncoded, _⟩ := batch_group_full_slice pair.2
      obtain ⟨weightGroup, responseGroup⟩ := pair
      simp only [statement.batch_gold_vector_native_coordinate_loop.body,
        statement.batch_gold_vector_coordinate_worker_loop.body, fetched, current, bind_tc_ok,
        readWeights, readEncoded]
      cases compared : statement.batch_gold_response_comparison weights encoded values lane rows stride index block coordinate with
      | fail error => rfl
      | div => rfl
      | ok passed =>
        cases passed with
        | false => rfl
        | true =>
          exact batch_gold_vector_native_groups_erasure next values lane rows stride index block coordinate
termination_by (batchZipRemaining iter).length
decreasing_by rw [later, remaining]; simp

/-- Both extracted coordinate workers accept the same inputs and share any operational failure. -/
theorem batch_gold_vector_native_coordinate_erasure
    (random test values : Slice U64) (structured responses : Slice (alloc.vec.Vec U64))
    (lane rows stride index block coordinate : Usize) :
    (do
      let verdict ← statement.batch_gold_vector_native_coordinate random test values structured responses
        lane rows stride index block coordinate
      ok (match verdict with | .Ok _ => true | .Err _ => false)) =
    statement.batch_gold_vector_coordinate_worker random test values structured responses
      lane rows stride index block coordinate := by
  unfold statement.batch_gold_vector_native_coordinate statement.batch_gold_vector_coordinate_worker
  cases compared : statement.batch_gold_response_comparison random test values lane rows stride index block coordinate with
  | fail error => rfl
  | div => rfl
  | ok passed =>
    cases passed with
    | false => rfl
    | true =>
      let iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter (alloc.vec.Vec U64))
          (core.slice.iter.Iter (alloc.vec.Vec U64)) := ⟨⟨structured, 0⟩, ⟨responses, 0⟩⟩
      change (do
        let verdict ← statement.batch_gold_vector_native_coordinate_loop iter values lane rows stride index block coordinate
        ok (match verdict with | .Ok _ => true | .Err _ => false)) =
        statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate
      rw [batch_gold_vector_native_groups_erasure]
      cases statement.batch_gold_vector_coordinate_worker_loop iter values lane rows stride index block coordinate with
      | fail error => rfl
      | div => rfl
      | ok result => cases result <;> rfl

private def batchNativeRangeBody {E : Type} (check : Usize → Result (core.result.Result Unit E))
    (range : core.ops.range.Range Usize) :
      Result (ControlFlow (core.ops.range.Range Usize) (core.result.Result Unit E)) := do
  let fetched ← core.iter.range.IteratorRange.next core.iter.range.StepUsize range
  match fetched.1 with
  | none => ok (.done (.Ok ()))
  | some coordinate =>
    let result ← check coordinate
    match result with
    | .Ok _ => ok (.cont fetched.2)
    | .Err _ => ok (.done result)

/-- The normalized Rust range scan accepts exactly when all in-range checks accept. -/
private theorem batch_native_range_exact {E : Type} (check : Usize → Result (core.result.Result Unit E))
    (range : core.ops.range.Range Usize) (valid : Nat → Bool)
    (agrees : ∀ coordinate : Usize, range.start.val ≤ coordinate.val → coordinate.val < range.end.val →
      ∃ result, check coordinate = ok result ∧ (result = .Ok () ↔ valid coordinate.val = true)) :
    ∃ result, loop (batchNativeRangeBody check) range = ok result ∧
      (result = .Ok () ↔ ∀ coordinate, range.start.val ≤ coordinate → coordinate < range.end.val →
        valid coordinate = true) := by
  rw [batch_loop_unfold]
  by_cases nonempty : range.start.val < range.end.val
  · obtain ⟨⟨coordinate, next⟩, fetched, coordinateEq, startEq, endEq⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    subst coordinate
    obtain ⟨result, checked, verdict⟩ := agrees range.start (Nat.le_refl _) nonempty
    simp only [batchNativeRangeBody, fetched, checked, bind_tc_ok]
    cases result with
    | Err error =>
      refine ⟨.Err error, rfl, ⟨?_, ?_⟩⟩
      · intro impossible
        cases impossible
      · exact fun all => verdict.mpr (all _ (Nat.le_refl _) nonempty)
    | Ok value =>
      cases value
      have later : ∀ coordinate : Usize, next.start.val ≤ coordinate.val →
          coordinate.val < next.end.val → ∃ result, check coordinate = ok result ∧
          (result = .Ok () ↔ valid coordinate.val = true) := by
        intro coordinate after before
        exact agrees coordinate (by omega) (by rwa [endEq] at before)
      obtain ⟨result, executed, correct⟩ := batch_native_range_exact check next valid later
      refine ⟨result, executed, correct.trans ?_⟩
      constructor
      · intro tail coordinate after before
        by_cases first : coordinate = range.start.val
        · simpa only [first] using verdict.mp rfl
        · exact tail coordinate (by omega) (by rwa [endEq])
      · intro all coordinate after before
        exact all coordinate (by omega) (by rwa [← endEq])
  · obtain ⟨⟨coordinate, next⟩, exhausted, coordinateEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range (Nat.le_of_not_gt nonempty))
    subst coordinate
    simp only [batchNativeRangeBody, exhausted, bind_tc_ok]
    exact ⟨.Ok (), rfl, ⟨fun _ _ after before => (nonempty (after.trans_lt before)).elim, fun _ => rfl⟩⟩
termination_by range.end.val - range.start.val
decreasing_by rw [endEq, startEq]; omega

open FormalProof4FHE.HasteBoots in
/-- The error-preserving worker returns on prepared arrays and accepts exactly the modeled batch coordinates. -/
theorem batch_gold_vector_native_worker_exact
    (g : NativeBrakedownParameters.Geometry) (random test values : Slice Std.U64)
    (structured responses : Slice (alloc.vec.Vec Std.U64))
    (groups : List (List Std.U64 × List Std.U64)) (width rows stride index block : Std.Usize)
    (authenticated : Bool)
    (rowsAt : rows.val = g.rows)
    (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (indexBound : index.val < g.blocks)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (groupsAt : (structured.val.zip responses.val).map (fun pair => (pair.1.val, pair.2.val)) = groups) :
    ∃ result, statement.batch_gold_vector_native_worker authenticated random test values structured responses
      width rows stride index block = ok result ∧
      (result = .Ok () ↔
        (if authenticated then (List.range width.val).allM (fun lane => (List.range g.blockWidth).allM
          (batchRawCoordinate g random.val test.val values.val groups index.val lane)) else ok false) = ok true) := by
  cases authenticated with
  | false => exact ⟨.Err .Authentication, rfl, by simp⟩
  | true =>
    have zero : (0#usize : Usize).val = 0 := rfl
    let valid := NativeGoldBatchColumnWorker.coordinate g (random.val.map wireWord)
      (test.val.map wireWord) (values.val.map wireWord) (batchGroupWords groups) index.val
    have randomShape : random.val.length = width.val * g.rows := by simpa only [← rowsAt] using randomSize
    have testShape : test.val.length = width.val * g.stride := by simpa only [← strideAt] using testSize
    have valuesShape : values.val.length = g.rows * g.blockWidth := by
      simpa only [← rowsAt, ← blockAt] using valuesSize
    have groupShape : ∀ group ∈ groups, group.1.length = width.val * g.rows ∧
        group.2.length = width.val * g.stride := fun group member =>
      by simpa only [← rowsAt, ← strideAt] using groupSizes group member
    have oneLane (lane : Usize) (laneBound : lane.val < width.val) :
        ∃ result, statement.batch_gold_vector_native_lane random test values structured responses
          lane rows stride index block = ok result ∧
          (result = .Ok () ↔ ((List.range g.blockWidth).all (valid lane.val)) = true) := by
      obtain ⟨result, executed, criteria⟩ := batch_native_range_exact
        (statement.batch_gold_vector_native_coordinate random test values structured responses lane rows stride index block)
        ⟨0#usize, block⟩ (valid lane.val) (by
          intro coordinate _ coordinateBound
          have exactBool :=
            batch_gold_vector_coordinate_worker_exact g random test values structured responses groups width lane rows
              stride index block coordinate rowsAt strideAt blockAt layout laneBound indexBound coordinateBound
              randomSize testSize valuesSize groupSizes groupsAt
          rw [batch_coordinate_from_arrays g random.val test.val values.val groups width.val index.val
            lane.val coordinate.val layout indexBound laneBound (blockAt ▸ coordinateBound) randomShape testShape
            valuesShape groupShape] at exactBool
          have projected := batch_gold_vector_native_coordinate_erasure random test values structured responses
            lane rows stride index block coordinate
          rw [exactBool] at projected
          cases tested : statement.batch_gold_vector_native_coordinate random test values structured responses
              lane rows stride index block coordinate with
          | fail error => simp [tested] at projected
          | div => simp [tested] at projected
          | ok result =>
            refine ⟨result, rfl, ?_⟩
            rw [tested, bind_tc_ok] at projected
            cases result with
            | Ok value =>
              cases value
              have same : true = valid lane.val coordinate.val := Result.ok.inj projected
              rw [← same]
              simp
            | Err error =>
              have same : false = valid lane.val coordinate.val := Result.ok.inj projected
              rw [← same]
              simp)
      refine ⟨result, ?_, ?_⟩
      · unfold statement.batch_gold_vector_native_lane statement.batch_gold_vector_native_lane_loop
        have body : statement.batch_gold_vector_native_lane_loop.body random test values structured responses
            lane rows stride index block =
            batchNativeRangeBody (statement.batch_gold_vector_native_coordinate random test values
              structured responses lane rows stride index block) := by
          funext range
          unfold statement.batch_gold_vector_native_lane_loop.body batchNativeRangeBody
          cases core.iter.range.IteratorRange.next core.iter.range.StepUsize range with
          | fail error => rfl
          | div => rfl
          | ok fetched =>
            obtain ⟨item, next⟩ := fetched
            cases item with
            | none => rfl
            | some coordinate =>
              simp only [bind_tc_ok]
              cases statement.batch_gold_vector_native_coordinate random test values structured responses
                  lane rows stride index block coordinate with
              | fail error => rfl
              | div => rfl
              | ok result => cases result <;> rfl
        rw [body]
        exact executed
      · rw [criteria, List.all_eq_true, ← blockAt]
        simp only [List.mem_range, zero, Nat.zero_le, true_implies]
    obtain ⟨result, executed, criteria⟩ := batch_native_range_exact
      (fun lane => statement.batch_gold_vector_native_lane random test values structured responses lane rows stride index block)
      ⟨0#usize, width⟩ (fun lane => (List.range g.blockWidth).all (valid lane)) (by
        intro lane _ laneBound
        exact oneLane lane laneBound)
    have returned : statement.batch_gold_vector_native_worker true random test values structured responses
        width rows stride index block = ok result := by
      simp only [statement.batch_gold_vector_native_worker, eq_self, ite_true,
        statement.batch_gold_vector_native_worker_loop]
      have body : statement.batch_gold_vector_native_worker_loop.body random test values structured responses
          rows stride index block =
          batchNativeRangeBody (fun lane => statement.batch_gold_vector_native_lane random test values
            structured responses lane rows stride index block) := by
        funext range
        unfold statement.batch_gold_vector_native_worker_loop.body batchNativeRangeBody
        cases core.iter.range.IteratorRange.next core.iter.range.StepUsize range with
        | fail error => rfl
        | div => rfl
        | ok fetched =>
          obtain ⟨item, next⟩ := fetched
          cases item with
          | none => rfl
          | some lane =>
            simp only [bind_tc_ok]
            cases statement.batch_gold_vector_native_lane random test values structured responses
                lane rows stride index block with
            | fail error => rfl
            | div => rfl
            | ok result => cases result <;> rfl
      rw [body]
      exact executed
    refine ⟨result, returned, ?_⟩
    simp only [eq_self, ite_true]
    rw [criteria, batch_column_checks_from_arrays g random.val test.val values.val groups
      width.val index.val layout indexBound randomShape testShape valuesShape groupShape, Result.ok.injEq]
    simp only [NativeGoldBatchColumnWorker.check, valid, List.all_eq_true, List.mem_range, zero, Nat.zero_le, true_implies]

end HasteBootsExtractedStatement
