namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private theorem matrix_weights_expand_loop_unfold {W P E F : Type}
    (call : core.ops.function.Fn F (P × Slice W) (core.result.Result (alloc.vec.Vec W) E))
    (query : Slice P) (weights : alloc.vec.Vec W) (expand : F) (index : Std.Usize) :
    statement.matrix_weights_expand_loop call query weights expand index =
      match statement.matrix_weights_expand_loop.body call query expand weights index with
      | ok (.cont (updated, next)) =>
        statement.matrix_weights_expand_loop call query updated expand next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.matrix_weights_expand_loop
  rw [loop]
  dsimp only
  cases statement.matrix_weights_expand_loop.body call query expand weights index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The live expansion traverses the complete query in its original order.
The capacity bound supplies the checked doubling budget at every step. -/
theorem matrix_weights_expand_exact {W P E F : Type}
    (call : core.ops.function.Fn F (P × Slice W) (core.result.Result (alloc.vec.Vec W) E))
    (query : Slice P) (initial : alloc.vec.Vec W) (expand : F)
    (decode : W → NativeGoldMatrix.Matrix) (decodePair : P → NativeGoldCoefficientsQuery.Pair)
    (width : Nat) (fits : 2 ^ query.val.length * initial.val.length ≤ Std.Usize.max)
    (calls : ∀ pair ∈ query.val, ∀ weights : alloc.vec.Vec W,
      2 * weights.val.length ≤ Std.Usize.max →
      ∃ returned, call.call expand (pair, alloc.vec.Vec.deref weights) = ok returned ∧
        decodedWeightProducts decode returned =
          NativeGoldMatrixWeights.step width (decodePair pair) (weights.val.map decode) ∧
        (∀ next, returned = .Ok next → next.val.length ≤ 2 * weights.val.length)) :
    ∃ returned, statement.matrix_weights_expand call query initial expand = ok returned ∧
      decodedWeightProducts decode returned =
        NativeGoldMatrixWeights.loop width (query.val.map decodePair) (initial.val.map decode) := by
  have traverse (remaining : Nat) (weights : alloc.vec.Vec W) (index : Std.Usize)
      (count : query.val.length - index.val = remaining)
      (capacity : 2 ^ remaining * weights.val.length ≤ Std.Usize.max) :
      ∃ returned, statement.matrix_weights_expand_loop call query weights expand index = ok returned ∧
        decodedWeightProducts decode returned =
          NativeGoldMatrixWeights.loop width ((query.val.drop index.val).map decodePair) (weights.val.map decode) := by
    induction remaining generalizing weights index with
    | zero =>
      have exhausted : query.val.length ≤ index.val := by omega
      have guard : ¬ index < Slice.len query := by
        change ¬ index.val < query.val.length
        omega
      refine ⟨.Ok weights, ?_, ?_⟩
      · rw [matrix_weights_expand_loop_unfold]
        simp only [statement.matrix_weights_expand_loop.body, ite_eq_right guard]
      · simp [List.drop_of_length_le exhausted, NativeGoldMatrixWeights.loop, decodedWeightProducts]
    | succ remaining ih =>
      have inside : index.val < query.val.length := by omega
      have guard : index < Slice.len query := inside
      have doubled : 2 ^ remaining * (2 * weights.val.length) ≤ Std.Usize.max := by
        simpa only [pow_succ, Nat.mul_assoc] using capacity
      have fitsStep : 2 * weights.val.length ≤ Std.Usize.max := by
        have positive : 0 < (2 : Nat)^remaining := by positivity
        have bound := Nat.mul_le_mul_right (2 * weights.val.length) (Nat.succ_le_of_lt positive)
        rw [Nat.one_mul] at bound
        exact bound.trans doubled
      obtain ⟨pair, read, readAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec query index inside)
      obtain ⟨result, ran, modeled, lengthAt⟩ :=
        calls pair (readAt ▸ List.getElem_mem inside) weights fitsStep
      have suffix : query.val.drop index.val = pair :: query.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, ← readAt]
      cases result with
      | Err error =>
        refine ⟨.Err error, ?_, ?_⟩
        · rw [matrix_weights_expand_loop_unfold]
          simp [statement.matrix_weights_expand_loop.body, guard, read, ran,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        · simp [suffix, NativeGoldMatrixWeights.loop, ← modeled, decodedWeightProducts]
      | Ok nextWeights =>
        have nextCapacity : 2 ^ remaining * nextWeights.val.length ≤ Std.Usize.max :=
          (Nat.mul_le_mul_left _ (lengthAt nextWeights rfl)).trans doubled
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by
            have room := query.length_ineq
            change query.val.length ≤ Std.Usize.max at room
            exact (Nat.succ_le_of_lt inside).trans room))
        change next.val = index.val + 1 at nextAt
        obtain ⟨returned, continued, result⟩ := ih nextWeights next (by omega) nextCapacity
        refine ⟨returned, ?_, ?_⟩
        · rw [matrix_weights_expand_loop_unfold]
          simp [statement.matrix_weights_expand_loop.body, guard, read, ran,
            core.result.Result.Insts.CoreOpsTry.branch, advanced, continued]
        · rw [result, nextAt, suffix, List.map_cons, NativeGoldMatrixWeights.loop, ← modeled]
          rfl
  simpa only [statement.matrix_weights_expand, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] using
    traverse query.val.length initial 0#usize (by simp) fits

/-- Starting the extracted query traversal at the verified identity yields
the complete model weight list for the original query. -/
theorem matrix_weights_expand_from_identity_exact {W P E F : Type}
    (call : core.ops.function.Fn F (P × Slice W) (core.result.Result (alloc.vec.Vec W) E))
    (query : Slice P) (initial : alloc.vec.Vec W) (expand : F)
    (decode : W → NativeGoldMatrix.Matrix) (decodePair : P → NativeGoldCoefficientsQuery.Pair)
    (width : Nat) (fits : 2 ^ query.val.length * initial.val.length ≤ Std.Usize.max)
    (identityAt : NativeGoldMatrixWeights.start width = some (NativeGoldMatrixWeights.identity width))
    (initialAt : initial.val.map decode = [NativeGoldMatrixWeights.identity width])
    (calls : ∀ pair ∈ query.val, ∀ weights : alloc.vec.Vec W,
      2 * weights.val.length ≤ Std.Usize.max →
      ∃ returned, call.call expand (pair, alloc.vec.Vec.deref weights) = ok returned ∧
        decodedWeightProducts decode returned =
          NativeGoldMatrixWeights.step width (decodePair pair) (weights.val.map decode) ∧
        (∀ next, returned = .Ok next → next.val.length ≤ 2 * weights.val.length)) :
    ∃ returned, statement.matrix_weights_expand call query initial expand = ok returned ∧
      decodedWeightProducts decode returned = NativeGoldMatrixWeights.weights width (query.val.map decodePair) := by
  obtain ⟨returned, ran, result⟩ := matrix_weights_expand_exact call query initial expand
    decode decodePair width fits calls
  exact ⟨returned, ran, by
    simpa only [NativeGoldMatrixWeights.weights, identityAt, Option.bind_some, initialAt] using result⟩

end HasteBootsExtractedStatement
