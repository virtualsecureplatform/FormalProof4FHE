namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

def goldWeightPairModel (pair : statement.GroupPair Std.U64) : NativeGoldCoefficientsQuery.Pair :=
  ⟨goldWeightMatrixModel pair.zero, goldWeightMatrixModel pair.one⟩

private theorem gold_weight_pair_dimensions_exact (target : System.Platform.numBits = 64)
    (pair : statement.GroupPair Std.U64) (width : Std.Usize) :
    pair.dimensions_valid width =
      ok (NativeGoldMatrix.validate (goldWeightPairModel pair).zero width.val &&
        NativeGoldMatrix.validate (goldWeightPairModel pair).one width.val) := by
  simp only [statement.GroupPair.dimensions_valid, gold_weight_matrix_dimensions_exact target,
    bind_tc_ok, goldWeightPairModel]
  cases NativeGoldMatrix.validate (goldWeightMatrixModel pair.zero) width.val <;> rfl

private theorem weight_products_length (matrix : NativeGoldMatrix.Matrix)
    (source result : List NativeGoldMatrix.Matrix) (run : NativeGoldMatrixWeights.products matrix source = some result) :
    result.length = source.length := by
  induction source generalizing result with
  | nil =>
    have same : [] = result := Option.some.inj run
    rw [← same]
  | cons head tail ih =>
    cases product : NativeGoldMatrixProduct.mul matrix head with
    | none => simp [NativeGoldMatrixWeights.products, product] at run
    | some entry =>
      rw [NativeGoldMatrixWeights.products, product, Option.bind_some] at run
      obtain ⟨rest, restAt, rfl⟩ := Option.map_eq_some_iff.mp run
      simp only [List.length_cons, ih rest restAt]

private theorem weight_step_length (width : Nat) (pair : NativeGoldCoefficientsQuery.Pair)
    (source result : List NativeGoldMatrix.Matrix) (run : NativeGoldMatrixWeights.step width pair source = some result) :
    result.length = 2 * source.length := by
  unfold NativeGoldMatrixWeights.step at run
  split at run
  · obtain ⟨zero, zeroAt, one, oneAt, rfl⟩ := by
      simpa only [Option.bind_eq_some_iff, Option.map_eq_some_iff] using run
    rw [List.length_append, weight_products_length _ _ _ zeroAt, weight_products_length _ _ _ oneAt]
    omega
  · contradiction

/-- The extracted pair step checks both input shapes and calls the two
product blocks with the original zero and one matrices. -/
theorem gold_matrix_weight_step_exact {E F : Type} (target : System.Platform.numBits = 64)
    (call : core.ops.function.Fn F (statement.GroupMatrix Std.U64 × statement.GroupMatrix Std.U64)
      (core.result.Result (statement.GroupMatrix Std.U64) E))
    (multiply : F) (pair : statement.GroupPair Std.U64) (width : Std.Usize)
    (weights : Slice (statement.GroupMatrix Std.U64)) (invalid : E)
    (fits : 2 * weights.val.length ≤ Std.Usize.max)
    (calls : ∀ left right, ∃ returned, call.call multiply (left, right) = ok returned ∧
      (match returned with | .Ok value => some (goldWeightMatrixModel value) | .Err _ => none) =
        NativeGoldMatrixProduct.mul (goldWeightMatrixModel left) (goldWeightMatrixModel right)) :
    ∃ returned, statement.GroupPair.weight_products call pair width weights invalid multiply = ok returned ∧
      decodedWeightProducts goldWeightMatrixModel returned =
        NativeGoldMatrixWeights.step width.val (goldWeightPairModel pair) (weights.val.map goldWeightMatrixModel) ∧
      ∀ next, returned = .Ok next → next.val.length = 2 * weights.val.length := by
  let valid := NativeGoldMatrix.validate (goldWeightPairModel pair).zero width.val &&
    NativeGoldMatrix.validate (goldWeightPairModel pair).one width.val
  have checked : pair.dimensions_valid width = ok valid := gold_weight_pair_dimensions_exact target pair width
  by_cases accepted : valid = true
  · let zeroCall := statement.GroupPair.weight_products.closure.Insts.CoreOpsFunctionFnTupleSharedGroupMatrixResultGroupMatrixE call
    let oneCall := statement.GroupPair.weight_products.closure_1.Insts.CoreOpsFunctionFnTupleSharedGroupMatrixResultGroupMatrixE call
    obtain ⟨returned, ran, modelAt⟩ := matrix_weight_product_blocks_exact zeroCall oneCall weights
      (multiply, pair) (multiply, pair) goldWeightMatrixModel (goldWeightMatrixModel pair.zero)
      (goldWeightMatrixModel pair.one) fits
      (by
        intro right _
        obtain ⟨entry, produced, contents⟩ := calls pair.zero right
        exact ⟨entry, produced, by cases entry <;> exact contents⟩)
      (by
        intro right _
        obtain ⟨entry, produced, contents⟩ := calls pair.one right
        exact ⟨entry, produced, by cases entry <;> exact contents⟩)
    have modeled : decodedWeightProducts goldWeightMatrixModel returned =
        NativeGoldMatrixWeights.step width.val (goldWeightPairModel pair) (weights.val.map goldWeightMatrixModel) := by
      unfold NativeGoldMatrixWeights.step
      change _ = if valid then _ else _
      rw [ite_eq_left accepted]
      exact modelAt
    refine ⟨returned, ?_, modeled, ?_⟩
    · simp only [statement.GroupPair.weight_products, checked, bind_tc_ok, ite_eq_left accepted]
      exact ran
    · intro next success
      rw [success] at modeled
      have length := weight_step_length width.val (goldWeightPairModel pair) (weights.val.map goldWeightMatrixModel)
        (next.val.map goldWeightMatrixModel) modeled.symm
      simpa only [List.length_map] using length
  · refine ⟨.Err invalid, ?_, ?_, by intro _ impossible; contradiction⟩
    · simp only [statement.GroupPair.weight_products, checked, bind_tc_ok, ite_eq_right accepted]
    · unfold NativeGoldMatrixWeights.step
      change none = if valid then _ else _
      rw [ite_eq_right accepted]

private def goldWeightBinaryMultiply (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) :
    core.ops.function.Fn Unit (statement.GroupMatrix Std.U64 × statement.GroupMatrix Std.U64)
      (core.result.Result (statement.GroupMatrix Std.U64) Unit) :=
  let run (args : statement.GroupMatrix Std.U64 × statement.GroupMatrix Std.U64) :=
    (goldWeightMultiplyCallback copy copyOp zero args.1).call () args.2
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => run⟩
      call_mut := fun state args => do
        let product ← run args
        ok (product, state) }
    call := fun _ => run }

def goldWeightStepCallback (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (width : Std.Usize) :
    core.ops.function.Fn Unit (statement.GroupPair Std.U64 × Slice (statement.GroupMatrix Std.U64))
      (core.result.Result (alloc.vec.Vec (statement.GroupMatrix Std.U64)) Unit) :=
  let run (args : statement.GroupPair Std.U64 × Slice (statement.GroupMatrix Std.U64)) :=
    statement.GroupPair.weight_products (goldWeightBinaryMultiply copy copyOp zero) args.1 width args.2 () ()
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => run⟩
      call_mut := fun state args => do
        let weights ← run args
        ok (weights, state) }
    call := fun _ => run }

/-- From the identity input, the live pair checks and checked matrix products
drive the extracted full-query expansion. -/
theorem gold_matrix_weights_from_identity_exact
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (width : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (initial : alloc.vec.Vec (statement.GroupMatrix Std.U64))
    (fits : 2 ^ query.val.length * initial.val.length ≤ Std.Usize.max)
    (identityAt : NativeGoldMatrixWeights.start width.val = some (NativeGoldMatrixWeights.identity width.val))
    (initialAt : initial.val.map goldWeightMatrixModel = [NativeGoldMatrixWeights.identity width.val]) :
    ∃ returned, statement.matrix_weights_expand (goldWeightStepCallback copy copyOp zero width)
        query initial () = ok returned ∧
      decodedWeightProducts goldWeightMatrixModel returned =
        NativeGoldMatrixWeights.weights width.val (query.val.map goldWeightPairModel) := by
  apply matrix_weights_expand_from_identity_exact _ _ _ _ _ _ _ fits identityAt initialAt
  intro pair _ weights fitsStep
  obtain ⟨returned, ran, modeled, lengthAt⟩ :=
    gold_matrix_weight_step_exact target (goldWeightBinaryMultiply copy copyOp zero) () pair width
      (alloc.vec.Vec.deref weights) () fitsStep (by
        intro left right
        obtain ⟨entry, produced, contents⟩ :=
          gold_weight_multiply_callback_exact target copy copyOp cloneZero zero zeroAt left right
        exact ⟨entry, produced, by cases entry <;> exact contents⟩)
  exact ⟨returned, ran, modeled, fun next success => Nat.le_of_eq (lengthAt next success)⟩

end HasteBootsExtractedStatement
