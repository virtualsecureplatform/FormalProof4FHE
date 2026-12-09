namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The opening side selects both the claimed values and the proof object. -/
def nttOpeningOperandCallback {Q R P E F : Type}
    (openBatch : core.ops.function.FnMut F (Std.Usize × Slice Q × Slice R × P)
      (core.result.Result Unit E))
    (queries : Slice Q) (coefficientValues evaluationValues : Slice R)
    (coefficientOpening evaluationOpening : P) :
    core.ops.function.FnMut F Std.Usize (core.result.Result Unit E) :=
  let args := fun index : Std.Usize => if index = 0#usize then
    (index, queries, coefficientValues, coefficientOpening)
    else (index, queries, evaluationValues, evaluationOpening)
  { FnOnceInst := ⟨fun state index => Prod.fst <$> openBatch.call_mut state (args index)⟩
    call_mut := fun state index => openBatch.call_mut state (args index) }

/-- The production dispatcher passes the first callback's state to the second
callback, with the same queries and the side-specific claim and proof. -/
theorem ntt_verify_opening_inputs_exact {Q R P E F : Type}
    (openBatch : core.ops.function.FnMut F (Std.Usize × Slice Q × Slice R × P)
      (core.result.Result Unit E))
    (queries : Slice Q) (coefficientValues evaluationValues : Slice R)
    (coefficientOpening evaluationOpening : P) (start : F) :
    statement.ntt_verify_opening_inputs openBatch queries coefficientValues evaluationValues
      coefficientOpening evaluationOpening start =
    statement.ntt_opening_tail
      (nttOpeningOperandCallback openBatch queries coefficientValues evaluationValues
        coefficientOpening evaluationOpening) start := by
  have evaluationSide : (1#usize : Std.Usize) ≠ 0#usize := by decide
  simp only [statement.ntt_verify_opening_inputs, statement.ntt_opening_tail, nttOpeningOperandCallback,
    ite_true, ite_eq_right evaluationSide]; rfl

end HasteBootsExtractedStatement
