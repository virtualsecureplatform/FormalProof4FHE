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
    ite_true, ite_eq_right evaluationSide]

/-- A successful dispatcher return identifies both accepting PCS calls and
the exact callback state passed from the coefficient opening to evaluation. -/
theorem ntt_verify_opening_inputs_acceptance_iff {Q R P E F : Type}
    (openBatch : core.ops.function.FnMut F (Std.Usize × Slice Q × Slice R × P)
      (core.result.Result Unit E))
    (queries : Slice Q) (coefficientValues evaluationValues : Slice R)
    (coefficientOpening evaluationOpening : P) (start : F) :
    statement.ntt_verify_opening_inputs openBatch queries coefficientValues evaluationValues
        coefficientOpening evaluationOpening start = ok (.Ok ()) ↔
      ∃ middle final,
        openBatch.call_mut start (0#usize, queries, coefficientValues, coefficientOpening) =
          ok (.Ok (), middle) ∧
        openBatch.call_mut middle (1#usize, queries, evaluationValues, evaluationOpening) =
          ok (.Ok (), final) := by
  unfold statement.ntt_verify_opening_inputs
  constructor
  · intro accepted
    cases first : openBatch.call_mut start (0#usize, queries, coefficientValues, coefficientOpening) with
    | fail _ | div => simp [first] at accepted
    | ok coefficient =>
      obtain ⟨verdict, middle⟩ := coefficient
      cases verdict with
      | Err error =>
        simp only [first, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
        change ok (.Err error : core.result.Result Unit E) = ok (.Ok ()) at accepted
        cases Result.ok.inj accepted
      | Ok value =>
        cases value
        cases second : openBatch.call_mut middle (1#usize, queries, evaluationValues, evaluationOpening) with
        | fail _ | div => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch] at accepted
        | ok evaluation =>
          obtain ⟨verdict, final⟩ := evaluation
          cases verdict with
          | Err error =>
            simp only [first, second, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at accepted
            change ok (.Err error : core.result.Result Unit E) = ok (.Ok ()) at accepted
            cases Result.ok.inj accepted
          | Ok value => cases value; exact ⟨middle, final, rfl, second⟩
  · rintro ⟨middle, final, first, second⟩
    simp only [first, second, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

end HasteBootsExtractedStatement
