namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The packed response allocation in Rust uses one word per lane and
remaining Boolean index. -/
theorem response_dimensions_exact (target : System.Platform.numBits = 64)
    (numVars leftVars width : Std.Usize)
    (ordered : leftVars.val ≤ numVars.val)
    (shiftFits : numVars.val - leftVars.val < 64)
    (allocationFits : width.val * 2 ^ (numVars.val - leftVars.val) ≤ Usize.max) :
    ∃ remaining cols length,
      claim_compare.response_dimensions numVars leftVars width = ok (remaining, cols, length) ∧
      remaining.val = numVars.val - leftVars.val ∧
      cols.val = 2 ^ (numVars.val - leftVars.val) ∧
      length.val = width.val * cols.val := by
  obtain ⟨remaining, sub, remainingAt, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := numVars) (y := leftVars) ordered)
  have wordFits : remaining.val < UScalarTy.Usize.numBits := by
    simpa [UScalarTy.numBits, target, remainingAt] using shiftFits
  obtain ⟨cols, shift, meaning, _⟩ :=
    WP.spec_imp_exists (Usize.ShiftLeft_spec 1#usize remaining wordFits)
  have size : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, target]
  have power : 2 ^ remaining.val < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide) (by rwa [remainingAt])
  have colsAt : cols.val = 2 ^ (numVars.val - leftVars.val) := by
    rw [meaning, size]
    change (1 <<< remaining.val) % (2 ^ 64) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt power, remainingAt]
  obtain ⟨length, mul, lengthAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := width) (y := cols) (by rwa [colsAt]))
  exact ⟨remaining, cols, length,
    by simp only [claim_compare.response_dimensions, sub, shift, mul, bind_tc_ok],
    remainingAt, colsAt, lengthAt⟩

open FormalProof4FHE.HasteBoots in
/-- A shape-matched response supplies every word of the packed input
at the dimensions computed by the Rust finish. -/
theorem finish_response_buffer_exact (target : System.Platform.numBits = 64)
    (copy : core.marker.Copy Std.U64) (response : Slice Std.U64) (numVars leftVars width : Std.Usize)
    (ordered : leftVars.val ≤ numVars.val)
    (shiftFits : numVars.val - leftVars.val < 64)
    (responseSize : response.length = width.val * 2 ^ (numVars.val - leftVars.val)) :
    ∃ remaining cols length packed,
      claim_compare.response_dimensions numVars leftVars width = ok (remaining, cols, length) ∧
      remaining.val = numVars.val - leftVars.val ∧
      cols.val = 2 ^ (numVars.val - leftVars.val) ∧
      length.val = response.length ∧
      packedResponseBuffer copy response width cols = ok packed ∧
      packed.val.map wireWord =
        NativeGoldPcsArithmetic.transpose width.val cols.val (response.val.map wireWord) := by
  obtain ⟨remaining, cols, length, ran, remainingAt, colsAt, lengthAt⟩ :=
    response_dimensions_exact target numVars leftVars width ordered shiftFits
      (by rw [← responseSize]; exact response.length_ineq)
  have sized : response.length = width.val * cols.val := by rw [colsAt, responseSize]
  obtain ⟨packed, copied, words⟩ := packed_response_buffer_exact copy response width cols sized
  exact ⟨remaining, cols, length, packed, ran, remainingAt, colsAt, lengthAt.trans sized.symm, copied, words⟩

open FormalProof4FHE.HasteBoots in
/-- The selected response from a prepared batch provides the size and
arithmetic bounds for the live Rust finish. -/
theorem prepared_batch_finish_response_buffer_exact (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (index : Fin work.binding.queries.val.length) (loaded : NativeLookupRequestWire.Row)
    (responseAt : ctx.opening.evaluations.val[
      (NativeGoldQueryGroups.group ctx.parameters.leftVariables.val work.binding.queries index).val]? = some loaded)
    (copy : core.marker.Copy Std.U64) (response : Slice Std.U64)
    (responseWords : loaded.val = response.val.map wireWord)
    (numVars leftVars width : Std.Usize)
    (numAt : numVars.val = ctx.parameters.numVariables.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (widthAt : width.val = ctx.parameters.width.val) :
    ∃ remaining cols length packed,
      claim_compare.response_dimensions numVars leftVars width = ok (remaining, cols, length) ∧
      remaining.val = ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val ∧
      cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val) ∧
      length.val = response.length ∧
      packedResponseBuffer copy response width cols = ok packed ∧
      packed.val.map wireWord =
        NativeGoldPcsArithmetic.transpose ctx.parameters.width.val cols.val loaded.val := by
  have shape := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description ctx.parameters
    work.geometry (NativeGoldBatchResponseMeaning.prepared_geometry ctx world work prepared)
  obtain ⟨stored, _, _, storedAt, _, finished, _⟩ :=
    prepared_batch_claim_finish ctx world work prepared index
  have storedEq : stored = loaded := Option.some.inj (storedAt.symm.trans responseAt)
  subst stored
  have readSize :
      loaded.val.length = ctx.parameters.width.val * 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val) := by
    unfold NativeGoldPcsArithmetic.finish at finished
    split at finished
    · dsimp only at finished
      split at finished
      · assumption
      · contradiction
    · contradiction
  have responseSize : response.length = width.val * 2 ^ (numVars.val - leftVars.val) := by
    rw [widthAt, numAt, leftAt, show response.length = (response.val.map wireWord).length by simp, ← responseWords]
    exact readSize
  have ordered : leftVars.val ≤ numVars.val := by simpa only [leftAt, numAt] using shape.basic.2.1
  have shiftFits : numVars.val - leftVars.val < 64 := by
    rw [numAt, leftAt]
    have := shape.basic.2.2.1
    omega
  simpa only [numAt, leftAt, ← widthAt, responseWords] using
    finish_response_buffer_exact target copy response numVars leftVars width ordered shiftFits responseSize

end HasteBootsExtractedStatement
