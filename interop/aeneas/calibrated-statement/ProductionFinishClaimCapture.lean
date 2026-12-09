namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

abbrev FinishFoldCallback :=
  core.ops.function.FnMut Unit (Slice Std.U64 × statement.GroupPair Std.U64)
    (core.result.Result (Slice Std.U64) String)

/-- Compose the extracted finish operations for one selected response.
The fold callback operates on the packed table's word buffer. -/
def extractedFinishClaim (guard : Std.Usize → Std.Usize → Std.Usize → Result Std.U8)
    (fold : FinishFoldCallback) (copy : core.marker.Copy Std.U64) (numVars left width : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (response value : Slice Std.U64) : Result (core.result.Result Unit String) := do
  let (remaining, cols, length) ← claim_compare.response_dimensions numVars left width
  let initial ← alloc.vec.from_elem core.clone.CloneU64 0#u64 length
  let packed ← response_transpose.copy_response_rows copy response cols width (alloc.vec.Vec.deref initial)
  let allowed ← guard remaining width (Slice.len packed)
  if allowed ≠ 0#u8 then
    ok (.Err "invalid response shape")
  else
    let folded ← statement.finish_fold_suffix fold query left packed ()
    let finished : core.result.Result (alloc.vec.Vec Std.U64) String :=
      match folded with
      | .Err error => .Err error
      | .Ok words => .Ok ⟨words.val, words.property⟩
    claim_compare.batch_check_finished_claim
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
      finished value "incorrect batch opening value"

open FormalProof4FHE.HasteBoots in
/-- A successful modeled finish determines the complete extracted claim
verdict, from allocation and transpose through the final comparison. -/
theorem extracted_finish_claim_exact {C : Type} (target : System.Platform.numBits = 64)
    (guard : Std.Usize → Std.Usize → Std.Usize → Result Std.U8)
    (guardAt : ∀ (numVars width : Std.Usize) (values : Slice Std.U64) (table : NativeGoldPackedFold.Table),
      numVars.val = table.numVars → width.val = table.width →
      table.values = values.val.map wireWord → NativeGoldPackedFold.validate table = true →
      guard numVars width (Slice.len values) = ok 0#u8)
    (fold : core.marker.Copy Std.U64 → Std.Usize → FinishFoldCallback)
    (foldAt : ∀ (copy : core.marker.Copy Std.U64) (width left : Std.Usize)
        (query : Slice (statement.GroupPair Std.U64)) (input : Slice Std.U64),
      left.val ≤ query.length → 0 < width.val →
      ∀ table final : NativeGoldPackedFold.Table, width.val = table.width →
      NativeGoldPackedFold.loop table ((query.val.drop left.val).map (fun pair =>
        packedRawPair width (pair.zero.values.val, pair.one.values.val))) = some final →
      statement.finish_fold_suffix (fold copy width) query left input () =
        statement.finish_fold_suffix (nttPackedFoldCallback copy width) query left input ())
    (params : NativeBrakedownContext.Parameters C)
    (queryModel : NativeGoldPcsWire.Query) (claimed : NativeLookupRequestWire.Row)
    (copy : core.marker.Copy Std.U64)
    (numVars left width : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (response value : Slice Std.U64)
    (numAt : numVars.val = params.numVariables.val)
    (leftAt : left.val = params.leftVariables.val)
    (widthAt : width.val = params.width.val)
    (queryAt : query.val.map (fun pair =>
      packedRawPair width (pair.zero.values.val, pair.one.values.val)) = queryModel.models)
    (claimedAt : claimed.val = value.val.map wireWord)
    (expected : List NativeFieldRepresentation.GoldWord)
    (success : NativeGoldPcsArithmetic.finish params.numVariables.val params.width.val params.leftVariables.val
      queryModel.models (response.val.map wireWord) = some expected) :
    extractedFinishClaim guard (fold copy width) copy numVars left width query response value =
      ok (if NativeGoldPcsClaim.verify params queryModel (response.val.map wireWord) claimed = .ok ()
        then .Ok () else .Err "incorrect batch opening value") := by
  have evaluated := success
  unfold NativeGoldPcsArithmetic.finish at evaluated
  split at evaluated
  next parameters =>
    dsimp only at evaluated
    split at evaluated
    next responseShape =>
      have queryLength : query.length = numVars.val := by
        simpa only [← queryAt, List.length_map, numAt] using parameters.2.2
      have ordered : left.val ≤ numVars.val := by
        simpa only [leftAt, numAt] using parameters.2.1
      have shiftFits : numVars.val - left.val < 64 := by
        rw [leftAt, numAt]
        have := parameters.1
        omega
      have responseSize : response.length = width.val * 2 ^ (numVars.val - left.val) := by
        simpa only [List.length_map, widthAt, numAt, leftAt] using responseShape
      obtain ⟨remaining, cols, length, dimensions, remainingAt, colsAt, lengthAt⟩ :=
        response_dimensions_exact target numVars left width ordered shiftFits
          (by rw [← responseSize]; exact response.length_ineq)
      obtain ⟨initial, allocated, _, initialSize⟩ := WP.spec_imp_exists
        (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 length rfl)
      have initialLength : (alloc.vec.Vec.deref initial).length = cols.val * width.val := by
        change initial.length = _
        rw [initialSize, lengthAt, Nat.mul_comm]
      obtain ⟨packed, copied, packedAt⟩ := copy_response_rows_model copy response
        (alloc.vec.Vec.deref initial) cols width wireWord (by rw [colsAt, responseSize]) initialLength
      unfold NativeGoldPackedFold.evaluate at evaluated
      split at evaluated
      next validShape =>
        obtain ⟨final, loop, completed⟩ := Option.map_eq_some_iff.mp evaluated
        have suffixAt : ((query.val.drop left.val).map
            (fun pair => (pair.zero.values.val, pair.one.values.val))).map (packedRawPair width) =
            queryModel.models.drop params.leftVariables.val := by
          simp only [← queryAt, ← leftAt, ← List.map_drop, List.map_map, Function.comp_def]
        rw [← suffixAt] at loop
        have input : NativeGoldPcsArithmetic.transpose params.width.val
            (2 ^ (params.numVariables.val - params.leftVariables.val)) (response.val.map wireWord) =
              packed.val.map wireWord := by
          simpa only [colsAt, widthAt, numAt, leftAt] using packedAt.symm
        have allowed := guardAt remaining width packed
          ⟨params.numVariables.val - params.leftVariables.val, params.width.val,
            NativeGoldPcsArithmetic.transpose params.width.val
              (2 ^ (params.numVariables.val - params.leftVariables.val)) (response.val.map wireWord)⟩
          (by simpa only [numAt, leftAt] using remainingAt) widthAt input
          ((Bool.and_eq_true_iff.mp validShape).1)
        obtain ⟨out, folded, words⟩ := packed_buffer_suffix_exact copy width _ packed _ final widthAt input loop
        have inside : left.val ≤ query.length := queryLength ▸ ordered
        have positive : 0 < width.val := by
          have shape := (NativeGoldPackedFold.validate_iff _).mp (Bool.and_eq_true_iff.mp validShape).1
          rw [widthAt]
          exact Nat.pos_of_ne_zero shape.2.1
        let table : NativeGoldPackedFold.Table :=
          ⟨params.numVariables.val - params.leftVariables.val, params.width.val,
            NativeGoldPcsArithmetic.transpose params.width.val
              (2 ^ (params.numVariables.val - params.leftVariables.val)) (response.val.map wireWord)⟩
        have nativeLoop : NativeGoldPackedFold.loop table
            ((query.val.drop left.val).map (fun pair =>
              packedRawPair width (pair.zero.values.val, pair.one.values.val))) = some final := by
          simpa only [table, List.map_map, Function.comp_def] using loop
        have traversed := (foldAt copy width left query packed inside positive table final widthAt nativeLoop).trans
          (finish_packed_fold_suffix_exact copy width left query packed out inside folded)
        have checked := single_claim_verdict params queryModel (response.val.map wireWord) claimed
          ⟨out.val, out.property⟩ value claimedAt (success.trans (congrArg some (words.trans completed).symm))
        simp only [extractedFinishClaim, dimensions, allocated, copied, allowed, traversed, bind_tc_ok, ne_eq, eq_self, not_true_eq_false, ite_false,
          batch_check_finished_claim_exact, checked]
        by_cases valid : NativeGoldPcsClaim.verify params queryModel (response.val.map wireWord) claimed = .ok () <;> simp [valid]
      next => contradiction
    next => contradiction
  next => contradiction

end HasteBootsExtractedStatement
