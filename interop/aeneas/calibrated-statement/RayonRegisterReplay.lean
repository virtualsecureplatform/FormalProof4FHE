namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The compiled midpoint and byte offsets implement the extracted split
on the checked zip. Both children retain the original sampled job order. -/
theorem rayon_register_split_replay {E : Type} (indices : List Nat)
    (columns : List NativeGoldColumnAuthentication.Column) (jobs : List NativeGoldColumnWorker.Job)
    (attached : NativeGoldPcsWorkers.attach indices columns = some jobs)
    (length : Std.Usize) (word : BitVec 64) (flag : Bool)
    (lengthEq : length.val = jobs.length) (wordEq : word.toNat = jobs.length)
    (allocated : word.toNat * 48 < 2^64) :
    let split := NativeGoldPcsPaths.registerSplit word
    let mid := split.1.toNat
    (∃ extracted, statement.rayon_control.bridge_midpoint length = ok extracted ∧ extracted.val = mid) ∧
    split.2.1.toNat = jobs.length - mid ∧
    split.2.2.1.toNat = mid*48 ∧ split.2.2.2.toNat = mid*8 ∧
    NativeGoldPcsWorkers.attach (indices.take mid) (columns.take mid) = some (jobs.take mid) ∧
    NativeGoldPcsWorkers.attach (indices.drop mid) (columns.drop mid) = some (jobs.drop mid) ∧
    RayonStep (E := E) flag (.folder [] jobs) flag
      (.split (.folder [] (jobs.take mid)) (.folder [] (jobs.drop mid))) := by
  have offsets := NativeGoldPcsPaths.registerSplit_exact word allocated
  have mid := offsets.1.trans (congrArg (· / 2) wordEq)
  have paired := NativeGoldPcsPaths.registerSplit_jobs indices columns jobs attached word wordEq allocated
  obtain ⟨extracted, divided, value, _⟩ := rayon_bridge_midpoint_replay (E := E) jobs flag length lengthEq
  refine ⟨⟨extracted, divided, value.trans mid.symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mid, wordEq] using offsets.2.1
  · simpa only [mid, wordEq] using offsets.2.2.1
  · simpa only [mid, wordEq] using offsets.2.2.2
  · simpa only [mid] using paired.1
  · simpa only [mid] using paired.2
  · simpa only [List.take_append_drop] using
      (RayonStep.split (E := E) (jobs.take (NativeGoldPcsPaths.registerSplit word).1.toNat)
        (jobs.drop (NativeGoldPcsPaths.registerSplit word).1.toNat) flag)

private def rayonRegisterResult (error : Option (BitVec 64 × BitVec 64)) :
    core.result.Result Unit (BitVec 64 × BitVec 64) :=
  match error with
  | none => .Ok ()
  | some value => .Err value

/-- The register pair selected by the conditional moves is the same pointer
and length selected by the extracted join reducer. -/
theorem rayon_register_join_exact (left right : BitVec 64 × BitVec 64) :
    statement.rayon_control.join_results
      (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError left),
       rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError right)) =
    ok (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError (NativeGoldPcsPaths.registerJoin left right))) := by
  rw [NativeGoldPcsPaths.registerJoin_exact]
  cases NativeGoldPcsPaths.decodeRegisterError left <;>
    cases NativeGoldPcsPaths.decodeRegisterError right <;> rfl

/-- Decode the shared Boolean byte after the worker's publication. Only an
error path stores a new byte, and an existing true flag stays true. -/
theorem rayon_register_cancel_exact (result : BitVec 64 × BitVec 64) (flag : BitVec 8) :
    (do
      let control ← statement.rayon_control.result_branch
        (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result))
      statement.rayon_control.publish_cancel control (flag != 0)) =
    ok ((if result.1 = 0 then flag else (1 : BitVec 8)) != 0) := by
  by_cases success : result.1 = 0
  · simp only [NativeGoldPcsPaths.decodeRegisterError, ite_eq_left success, rayonRegisterResult,
      statement.rayon_control.result_branch, bind_tc_ok, statement.rayon_control.publish_cancel]
  · simp only [NativeGoldPcsPaths.decodeRegisterError, ite_eq_right success, rayonRegisterResult,
      statement.rayon_control.result_branch, bind_tc_ok, statement.rayon_control.publish_cancel]
    rfl

end HasteBootsExtractedStatement
