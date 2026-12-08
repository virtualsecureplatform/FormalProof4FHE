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

/-- The pinned reducer initializes both single and batch bridges with a
clear flag, minimum one, and the registry width as the split budget.
The machine comparison with all ones implements division by the source
maximum on the allocated producer range. -/
theorem rayon_register_initial_bounds (columns indices registry : BitVec 64)
    (len maximum threads : Std.Usize)
    (columnLength : columns.toNat = len.val) (indexLength : indices.toNat = len.val)
    (registryWidth : registry.toNat = threads.val)
    (sourceMaximum : maximum.val = 2^64 - 1)
    (allocated : columns.toNat * 48 < 2^64) :
    let length := if indices < columns then indices else columns
    let extra : BitVec 64 := if length = (-1 : BitVec 64) then 1 else 0
    let budget := if registry < extra then extra else registry
    length.toNat = len.val ∧
      statement.rayon_control.splitter_bounds 1#usize maximum len threads = ok (1#usize, threads) ∧
      budget.toNat = threads.val := by
  have same : indices = columns := BitVec.eq_of_toNat_eq (indexLength.trans columnLength.symm)
  have below : len.val < maximum.val := by
    rw [sourceMaximum, ← columnLength]
    omega
  have notMax : columns ≠ (-1 : BitVec 64) := by
    intro allOnes
    have value : ((-1 : BitVec 64)).toNat = 2^64 - 1 := by decide
    rw [← columnLength, allOnes, value, sourceMaximum] at below
    exact (Nat.lt_irrefl _ below)
  obtain ⟨bound, budget, initialized, boundVal, budgetVal⟩ :=
    rayon_splitter_bounds_exact 1#usize maximum len threads
  have minimum : bound = 1#usize := UScalar.eq_of_val_eq (by simpa using boundVal)
  have quota : budget = threads := by
    apply UScalar.eq_of_val_eq
    have smaller := below.trans_le (Nat.le_max_left maximum.val 1)
    simpa only [Nat.div_eq_of_lt smaller, Nat.max_zero] using budgetVal
  rw [minimum, quota] at initialized
  have zeroBelow : ¬ registry < (0 : BitVec 64) := by
    intro h
    exact Nat.not_lt_zero _ (BitVec.lt_def.mp h)
  simp only [same, ite_self, ite_eq_right notMax, ite_eq_right zeroBelow]
  exact ⟨columnLength, initialized, registryWidth⟩

/-- With a clear consumer flag, the register comparisons and shifts
implement the extracted fork decision and the budget sent to both closures. -/
theorem rayon_register_splitter_step (length splits registry : BitVec 64)
    (len budget threads : Std.Usize) (stolen : Bool)
    (lengthEq : length.toNat = len.val) (budgetEq : splits.toNat = budget.val)
    (registryEq : registry.toNat = threads.val) :
    let midpoint := length >>> (1 : Nat)
    let fork := decide ((1 : BitVec 64) ≤ midpoint) && (stolen || (splits != 0))
    let half := splits >>> (1 : Nat)
    let next := if fork then
      if stolen then (if half ≤ registry then registry else half) else half
      else splits
    ∃ extracted, statement.rayon_control.splitter_step 1#usize budget len stolen threads =
      ok (fork, extracted) ∧ extracted.val = next.toNat := by
  obtain ⟨fork, after, ran, decision, remaining⟩ :=
    rayon_splitter_step_exact 1#usize budget len stolen threads
  have shifted (word : BitVec 64) : (word >>> (1 : Nat)).toNat = word.toNat / 2 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  have positive : (splits != 0) = decide (0 < budget.val) := by
    by_cases zero : splits = 0
    · have value : budget.val = 0 := by rw [← budgetEq, zero]; rfl
      simp [zero, value]
    · have value : 0 < budget.val := by
        rw [← budgetEq]
        exact Nat.pos_of_ne_zero (fun n => zero (BitVec.eq_of_toNat_eq n))
      rw [decide_eq_true value]
      exact bne_iff_ne.mpr zero
  have restored :
      (if (splits >>> (1 : Nat)) ≤ registry then registry else splits >>> (1 : Nat)).toNat =
        max threads.val (budget.val / 2) := by
    split
    next enough =>
      have le := BitVec.le_def.mp enough
      rw [shifted, budgetEq, registryEq] at le
      rw [registryEq, Nat.max_eq_left le]
    next smaller =>
      have le : registry.toNat ≤ (splits >>> (1 : Nat)).toNat :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun h => smaller (BitVec.le_def.mpr h)))
      rw [shifted, budgetEq, registryEq] at le
      rw [shifted, budgetEq, Nat.max_eq_right le]
  have fits : ((1 : BitVec 64) ≤ length >>> (1 : Nat)) ↔ 1 ≤ len.val / 2 := by
    change (1 : Nat) ≤ (length >>> (1 : Nat)).toNat ↔ 1 ≤ len.val / 2
    rw [shifted, lengthEq]
  have sourceOne : (1#usize : Std.Usize).val = 1 := by decide
  rw [sourceOne] at decision
  dsimp only
  simp only [fits, positive]
  refine ⟨after, ?_, ?_⟩
  · rw [decision] at ran
    exact ran
  · rw [remaining, decision]
    split
    · cases stolen
      · exact ((shifted splits).trans (congrArg (· / 2) budgetEq)).symm
      · exact restored.symm
    · exact budgetEq.symm

/-- The entry flag load selects cancellation before considering a split.
A clear load selects either a fold or the extracted fork with the
compiled child lengths and updated budget. -/
theorem rayon_register_bridge_choice (length splits registry : BitVec 64)
    (flag : BitVec 8) (len budget threads : Std.Usize) (stolen : Bool)
    (lengthEq : length.toNat = len.val) (budgetEq : splits.toNat = budget.val)
    (registryEq : registry.toNat = threads.val) :
    let midpoint := length >>> (1 : Nat)
    let fork := decide ((1 : BitVec 64) ≤ midpoint) && (stolen || (splits != 0))
    let half := splits >>> (1 : Nat)
    let next := if stolen then (if half ≤ registry then registry else half) else half
    let choice := statement.rayon_control.bridge_choice (flag != 0) 1#usize budget len stolen threads
    if flag != 0 then choice = ok .Cancelled
    else if fork then
      ∃ left right remaining, choice = ok (.Fork left right remaining) ∧
        left.val = midpoint.toNat ∧ right.val = (length - midpoint).toNat ∧
        remaining.val = next.toNat
    else choice = ok .Fold := by
  dsimp only
  cases (flag != 0)
  case true => simp [statement.rayon_control.bridge_choice]
  case false =>
    obtain ⟨after, ran, next⟩ :=
      rayon_register_splitter_step length splits registry len budget threads stolen lengthEq budgetEq registryEq
    simp only [Bool.false_eq_true, ite_false]
    split
    next chosen =>
      have nextVal := next.trans (congrArg BitVec.toNat (ite_eq_left chosen))
      have two : (2#usize : Std.Usize).val ≠ 0 := by decide
      obtain ⟨left, divided, leftVal⟩ := WP.spec_imp_exists (Usize.div_spec len two)
      change left.val = len.val / 2 at leftVal
      have le : left.val ≤ len.val := by rw [leftVal]; exact Nat.div_le_self _ _
      obtain ⟨right, subtracted, rightVal⟩ := WP.spec_imp_exists (Usize.sub_spec (x := len) (y := left) le)
      have midpoint : (length >>> (1 : Nat)).toNat = left.val := by
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one, lengthEq, leftVal]
      have fits : length >>> (1 : Nat) ≤ length :=
        BitVec.le_def.mpr (by rw [midpoint, lengthEq]; exact le)
      refine ⟨left, right, after, ?_, midpoint.symm, ?_, nextVal⟩
      · simp only [statement.rayon_control.bridge_choice, Bool.false_eq_true, ite_false,
          ran, bind_tc_ok, ite_eq_left chosen, divided, subtracted]
      · rw [BitVec.toNat_sub_of_le fits, lengthEq, midpoint]
        exact rightVal.1
    next chosen =>
      simp only [statement.rayon_control.bridge_choice, Bool.false_eq_true, ite_false,
        ran, bind_tc_ok, ite_eq_right chosen]

/-- A nonzero entry load closes the branch through the cancellation exit,
leaving the other branches and both observations in the checker state. -/
theorem rayon_register_check_cancel {J E : Type} (flag : BitVec 8) (nonzero : flag ≠ 0)
    (len budget : Std.Usize) (branches : List (List Bool × RayonBridgeBranch))
    (observed : List (List Bool × RayonPublicationEvent J E))
    (path : List Bool) (found : branches.find? (fun entry => entry.1 == path) =
      some (path, .entry len budget)) :
    (do
      let cancelled ← checkRayonBridgeEvent 1#usize (branches, observed)
        (path, .publication (.loadCancel (flag != 0)))
      checkRayonBridgeEvent 1#usize cancelled (path, .publication (.observe (.exit (some true))))) =
      some (branches.filter (fun entry => entry.1 != path),
        (path, .observe (.exit (some true))) :: (path, .loadCancel true) :: observed) := by
  have read : (flag != 0) = true := bne_iff_ne.mpr nonzero
  rw [read]
  simp [checkRayonBridgeEvent, found]

/-- A clear load followed by a declined register split installs a folder.
The recorded decision keeps the original budget. -/
theorem rayon_register_check_fold {J E : Type}
    (length splits registry : BitVec 64) (len budget threads : Std.Usize) (stolen : Bool)
    (lengthEq : length.toNat = len.val) (budgetEq : splits.toNat = budget.val)
    (registryEq : registry.toNat = threads.val)
    (branches : List (List Bool × RayonBridgeBranch))
    (observed : List (List Bool × RayonPublicationEvent J E))
    (path : List Bool) (found : branches.find? (fun entry => entry.1 == path) =
      some (path, .entry len budget))
    (canMigrate : (path.isEmpty && stolen) = false)
    (declined : (decide ((1 : BitVec 64) ≤ length >>> (1 : Nat)) && (stolen || (splits != 0))) = false) :
    (do
      let ready ← checkRayonBridgeEvent 1#usize (branches, observed)
        (path, .publication (.loadCancel false))
      checkRayonBridgeEvent 1#usize ready (path, .decision stolen threads false budget)) =
      some ((path, .folding) :: branches.filter (fun entry => entry.1 != path),
        (path, .loadCancel false) :: observed) := by
  have choice := rayon_register_bridge_choice length splits registry 0 len budget threads stolen
    lengthEq budgetEq registryEq
  have clear : ((0 : BitVec 8) != 0) = false := by decide
  simp only [clear, declined, Bool.false_eq_true, ite_false] at choice
  simp [checkRayonBridgeEvent, found, choice]
  intro root
  subst path
  simpa using canMigrate

/-- The checker accepts the register-level fork and creates two entries
with the compiled lengths and the shared updated split budget. -/
theorem rayon_register_check_fork {J E : Type}
    (length splits registry : BitVec 64) (len budget threads : Std.Usize) (stolen : Bool)
    (lengthEq : length.toNat = len.val) (budgetEq : splits.toNat = budget.val)
    (registryEq : registry.toNat = threads.val)
    (branches : List (List Bool × RayonBridgeBranch))
    (observed : List (List Bool × RayonPublicationEvent J E))
    (path : List Bool) (found : branches.find? (fun entry => entry.1 == path) =
      some (path, .deciding len budget))
    (canMigrate : (path.isEmpty && stolen) = false)
    (forked : (decide ((1 : BitVec 64) ≤ length >>> (1 : Nat)) && (stolen || (splits != 0))) = true) :
    let midpoint := length >>> (1 : Nat)
    let half := splits >>> (1 : Nat)
    let next := if stolen then (if half ≤ registry then registry else half) else half
    let others := branches.filter (fun entry => entry.1 != path)
    ∃ left right remaining,
      left.val = midpoint.toNat ∧ right.val = (length - midpoint).toNat ∧ remaining.val = next.toNat ∧
      (do
        let ready ← checkRayonBridgeEvent 1#usize (branches, observed)
          (path, .decision stolen threads true remaining)
        checkRayonBridgeEvent 1#usize ready (path, .publication (.observe (.step (.split len))))) =
      some (((path ++ [false]), .entry left remaining) :: ((path ++ [true]), .entry right remaining) :: others,
        (path, .observe (.step (.split len))) :: observed) := by
  have choice := rayon_register_bridge_choice length splits registry 0 len budget threads stolen
    lengthEq budgetEq registryEq
  have clear : ((0 : BitVec 8) != 0) = false := by decide
  simp only [clear, Bool.false_eq_true, ite_false, ite_eq_left forked] at choice
  obtain ⟨left, right, remaining, branched, leftEq, rightEq, nextEq⟩ := choice
  refine ⟨left, right, remaining, leftEq, rightEq, nextEq, ?_⟩
  have othersStable : (branches.filter (fun entry => entry.1 != path)).filter (fun entry => entry.1 != path) =
      branches.filter (fun entry => entry.1 != path) := by
    rw [List.filter_filter]
    simp only [Bool.and_self]
  simp [checkRayonBridgeEvent, found, canMigrate, branched, othersStable]

/-- Once the bridge chooses to fork, its two checked producer lengths
and the length recovered by the right closure agree with native replay
at the fork's path in the whole scheduler drive. -/
theorem rayon_register_fork_atPath {J E : Type} [DecidableEq J]
    (jobs : List J) (flag observed migrated : Bool) (before : RayonDrive J E)
    (path : List Bool) (located : before.atPath path = some (.folder [] jobs))
    (minimum budget len threads left right remaining : Std.Usize)
    (positive : 0 < minimum.val) (length : len.val = jobs.length)
    (columns indices start : BitVec 64)
    (columnLength : columns.toNat = jobs.length) (indexLength : indices.toNat = jobs.length)
    (allocated : columns.toNat * 48 < 2^64)
    (forked : statement.rayon_control.bridge_choice observed minimum budget len migrated threads =
      ok (.Fork left right remaining)) :
    let word := if indices < columns then indices else columns
    let middle := (NativeGoldPcsPaths.registerSplit word).1
    middle.toNat = left.val ∧
      middle ≤ columns ∧ middle ≤ indices ∧
      (columns - middle).toNat = right.val ∧ (indices - middle).toNat = right.val ∧
      ((start + word) - (start + middle)).toNat = right.val ∧
      ∃ after, replayNativeRayonStep (.split len) path flag before = some (flag, after) ∧
        after.atPath path = some (.split (.folder [] (jobs.take middle.toNat))
          (.folder [] (jobs.drop middle.toNat))) := by
  obtain ⟨choice, ran, related⟩ :=
    rayon_bridge_choice_exact observed minimum budget len migrated threads
  rw [forked] at ran
  cases ran
  obtain ⟨_, _, leftLength, rightLength⟩ := related
  have sameLength := columnLength.trans indexLength.symm
  have same : indices = columns := BitVec.eq_of_toNat_eq sameLength.symm
  have wordEq : (if indices < columns then indices else columns) = columns := by
    rw [same, ite_self]
  have midEq : (NativeGoldPcsPaths.registerSplit columns).1.toNat = left.val := by
    rw [(NativeGoldPcsPaths.registerSplit_exact columns allocated).1, columnLength, leftLength, length]
  have rightEq : columns.toNat - columns.toNat / 2 = right.val := by
    rw [rightLength, ← midEq, (NativeGoldPcsPaths.registerSplit_exact columns allocated).1,
      columnLength, length]
  have bounds := NativeGoldPcsPaths.registerZipSplit_exact columns indices sameLength allocated
  simp only [wordEq] at bounds ⊢
  refine ⟨midEq, bounds.1, bounds.2.1, bounds.2.2.1.trans rightEq,
    bounds.2.2.2.trans (by rw [← sameLength, rightEq]),
    (NativeGoldPcsPaths.registerRightLength_exact start columns allocated).trans rightEq, ?_⟩
  obtain ⟨_, _, _, _, replayed⟩ :=
    rayon_bridge_choice_fork_replay (E := E) jobs flag observed migrated minimum budget len threads
      left right remaining positive length forked
  rw [midEq]
  exact replayNativeRayonStep_atPath (.split len) path flag flag before _ _ located replayed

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

/-- At an active folder, the compiled result registers determine both
the callback event payload and the Boolean value after publication. -/
theorem rayon_register_callback_atPath {J : Type} [DecidableEq J]
    (result : BitVec 64 × BitVec 64) (flag : BitVec 8)
    (before : RayonDrive J (BitVec 64 × BitVec 64)) (path : List Bool)
    (exits : List (List Bool))
    (taken : List (J × statement.rayon_control.Flow (BitVec 64 × BitVec 64)))
    (job : J) (rest : List J)
    (located : before.atPath path = some (.folder taken (job :: rest)))
    (fresh : path ∉ exits)
    (prior : (taken.map Prod.snd).foldlM statement.rayon_control.consume (.Continue ()) =
      ok (.Continue ())) :
    let returned := rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result)
    let next := (if result.1 = 0 then flag else (1 : BitVec 8)) != 0
    ∃ flow after, statement.rayon_control.result_branch returned = ok flow ∧
      replayNativeRayonObservation (flag != 0, before, exits) (path, .step (.callback job returned)) =
        some (next, after, exits) ∧
      after.atPath path = some (.folder (taken ++ [(job, flow)]) rest) := by
  obtain ⟨flow, next, after, branched, published, replayed, localAt⟩ :=
    rayon_callback_publication_at_path (flag != 0) before path exits taken job rest
      (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result)) located fresh prior
  have stored := rayon_register_cancel_exact result flag
  rw [branched, bind_tc_ok, published] at stored
  cases stored
  exact ⟨flow, after, branched, replayed, localAt⟩

/-- Each folder supplies its returned register pair. Every internal node
uses the compiled conditional moves on the ordered child pairs. -/
inductive RayonRegisterReturn :
    RayonReduction (BitVec 64 × BitVec 64) → BitVec 64 × BitVec 64 → Prop where
  | folder (items) (result)
      (returned : (RayonReduction.folder items).returned =
        ok (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result))) :
      RayonRegisterReturn (.folder items) result
  | join {left right a b}
      (first : RayonRegisterReturn left a) (second : RayonRegisterReturn right b) :
      RayonRegisterReturn (.join left right) (NativeGoldPcsPaths.registerJoin a b)

/-- Exhaustion or cancellation after only successful callbacks returns
the null error pointer. The length register is immaterial on success. -/
theorem rayon_register_folder_clear
    (items : List (statement.rayon_control.Flow (BitVec 64 × BitVec 64)))
    (result : BitVec 64 × BitVec 64) (null : result.1 = 0)
    (clear : items.foldlM statement.rayon_control.consume (.Continue ()) = ok (.Continue ())) :
    RayonRegisterReturn (.folder items) result := by
  apply RayonRegisterReturn.folder
  rw [RayonReduction.returned, clear, bind_tc_ok]
  have decoded : NativeGoldPcsPaths.decodeRegisterError result = none := ite_eq_left null
  rw [decoded]
  rfl

/-- Once a folder has processed only successful callbacks, its last
callback's registers also represent the returned reduction result. -/
theorem rayon_register_folder_last
    (items : List (statement.rayon_control.Flow (BitVec 64 × BitVec 64)))
    (result : BitVec 64 × BitVec 64) (flow : statement.rayon_control.Flow (BitVec 64 × BitVec 64))
    (clear : items.foldlM statement.rayon_control.consume (.Continue ()) = ok (.Continue ()))
    (branched : statement.rayon_control.result_branch
      (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result)) = ok flow) :
    RayonRegisterReturn (.folder (items ++ [flow])) result := by
  apply RayonRegisterReturn.folder
  rw [RayonReduction.returned, List.foldlM_append, clear, bind_tc_ok]
  cases decoded : NativeGoldPcsPaths.decodeRegisterError result with
  | none =>
    rw [decoded] at branched
    cases branched
    rfl
  | some error =>
    rw [decoded] at branched
    cases branched
    rfl

theorem rayon_register_return_exact {tree : RayonReduction (BitVec 64 × BitVec 64)}
    {result : BitVec 64 × BitVec 64} (returned : RayonRegisterReturn tree result) :
    tree.returned = ok (rayonRegisterResult (NativeGoldPcsPaths.decodeRegisterError result)) := by
  induction returned with
  | folder _ _ returned => exact returned
  | join _ _ first second =>
    simpa only [RayonReduction.returned, first, second, bind_tc_ok] using
      (rayon_register_join_exact _ _)

/-- A completed join keeps the left return and uses the right return
from the execution selected by its poll. Only that right execution
needs a reduction witness. -/
theorem rayon_register_polled_join
    (left right : RayonReduction (BitVec 64 × BitVec 64))
    (latch tag : BitVec 64) (queued own : BitVec 64 × BitVec 64)
    (first localResult stolenResult selected : BitVec 64 × BitVec 64)
    (leftReturned : RayonRegisterReturn left first)
    (polled : NativeGoldPcsPaths.registerRightResult latch tag queued own localResult stolenResult =
      some selected)
    (localReturned : latch ≠ 3#64 → queued = own → RayonRegisterReturn right localResult)
    (stolenReturned : latch = 3#64 → tag = 1#64 → RayonRegisterReturn right stolenResult) :
    RayonRegisterReturn (.join left right) (NativeGoldPcsPaths.registerJoin first selected) := by
  have routes :=
    (NativeGoldPcsPaths.registerRightResult_exact latch tag queued own localResult stolenResult selected).mp polled
  apply RayonRegisterReturn.join leftReturned
  rcases routes with ⟨complete, ordinary, rfl⟩ | ⟨pending, same, rfl⟩
  · exact stolenReturned complete ordinary
  · exact localReturned pending same

/-- The compiled root's null pointer implements the success gate of a
completed bridge replay, including when both subtrees return errors. -/
theorem rayon_register_bridge_return {J : Type} [DecidableEq J] (jobs : List J)
    (minimum maximum len threads : Std.Usize)
    (events : List (List Bool × RayonBridgeEvent J (BitVec 64 × BitVec 64)))
    (flag : Bool) (drive : RayonDrive J (BitVec 64 × BitVec 64))
    (replayed : replayRayonBridgeEvents jobs minimum maximum len threads events = some (flag, drive))
    (result : BitVec 64 × BitVec 64) (returned : RayonRegisterReturn drive.reduction result) :
    result.1 = 0 ↔ flag = false := by
  have verdict := rayon_bridge_events_join_return jobs minimum maximum len threads events flag drive replayed
  rw [rayon_register_return_exact returned] at verdict
  by_cases success : result.1 = 0
  · have decoded : NativeGoldPcsPaths.decodeRegisterError result = none := ite_eq_left success
    rw [decoded] at verdict
    exact ⟨fun _ => verdict.mp rfl, fun _ => success⟩
  · have decoded : NativeGoldPcsPaths.decodeRegisterError result = some result := ite_eq_right success
    rw [decoded] at verdict
    refine ⟨fun zero => (success zero).elim, fun clear => ?_⟩
    have impossible := verdict.mpr clear
    cases impossible

/-- The compiled return registers select the same verifier continuation
as the completed replay. A null pointer certifies that every assigned
job ran successfully in producer order in the reduction. -/
theorem rayon_register_bridge_gate {J A : Type} [DecidableEq J] (jobs : List J)
    (minimum maximum len threads : Std.Usize)
    (events : List (List Bool × RayonBridgeEvent J (BitVec 64 × BitVec 64)))
    (flag : Bool) (drive : RayonDrive J (BitVec 64 × BitVec 64))
    (replayed : replayRayonBridgeEvents jobs minimum maximum len threads events = some (flag, drive))
    (result : BitVec 64 × BitVec 64) (returned : RayonRegisterReturn drive.reduction result)
    (suffix : Result A) (rejected : BitVec 64 × BitVec 64 → Result A) :
    (if result.1 = 0 then suffix else rejected result) =
      (drive.reduction.returned >>= fun | .Ok _ => suffix | .Err error => rejected error) ∧
    (result.1 = 0 → drive.completed = jobs.map (fun job => (job, statement.rayon_control.Flow.Continue ()))) := by
  constructor
  · rw [rayon_register_return_exact returned, bind_tc_ok]
    by_cases success : result.1 = 0
    · have decoded : NativeGoldPcsPaths.decodeRegisterError result = none := ite_eq_left success
      rw [ite_eq_left success, decoded]
      rfl
    · have decoded : NativeGoldPcsPaths.decodeRegisterError result = some result := ite_eq_right success
      rw [ite_eq_right success, decoded]
      rfl
  · intro success
    have clear := (rayon_register_bridge_return jobs minimum maximum len threads events flag drive replayed
      result returned).mp success
    obtain ⟨_, _, timeline, _, _, native⟩ :=
      replayRayonBridgeEvents_refines jobs minimum maximum len threads events flag drive replayed
    exact (rayon_timeline_success_iff_clear jobs timeline flag drive native).2 clear

/-- The one-worker rejection sequence records the root fork, the left
head failure and the right entry cancellation. -/
def rayonSerialRejectionEvents {J E : Type} (len : Std.Usize) (job : J) (error : E) :
    List (List Bool × RayonBridgeEvent J E) :=
  [([], .publication (.loadCancel false)),
   ([], .decision false 1#usize true 0#usize),
   ([], .publication (.observe (.step (.split len)))),
   ([false], .publication (.loadCancel false)),
   ([false], .decision false 1#usize false 0#usize),
   ([false], .publication (.returnedError job error)),
   ([false], .publication .publishError),
   ([false], .publication (.observe (.exit none))),
   ([true], .publication (.loadCancel true)),
   ([true], .publication (.observe (.exit (some true))))]

/-- The root spends its only split and the two children use budget zero. -/
theorem rayon_serial_rejection_bridge {J E : Type} (len : Std.Usize)
    (nontrivial : 2 ≤ len.val) (job : J) (error : E) :
    checkRayonBridgeEvents 1#usize len len 1#usize (rayonSerialRejectionEvents len job error) =
      some [([], .loadCancel false), ([], .observe (.step (.split len))),
        ([false], .loadCancel false), ([false], .returnedError job error),
        ([false], .publishError), ([false], .observe (.exit none)),
        ([true], .loadCancel true), ([true], .observe (.exit (some true)))] := by
  have one : (1#usize : Std.Usize).val = 1 := by decide
  have zero : (0#usize : Std.Usize).val = 0 := by decide
  obtain ⟨bound, initialized, boundVal⟩ :=
    rayon_splitter_large_maximum (minimum := 1#usize) (maximum := len) (len := len)
      (threads := 1#usize) (Nat.le_refl _) (by decide)
  have boundEq : bound = 1#usize := UScalar.eq_of_val_eq (by simpa only [one, Nat.max_self] using boundVal)
  rw [boundEq] at initialized
  obtain ⟨fork, after, stepped, decision, remaining⟩ :=
    rayon_splitter_step_exact 1#usize 1#usize len false 1#usize
  have enough : 1 ≤ len.val / 2 := by omega
  have enabled : fork = true := by rw [decision, one]; simp [enough]
  have afterEq : after = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [remaining, enabled, one, zero]
    decide
  rw [enabled, afterEq] at stepped
  have divisor : (2#usize : Std.Usize).val ≠ 0 := by decide
  obtain ⟨left, divided, leftVal⟩ := WP.spec_imp_exists (Usize.div_spec len divisor)
  change left.val = len.val / 2 at leftVal
  have bounded : left.val ≤ len.val := by rw [leftVal]; exact Nat.div_le_self _ _
  obtain ⟨right, subtracted, _⟩ := WP.spec_imp_exists (Usize.sub_spec (x := len) (y := left) bounded)
  have forked : statement.rayon_control.bridge_choice false 1#usize 1#usize len false 1#usize =
      ok (.Fork left right 0#usize) := by
    simp [statement.rayon_control.bridge_choice, stepped, divided, subtracted]
  obtain ⟨childFork, childBudget, childStep, childDecision, childRemaining⟩ :=
    rayon_splitter_step_exact 1#usize 0#usize left false 1#usize
  have disabled : childFork = false := by rw [childDecision, zero]; simp
  have childEq : childBudget = 0#usize := UScalar.eq_of_val_eq (by rw [childRemaining, disabled]; rfl)
  rw [disabled, childEq] at childStep
  have folded : statement.rayon_control.bridge_choice false 1#usize 0#usize left false 1#usize = ok .Fold := by
    simp [statement.rayon_control.bridge_choice, childStep]
  simp [rayonSerialRejectionEvents, checkRayonBridgeEvents, initialized, checkRayonBridgeEvent, forked, folded]

/-- The replay finishes with exactly the first job's error. The rest
of the left segment and every job in the right segment are untouched. -/
theorem rayon_serial_rejection_replay {J E : Type} [DecidableEq J]
    (len : Std.Usize) (job : J) (rest : List J) (error : E)
    (length : len.val = (job :: rest).length) (nontrivial : 2 ≤ len.val) :
    let drive : RayonDrive J E := .split
      (.folder [(job, .Break error)] (rest.take (len.val / 2 - 1)))
      (.folder [] ((job :: rest).drop (len.val / 2)))
    replayRayonBridgeEvents (job :: rest) 1#usize len len 1#usize
      (rayonSerialRejectionEvents len job error) = some (true, drive) ∧
    drive.reduction.returned = ok (.Err error) := by
  have check := rayon_serial_rejection_bridge len nontrivial job error
  obtain ⟨mid, divided, midEq, _⟩ := rayon_bridge_midpoint_replay (E := E) (job :: rest) false len length
  have half : mid.val = len.val / 2 := midEq.trans (congrArg (· / 2) length.symm)
  obtain ⟨k, hk⟩ : ∃ k, len.val / 2 = k + 1 := ⟨len.val / 2 - 1, by omega⟩
  have restPositive : 1 ≤ rest.length := by
    simp only [List.length_cons] at length
    omega
  have halfNorm : (rest.length + 1) / 2 = k + 1 := by
    change (job :: rest).length / 2 = k + 1
    rw [← length, hk]
  have bounded : k + 1 ≤ rest.length + 1 := by
    rw [← halfNorm]
    exact Nat.div_le_self _ _
  have pureContinue : (pure (.Continue ()) : Result (statement.rayon_control.Flow E)) =
      ok (.Continue ()) := rfl
  constructor
  · simp [replayRayonBridgeEvents, length, check, replayRayonPublications, expandRayonPublications,
      expandRayonPublicationStep, replayNativeRayonTimeline, replayNativeRayonObservation,
      replayNativeRayonStep, nativeRayonEvent, replayRayonStep, RayonDrive.atPath, divided, half,
      restPositive, halfNorm, bounded, pureContinue, checkRayonFolderStops, RayonDrive.exitsRecorded,
      statement.rayon_control.result_branch, statement.rayon_control.consume, statement.rayon_control.folder_full]
  · rfl

end HasteBootsExtractedStatement
