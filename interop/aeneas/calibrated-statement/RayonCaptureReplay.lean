namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

inductive RayonCapturedEvent (E : Type) where
  | enter (length budget : Nat) (migrated : Bool) (cancel : Nat)
  | fork (midpoint rightBudget leftBudget rightLength leftLength : Nat) (shared : Bool) (installed : Bool := false)
  | succeeded (slot : Nat)
  | poll (cancel : Nat)
  | publish (cancelBefore : Nat) (error : E)
  | returned (error : Option E)

private structure CapturedBranch (E : Type) where
  start : Nat
  length : Nat
  budget : Nat
  entered : Option (Bool × Bool) := none
  children : Bool := false
  error : Option E := none
  returned : Option (Option E) := none
  consumed : Nat := 0
  awaitingPoll : Bool := false
  installed : Bool := false

private abbrev CapturedPath := List Bool
private abbrev CapturedBranches (E : Type) := List (CapturedPath × CapturedBranch E)
private abbrev CapturedBridgeEvents (E : Type) := List (CapturedPath × RayonBridgeEvent Nat E)

private def captureUsize (n : Nat) : Option Std.Usize :=
  if h : n ≤ UScalar.cMax .Usize then some (UScalar.ofNat n h) else none

private def capturedBranchAt {E : Type} (branches : CapturedBranches E) (path : CapturedPath) :
    Option (CapturedBranch E) :=
  (branches.find? (fun entry => entry.1 == path)).map Prod.snd

private def lowerCapturedEvent {E : Type} [BEq E] (threads : Std.Usize)
    (capture : List (CapturedPath × RayonCapturedEvent E))
    (state : CapturedBranches E × CapturedBridgeEvents E)
    (entry : CapturedPath × RayonCapturedEvent E) : Option (CapturedBranches E × CapturedBridgeEvents E) := do
  let (branches, events) := state
  let (path, event) := entry
  let branch ← capturedBranchAt branches path
  if branch.returned.isSome then none else
  let save := fun next emitted => ((path, next) :: branches, emitted)
  let emit := fun e => (path, e) :: events
  match event with
  | .enter length budget migrated cancel =>
    if branch.entered.isSome || length != branch.length || budget != branch.budget || cancel > 1 ||
        (migrated && !branch.installed && path.getLast? != some true) then none else
    let full := cancel == 1
    let next := { branch with entered := some (migrated, full) }
    let loads := emit (.publication (.loadCancel full))
    let forks := capture.any fun (candidate, observation) =>
      candidate == path && (match observation with | .fork .. => true | _ => false)
    if full || forks then some (save next loads) else
      let budget ← captureUsize budget
      some (save next ((path, .decision migrated threads false budget) :: loads))
  | .fork midpoint rightBudget leftBudget rightLength leftLength shared installed =>
    let some (migrated, false) := branch.entered | none
    if branch.children || branch.error.isSome || branch.consumed != 0 || !shared ||
        (installed && !path.isEmpty) || midpoint != branch.length / 2 ||
        leftLength != midpoint || rightLength != branch.length - midpoint || leftBudget != rightBudget then none else
    let budget ← captureUsize leftBudget
    let length ← captureUsize branch.length
    let (updated, recorded) := save { branch with children := true } (emit (.decision migrated threads true budget))
    some (((path ++ [false]), { start := branch.start, length := leftLength, budget := leftBudget, installed }) ::
      ((path ++ [true]), { start := branch.start + midpoint, length := rightLength, budget := rightBudget }) ::
      updated, (path, .publication (.observe (.step (.split length)))) :: recorded)
  | .succeeded slot =>
    let some (_, false) := branch.entered | none
    if branch.children || branch.error.isSome || branch.awaitingPoll ||
        branch.consumed ≥ branch.length || slot != branch.start + branch.consumed then none else
    some (save { branch with consumed := branch.consumed + 1, awaitingPoll := true }
      (emit (.publication (.observe (.step (.callback slot (.Ok ())))))))
  | .poll cancel =>
    let some (migrated, false) := branch.entered | none
    if !branch.awaitingPoll || cancel > 1 then none else
    let full := cancel == 1
    some (save { branch with entered := some (migrated, full), awaitingPoll := false }
      (emit (.publication (.loadCancel full))))
  | .publish before error =>
    let some (_, false) := branch.entered | none
    if branch.children || branch.error.isSome || branch.awaitingPoll ||
        branch.consumed ≥ branch.length || before > 1 then none else
    some (save { branch with error := some error }
      ((path, .publication (.publishError (some (before == 1)))) :: emit (.publication (.returnedError (branch.start + branch.consumed) error))))
  | .returned value =>
    let (_, full) ← branch.entered
    let next := { branch with returned := some value }
    if branch.children then
      let left ← capturedBranchAt branches (path ++ [false])
      let right ← capturedBranchAt branches (path ++ [true])
      let first ← left.returned
      let second ← right.returned
      if value == first.orElse (fun () => second) then some (save next events) else none
    else if full then
      if value.isNone then some (save next (emit (.publication (.observe (.exit (some true)))))) else none
    else
      if !branch.awaitingPoll && value == branch.error &&
          (branch.error.isSome || branch.consumed == branch.length) then
        some (save next (emit (.publication (.observe (.exit none)))))
      else none

/-- Check branch geometry and returns, and recover the recorded root
result and the events needed for bridge replay. -/
private def lowerCapturedRayon {E : Type} [BEq E] (threads : Std.Usize)
    (workers length : Nat) (capture : List (CapturedPath × RayonCapturedEvent E)) :
    Option (Option E × CapturedBridgeEvents E) := do
  let (branches, events) ← capture.foldlM (lowerCapturedEvent threads capture)
    ([([], { start := 0, length, budget := workers })], [])
  let root ← capturedBranchAt branches []
  let result ← root.returned
  some (result, events.reverse)

private def lowerCapturedRayonRejection {E : Type} [BEq E] (threads : Std.Usize)
    (workers length : Nat) (capture : List (CapturedPath × RayonCapturedEvent E)) :
    Option (E × CapturedBridgeEvents E) := do
  let (result, events) ← lowerCapturedRayon threads workers length capture
  let error ← result
  some (error, events)

private def capturedResultError {E : Type} : core.result.Result Unit E → Option E
  | .Ok _ => none
  | .Err error => some error

/-- Match the observed root return against the joined bridge result. -/
def replayCapturedRayon {E : Type} [BEq E] (workers length : Nat)
    (capture : List (CapturedPath × RayonCapturedEvent E)) :
    Option (core.result.Result Unit E × List Nat) := do
  let threads ← captureUsize workers
  let len ← captureUsize length
  let (recorded, events) ← lowerCapturedRayon threads workers length capture
  let (_, drive) ← replayRayonBridgeEvents (List.range length) 1#usize len len threads events
  let ok result := drive.reduction.returned | none
  if recorded == capturedResultError result then some (result, drive.completed.map Prod.fst) else none

/-- Lower the capture, then run the bridge and publication checkers.
Return the joined error and the completed job slots in producer order. -/
def replayCapturedRayonRejection {E : Type} [BEq E] (workers length : Nat)
    (capture : List (CapturedPath × RayonCapturedEvent E)) : Option (E × List Nat) := do
  let threads ← captureUsize workers
  let len ← captureUsize length
  let (error, events) ← lowerCapturedRayonRejection threads workers length capture
  let some (true, drive) := replayRayonBridgeEvents (List.range length) 1#usize len len threads events
    | none
  let ok (.Err joined) := drive.reduction.returned | none
  if error == joined then some (joined, drive.completed.map Prod.fst) else none

private theorem captureUsize_value (n : Nat) (word : Std.Usize)
    (converted : captureUsize n = some word) : word.val = n := by
  unfold captureUsize at converted
  split at converted
  · cases converted
    rfl
  · contradiction

/-- Checked captures supply the completed run and its joined result, for
both acceptance and rejection. -/
theorem replayCapturedRayon_sound {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (slots : List Nat) (accepted : replayCapturedRayon workers length capture = some (result, slots)) :
    ∃ threads len events flag drive,
      threads.val = workers ∧ len.val = length ∧
      replayRayonBridgeEvents (List.range length) 1#usize len len threads events = some (flag, drive) ∧
      RayonRun (List.range length) flag drive ∧ drive.finished flag ∧
      drive.reduction.returned = ok result ∧ drive.completed.map Prod.fst = slots := by
  obtain ⟨threads, threadWord, afterThreads⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨len, lengthWord, afterLength⟩ := Option.bind_eq_some_iff.mp afterThreads
  obtain ⟨⟨recorded, events⟩, _, checked⟩ := Option.bind_eq_some_iff.mp afterLength
  obtain ⟨⟨flag, drive⟩, replayed, returned⟩ := Option.bind_eq_some_iff.mp checked
  change (do
    let ok joined := drive.reduction.returned | none
    if recorded == capturedResultError joined then some (joined, drive.completed.map Prod.fst) else none) =
      some (result, slots) at returned
  split at returned
  next joined verdict =>
    by_cases same : (recorded == capturedResultError joined) = true
    · rw [ite_eq_left same] at returned
      cases returned
      obtain ⟨run, finished⟩ :=
        replayRayonBridgeEvents_sound (List.range length) 1#usize len len threads events flag drive replayed
      exact ⟨threads, len, events, flag, drive, captureUsize_value _ _ threadWord,
        captureUsize_value _ _ lengthWord, replayed, run, finished, verdict, rfl⟩
    · rw [ite_eq_right same] at returned
      contradiction
  next => contradiction

/-- A checker result certifies the same completed reduction over any
producer whose jobs are supplied in slot order. -/
theorem replayCapturedRayon_jobs {J E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (slots : List Nat) (accepted : replayCapturedRayon workers length capture = some (result, slots))
    (jobAt : Nat → J) :
    ∃ (flag : Bool) (drive : RayonDrive J E),
      RayonRun ((List.range length).map jobAt) flag drive ∧ drive.finished flag ∧
      drive.reduction.returned = ok result ∧ drive.completed.map Prod.fst = slots.map jobAt := by
  obtain ⟨_, _, _, flag, drive, _, _, _, run, finished, returned, completed⟩ :=
    replayCapturedRayon_sound workers length capture result slots accepted
  refine ⟨flag, drive.mapJobs jobAt, run.mapJobs jobAt,
    (RayonDrive.mapJobs_finished jobAt flag drive).mpr finished, ?_, ?_⟩
  · simpa only [RayonDrive.mapJobs_reduction] using returned
  · rw [RayonDrive.mapJobs_completed, ← completed]
    simp [List.map_map, Function.comp_def]

/-- Opening verifiers index their prepared workers by finite slots.
Relabel the checked run with those indices and preserve the exact
completed slots, including when rejection leaves jobs outstanding. -/
theorem replayCapturedRayon_finRange {E : Type} [BEq E] (workers length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (slots : List Nat) (accepted : replayCapturedRayon workers length capture = some (result, slots)) :
    ∃ (flag : Bool) (drive : RayonDrive (Fin length) E),
      RayonRun (List.finRange length) flag drive ∧ drive.finished flag ∧
      drive.reduction.returned = ok result ∧ drive.completed.map (fun entry => entry.1.val) = slots := by
  let jobAt := Fin.ofNat length
  have enumeration : (List.range length).map jobAt = List.finRange length := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have within : i < length := by simpa using hi
      apply Fin.ext
      simp [jobAt, Fin.ofNat, Nat.mod_eq_of_lt within]
  obtain ⟨flag, drive, run, finished, returned, completed⟩ :=
    replayCapturedRayon_jobs workers length capture result slots accepted jobAt
  rw [enumeration] at run
  obtain ⟨_, _, _, _, natDrive, _, _, _, natRun, _, _, natCompleted⟩ :=
    replayCapturedRayon_sound workers length capture result slots accepted
  have within : slots.Sublist (List.range length) :=
    natCompleted ▸ rayon_run_completed_sublist natDrive natRun
  have values : (slots.map jobAt).map Fin.val = slots := by
    apply List.ext_getElem
    · simp
    · intro i _ hi
      have bound := List.mem_range.mp (within.subset (List.getElem_mem hi))
      simp [jobAt, Fin.ofNat, Nat.mod_eq_of_lt bound]
  exact ⟨flag, drive, run, finished, returned,
    by simpa only [List.map_map, Function.comp_def] using (congrArg (List.map Fin.val) completed).trans values⟩

/-- A checked successful return supplies the full callback sequence in
producer order, with no cancellation at the join. -/
theorem replayCapturedRayon_success {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (slots : List Nat)
    (accepted : replayCapturedRayon workers length capture = some (.Ok (), slots)) :
    slots = List.range length ∧
      ∃ (threads len : Std.Usize) (events : CapturedBridgeEvents E) (drive : RayonDrive Nat E),
        threads.val = workers ∧ len.val = length ∧
        replayRayonBridgeEvents (List.range length) 1#usize len len threads events = some (false, drive) ∧
        drive.completed = (List.range length).map (fun slot => (slot, statement.rayon_control.Flow.Continue ())) := by
  obtain ⟨threads, len, events, flag, drive, threadValue, lengthValue, replayed, _, _, returned, done⟩ :=
    replayCapturedRayon_sound workers length capture (.Ok ()) slots accepted
  obtain ⟨_, _, timeline, _, _, native⟩ :=
    replayRayonBridgeEvents_refines (List.range length) 1#usize len len threads events flag drive replayed
  have clear := (rayon_timeline_join_return (List.range length) timeline flag drive native).mp returned
  have completed :=
    (rayon_timeline_success_iff_clear (List.range length) timeline flag drive native).2 clear
  refine ⟨?_, threads, len, events, drive, threadValue, lengthValue, clear ▸ replayed, completed⟩
  simpa [completed, List.map_map, Function.comp_def] using done.symm

/-- A successful capture check supplies a finished bridge replay over
the full producer, with the reported error and completed job slots. -/
theorem replayCapturedRayonRejection_sound {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (error : E) (slots : List Nat)
    (accepted : replayCapturedRayonRejection workers length capture = some (error, slots)) :
    ∃ threads len events drive,
      threads.val = workers ∧ len.val = length ∧
      replayRayonBridgeEvents (List.range length) 1#usize len len threads events = some (true, drive) ∧
      RayonRun (List.range length) true drive ∧ drive.finished true ∧
      drive.reduction.returned = ok (.Err error) ∧ drive.completed.map Prod.fst = slots := by
  obtain ⟨threads, threadWord, afterThreads⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨len, lengthWord, afterLength⟩ := Option.bind_eq_some_iff.mp afterThreads
  obtain ⟨⟨recordedError, events⟩, _, checked⟩ := Option.bind_eq_some_iff.mp afterLength
  change (do
    let some (true, drive) :=
      replayRayonBridgeEvents (List.range length) 1#usize len len threads events | none
    let ok (.Err joined) := drive.reduction.returned | none
    if recordedError == joined then some (joined, drive.completed.map Prod.fst) else none) =
      some (error, slots) at checked
  split at checked
  next drive replayed =>
    split at checked
    next joined verdict =>
      split at checked
      next =>
        cases checked
        obtain ⟨run, finished⟩ :=
          replayRayonBridgeEvents_sound (List.range length) 1#usize len len threads events
            true drive replayed
        exact ⟨threads, len, events, drive, captureUsize_value _ _ threadWord,
          captureUsize_value _ _ lengthWord, replayed, run, finished, verdict, rfl⟩
      next => contradiction
    next => contradiction
  next => contradiction

end HasteBootsExtractedStatement
