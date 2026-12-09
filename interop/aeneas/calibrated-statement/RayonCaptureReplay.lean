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

/-- Recover a native zip slot from the byte offsets of its column and
sampled-index operands in the pinned x86-64 producer. -/
def rayonZipSlotOfOffsets (columnOffset indexOffset : Nat) : Option Nat :=
  if columnOffset % 48 = 0 ∧ indexOffset % 8 = 0 ∧ columnOffset / 48 = indexOffset / 8 then
    some (columnOffset / 48)
  else none

theorem rayonZipSlotOfOffsets_sound (columnOffset indexOffset slot : Nat)
    (checked : rayonZipSlotOfOffsets columnOffset indexOffset = some slot) :
    columnOffset = 48 * slot ∧ indexOffset = 8 * slot := by
  unfold rayonZipSlotOfOffsets at checked
  split at checked
  next valid =>
    have same := Option.some.inj checked
    have col := Nat.mod_add_div columnOffset 48
    have idx := Nat.mod_add_div indexOffset 8
    omega
  next => contradiction

/-- Every consumed zip slot must have a captured column and index offset.
Decode the offsets once and check coverage independently of capture order. -/
def checkCapturedRayonOperands {E : Type} (drive : RayonDrive Nat E)
    (offsets : List (Nat × Nat)) : Bool :=
  match offsets.mapM (fun (column, index) => rayonZipSlotOfOffsets column index) with
  | none => false
  | some slots => drive.completed.all fun (slot, _) => slots.any fun recorded => recorded == slot

theorem checkCapturedRayonOperands_sound {E : Type} (drive : RayonDrive Nat E)
    (offsets : List (Nat × Nat)) (checked : checkCapturedRayonOperands drive offsets = true)
    (slot : Nat) (flow : statement.rayon_control.Flow E) (completed : (slot, flow) ∈ drive.completed) :
    ∃ column index, (column,index) ∈ offsets ∧ rayonZipSlotOfOffsets column index = some slot := by
  unfold checkCapturedRayonOperands at checked
  split at checked
  next => contradiction
  next slots decoded =>
    have member : slot ∈ slots := by
      obtain ⟨recorded, present, equal⟩ :=
        List.any_eq_true.mp (List.all_eq_true.mp checked (slot, flow) completed)
      exact (beq_iff_eq.mp equal) ▸ present
    have witnessed (pairs : List (Nat × Nat)) (decodedSlots : List Nat)
        (reads : pairs.mapM (fun (column, index) => rayonZipSlotOfOffsets column index) = some decodedSlots)
        (present : slot ∈ decodedSlots) :
        ∃ column index, (column,index) ∈ pairs ∧ rayonZipSlotOfOffsets column index = some slot := by
      induction pairs generalizing decodedSlots with
      | nil =>
        have empty : decodedSlots = [] := (Option.some.inj reads).symm
        simp [empty] at present
      | cons head tail ih =>
        obtain ⟨column,index⟩ := head
        simp only [List.mapM_cons] at reads
        obtain ⟨first, headRead, rest⟩ := Option.bind_eq_some_iff.mp reads
        obtain ⟨remaining, tailRead, same⟩ := Option.bind_eq_some_iff.mp rest
        have slotsAt : first :: remaining = decodedSlots := Option.some.inj same
        rw [← slotsAt, List.mem_cons] at present
        rcases present with atHead | inTail
        · exact ⟨column, index, List.mem_cons_self, by simpa only [atHead] using headRead⟩
        · obtain ⟨col, idx, captured, slotAt⟩ := ih remaining tailRead inTail
          exact ⟨col, idx, List.mem_cons_of_mem _ captured, slotAt⟩
    exact witnessed offsets slots decoded member

/-- Match the observed root return against the joined bridge result
and expose the checked callback outcomes. -/
def replayCapturedRayonDrive {E : Type} [BEq E] (workers length : Nat)
    (capture : List (CapturedPath × RayonCapturedEvent E)) :
    Option (core.result.Result Unit E × Bool × RayonDrive Nat E) := do
  let threads ← captureUsize workers
  let len ← captureUsize length
  let (recorded, events) ← lowerCapturedRayon threads workers length capture
  let (flag, drive) ← replayRayonBridgeEvents (List.range length) 1#usize len len threads events
  let ok result := drive.reduction.returned | none
  if recorded == capturedResultError result then some (result, flag, drive) else none

/-- Project a checked capture to its joined result and completed slots. -/
def replayCapturedRayon {E : Type} [BEq E] (workers length : Nat)
    (capture : List (CapturedPath × RayonCapturedEvent E)) :
    Option (core.result.Result Unit E × List Nat) :=
  (replayCapturedRayonDrive workers length capture).map fun (result, _, drive) =>
    (result, drive.completed.map Prod.fst)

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

/-- The returned callback outcomes belong to a finished run, with the
same joined verdict as the checked capture. -/
theorem replayCapturedRayonDrive_sound {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (accepted : replayCapturedRayonDrive workers length capture = some (result, flag, drive)) :
    ∃ threads len events,
      threads.val = workers ∧ len.val = length ∧
      replayRayonBridgeEvents (List.range length) 1#usize len len threads events = some (flag, drive) ∧
      RayonRun (List.range length) flag drive ∧ drive.finished flag ∧ drive.reduction.returned = ok result := by
  obtain ⟨threads, threadWord, afterThreads⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨len, lengthWord, afterLength⟩ := Option.bind_eq_some_iff.mp afterThreads
  obtain ⟨⟨recorded, events⟩, _, checked⟩ := Option.bind_eq_some_iff.mp afterLength
  obtain ⟨⟨observedFlag, observedDrive⟩, replayed, returned⟩ := Option.bind_eq_some_iff.mp checked
  change (do
    let ok joined := observedDrive.reduction.returned | none
    if recorded == capturedResultError joined then some (joined, observedFlag, observedDrive) else none) =
      some (result, flag, drive) at returned
  split at returned
  next joined verdict =>
    by_cases same : (recorded == capturedResultError joined) = true
    · rw [ite_eq_left same] at returned
      cases returned
      obtain ⟨run, finished⟩ :=
        replayRayonBridgeEvents_sound (List.range length) 1#usize len len threads events flag drive replayed
      exact ⟨threads, len, events, captureUsize_value _ _ threadWord,
        captureUsize_value _ _ lengthWord, replayed, run, finished, verdict⟩
    · rw [ite_eq_right same] at returned
      contradiction
  next => contradiction

/-- Checked captures supply a finished run whose callbacks occupy the
reported slots. -/
theorem replayCapturedRayon_sound {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (slots : List Nat) (accepted : replayCapturedRayon workers length capture = some (result, slots)) :
    ∃ threads len events flag drive,
      threads.val = workers ∧ len.val = length ∧
      replayRayonBridgeEvents (List.range length) 1#usize len len threads events = some (flag, drive) ∧
      RayonRun (List.range length) flag drive ∧ drive.finished flag ∧
      drive.reduction.returned = ok result ∧ drive.completed.map Prod.fst = slots := by
  cases checked : replayCapturedRayonDrive workers length capture with
  | none => simp [replayCapturedRayon, checked] at accepted
  | some found =>
    obtain ⟨joined, flag, drive⟩ := found
    simp only [replayCapturedRayon, checked, Option.map_some, Option.some.injEq, Prod.mk.injEq] at accepted
    obtain ⟨threads, len, events, threadWord, lengthWord, replayed, run, finished, verdict⟩ :=
      replayCapturedRayonDrive_sound workers length capture joined flag drive checked
    exact ⟨threads, len, events, flag, drive, threadWord, lengthWord, replayed, run, finished,
      accepted.1 ▸ verdict, accepted.2⟩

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

private theorem capture_finRange (length : Nat) [NeZero length] :
    (List.range length).map (Fin.ofNat length) = List.finRange length := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have within : i < length := by simpa using hi
    apply Fin.ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt within]

/-- The exact checked callback outcomes can index the prepared worker pool. -/
theorem replayCapturedRayonDrive_finRange {E : Type} [BEq E] (workers length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers length capture = some (result, flag, drive)) :
    let indexed := drive.mapJobs (Fin.ofNat length)
    RayonRun (List.finRange length) flag indexed ∧ indexed.finished flag ∧
      indexed.reduction.returned = ok result := by
  obtain ⟨_, _, _, _, _, _, run, finished, returned⟩ :=
    replayCapturedRayonDrive_sound workers length capture result flag drive checked
  exact ⟨capture_finRange length ▸ run.mapJobs (Fin.ofNat length),
    (RayonDrive.mapJobs_finished (Fin.ofNat length) flag drive).mpr finished,
    by simpa only [RayonDrive.mapJobs_reduction] using returned⟩

/-- Replacing every recorded flow with the extracted callback on its
indexed job reproduces the checked Rust return, including the error value. -/
theorem replayCapturedRayonDrive_callbacks_returned {E : Type} [BEq E]
    (workers length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers length capture = some (result, flag, drive))
    (callback : Fin length → Result (statement.rayon_control.Flow E))
    (returns : ∀ job flow, (job, flow) ∈ drive.completed → callback (Fin.ofNat length job) = ok flow) :
    let indexed := drive.mapJobs (Fin.ofNat length)
    RayonRun (List.finRange length) flag indexed ∧ indexed.finished flag ∧
      (indexed.runCallbacks callback >>= statement.rayon_control.result_finish) = ok result := by
  obtain ⟨run, finished, returned⟩ :=
    replayCapturedRayonDrive_finRange workers length capture result flag drive checked
  refine ⟨run, finished, ?_⟩
  let indexed := drive.mapJobs (Fin.ofNat length)
  have each : ∀ slot flow, (slot, flow) ∈ indexed.completed → callback slot = ok flow := by
    intro slot flow member
    change (slot, flow) ∈ (drive.mapJobs (Fin.ofNat length)).completed at member
    rw [RayonDrive.mapJobs_completed] at member
    obtain ⟨⟨job, recorded⟩, present, equal⟩ := List.mem_map.mp member
    cases equal
    exact returns job recorded present
  change (indexed.runCallbacks callback >>= statement.rayon_control.result_finish) = ok result
  rw [rayon_run_callbacks_exact indexed callback each, ← rayon_reduction_returned_exact]
  exact returned

/-- Any consumed slot of a checked capture is a real index in the worklist. -/
theorem replayCapturedRayonDrive_slot_bound {E : Type} [BEq E] (workers length : Nat)
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers length capture = some (result, flag, drive))
    (slot : Nat) (flow : statement.rayon_control.Flow E)
    (completed : (slot, flow) ∈ drive.completed) : slot < length := by
  obtain ⟨_, _, _, _, _, _, run, _, _⟩ :=
    replayCapturedRayonDrive_sound workers length capture result flag drive checked
  exact List.mem_range.mp ((rayon_run_completed_sublist drive run).subset
    (List.mem_map.mpr ⟨(slot, flow), completed, rfl⟩))

/-- Compare the original callback errors before reduction. Interpreter
failure or divergence cannot certify any recorded return. -/
private def capturedCallbackMatches {E : Type} [DecidableEq E]
    (computed : Result (statement.rayon_control.Flow E)) (recorded : statement.rayon_control.Flow E) : Bool :=
  match computed, recorded with
  | ok (.Continue _), .Continue _ => true
  | ok (.Break actual), .Break expected => decide (actual = expected)
  | _, _ => false

private theorem captured_callback_matches_exact {E : Type} [DecidableEq E]
    (computed : Result (statement.rayon_control.Flow E)) (recorded : statement.rayon_control.Flow E) :
    capturedCallbackMatches computed recorded = true ↔ computed = ok recorded := by
  cases computed with
  | fail _ | div => cases recorded <;> simp [capturedCallbackMatches]
  | ok actual => cases actual <;> cases recorded <;> simp [capturedCallbackMatches]

/-- Check the concrete callback on every consumed producer slot. -/
def checkCapturedRayonCallbacks {E : Type} [DecidableEq E] {length : Nat} [NeZero length]
    (drive : RayonDrive Nat E) (callback : Fin length → Result (statement.rayon_control.Flow E)) : Bool :=
  drive.completed.all fun (job, recorded) =>
    decide (job < length) && capturedCallbackMatches (callback (Fin.ofNat length job)) recorded

/-- On a checked schedule, the callback check is equivalent to exact
agreement at the original finite producer slots. -/
theorem checkCapturedRayonCallbacks_iff {E : Type} [BEq E] [DecidableEq E]
    (workers length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers length capture = some (result, flag, drive))
    (callback : Fin length → Result (statement.rayon_control.Flow E)) :
    checkCapturedRayonCallbacks drive callback = true ↔
      ∀ (slot : Fin length) flow, (slot.val, flow) ∈ drive.completed → callback slot = ok flow := by
  have atSlot (slot : Fin length) : Fin.ofNat length slot.val = slot := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt slot.isLt
  constructor
  · intro accepted slot flow member
    have both := List.all_eq_true.mp accepted (slot.val, flow) member
    change (decide (slot.val < length) &&
      capturedCallbackMatches (callback (Fin.ofNat length slot.val)) flow) = true at both
    rw [Bool.and_eq_true, atSlot] at both
    exact (captured_callback_matches_exact _ _).mp both.2
  · intro returns
    apply List.all_eq_true.mpr
    rintro ⟨job, flow⟩ member
    have bounded := replayCapturedRayonDrive_slot_bound workers length capture result flag drive checked
      job flow member
    let slot : Fin length := ⟨job, bounded⟩
    have returned := returns slot flow member
    change (decide (job < length) &&
      capturedCallbackMatches (callback (Fin.ofNat length job)) flow) = true
    rw [Bool.and_eq_true, captured_callback_matches_exact]
    exact ⟨decide_eq_true bounded, (atSlot slot).symm ▸ returned⟩

/-- A checked capture and callback check certify the exact return from
running the extracted callbacks under that schedule. -/
theorem replayCapturedRayonDrive_checked_callbacks_returned {E : Type} [BEq E] [DecidableEq E]
    (workers length : Nat) [NeZero length]
    (capture : List (List Bool × RayonCapturedEvent E)) (result : core.result.Result Unit E)
    (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers length capture = some (result, flag, drive))
    (callback : Fin length → Result (statement.rayon_control.Flow E))
    (checkedCallbacks : checkCapturedRayonCallbacks drive callback = true) :
    let indexed := drive.mapJobs (Fin.ofNat length)
    RayonRun (List.finRange length) flag indexed ∧ indexed.finished flag ∧
      (indexed.runCallbacks callback >>= statement.rayon_control.result_finish) = ok result := by
  apply replayCapturedRayonDrive_callbacks_returned workers length capture result flag drive checked callback
  intro job flow completed
  have bound := replayCapturedRayonDrive_slot_bound workers length capture result flag drive checked
    job flow completed
  have returns := (checkCapturedRayonCallbacks_iff workers length capture result flag drive checked callback).mp
    checkedCallbacks
  have slotAt : Fin.ofNat length job = ⟨job, bound⟩ := Fin.ext (Nat.mod_eq_of_lt bound)
  rw [slotAt]
  exact returns ⟨job, bound⟩ flow completed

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
  have enumeration : (List.range length).map jobAt = List.finRange length := capture_finRange length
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

open FormalProof4FHE.HasteBoots in
/-- The checked addresses select the same prepared column and sampled
index as the native producer slot. -/
theorem prepared_batch_zip_offsets
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (columnOffset indexOffset : Nat) (slot : Fin work.jobs.length)
    (checked : rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val) :
    columnOffset = 48 * slot.val ∧ indexOffset = 8 * slot.val ∧
      work.sample.indices[slot.val]? = some (work.jobs.get slot).index ∧
      ctx.opening.columns.val[slot.val]? = some (work.jobs.get slot).column := by
  obtain ⟨columnAt, indexAt⟩ := rayonZipSlotOfOffsets_sound columnOffset indexOffset slot.val checked
  exact ⟨columnAt, indexAt, prepared_batch_zip_slot ctx world work prepared slot⟩

/-- Evaluate the random comparison before the structured responses.
Both checks use the original encoded slices, and the first failure ends
the coordinate check. -/
def batchSliceCoordinate {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (random test values : Slice Std.U64) (groups : List (Slice Std.U64 × Slice Std.U64))
    (lane rows stride index block coordinate : Std.Usize) (state : F) : Result Bool := do
  let passed ← batchSliceComparison call random test values lane rows stride index block coordinate state
  if passed then
    groups.allM (fun group =>
      batchSliceComparison call group.1 group.2 values lane rows stride index block coordinate state)
  else ok false

open FormalProof4FHE.HasteBoots in
theorem batchSliceCoordinate_exact {F : Type}
    (call : core.ops.function.FnMut F (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (g : NativeBrakedownParameters.Geometry) (random test values : Slice Std.U64)
    (groups : List (Slice Std.U64 × Slice Std.U64))
    (width lane rows stride index block coordinate : Std.Usize) (state : F)
    (rowsAt : rows.val = g.rows) (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (laneBound : lane.val < width.val)
    (indexBound : index.val < g.blocks) (coordinateBound : coordinate.val < block.val)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val)
    (step : ∀ state acc weight value, call.call_mut state (acc, weight, value) = do
      let result ← singleDotStep acc weight value
      ok (result, state)) :
    batchSliceCoordinate call random test values groups lane rows stride index block coordinate state =
      batchRawCoordinate g random.val test.val values.val (groups.map fun group => (group.1.val, group.2.val))
        index.val lane.val coordinate.val := by
  have compare (weights encoded : Slice Std.U64)
      (weightSize : weights.length = width.val * rows.val) (encodedSize : encoded.length = width.val * stride.val) :=
    batchSliceComparison_exact call g weights encoded values width lane rows stride index block coordinate state
      rowsAt strideAt blockAt layout laneBound indexBound coordinateBound weightSize encodedSize valuesSize step
  have responses :
      groups.allM (fun group =>
        batchSliceComparison call group.1 group.2 values lane rows stride index block coordinate state) =
      (groups.map fun group => (group.1.val, group.2.val)).allM (fun group =>
        batchWordComparison g group.1 group.2 values.val index.val lane.val coordinate.val) := by
    induction groups with
    | nil => rfl
    | cons head tail ih =>
      have shape := groupSizes head (List.mem_cons_self)
      simp only [List.allM, List.map_cons, compare head.1 head.2 shape.1 shape.2,
        ih (fun group member => groupSizes group (List.mem_cons_of_mem _ member))]
  simp only [batchSliceCoordinate, batchRawCoordinate, compare random test randomSize testSize, responses]

/-- The extracted Goldilocks dot update supplies each batch coordinate
test to the extracted authentication and range control. -/
private def batchGoldCoordinateCallback
    (random test values : Slice Std.U64) (groups : List (Slice Std.U64 × Slice Std.U64))
    (rows stride index block : Std.Usize) :
    core.ops.function.FnMut Unit (Std.Usize × Std.Usize) Bool where
  FnOnceInst := ⟨fun _ args =>
    batchSliceCoordinate
      (statement.single_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTupleTupleU64U64U64U64 Unit)
      random test values groups args.1 rows stride index block args.2 ()⟩
  call_mut _ args := do
    let passed ← batchSliceCoordinate
      (statement.single_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTupleTupleU64U64U64U64 Unit)
      random test values groups args.1 rows stride index block args.2 ()
    ok (passed, ())

def batchGoldAuthenticatedWorker {E : Type}
    (random test values : Slice Std.U64) (groups : List (Slice Std.U64 × Slice Std.U64))
    (width rows stride index block : Std.Usize) (authenticated : Bool) (authError coordinateError : E) :
    Result (core.result.Result Unit E) :=
  statement.single_check_authenticated (batchGoldCoordinateCallback random test values groups rows stride index block)
    authenticated width block () authError coordinateError

open FormalProof4FHE.HasteBoots in
/-- The composed batch worker needs only the array bounds. The dot step
and coordinate closure are both instantiated by their extracted operations. -/
theorem batchGoldAuthenticatedWorker_exact {E : Type}
    (g : NativeBrakedownParameters.Geometry) (random test values : Slice Std.U64)
    (groups : List (Slice Std.U64 × Slice Std.U64))
    (width rows stride index block : Std.Usize) (authenticated : Bool) (authError coordinateError : E)
    (rowsAt : rows.val = g.rows) (strideAt : stride.val = g.stride) (blockAt : block.val = g.blockWidth)
    (layout : g.stride = g.blocks * g.blockWidth) (indexBound : index.val < g.blocks)
    (randomSize : random.length = width.val * rows.val) (testSize : test.length = width.val * stride.val)
    (valuesSize : values.length = rows.val * block.val)
    (groupSizes : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val) :
    batchGoldAuthenticatedWorker random test values groups width rows stride index block
      authenticated authError coordinateError = ok (.Ok ()) ↔
      (if authenticated then (List.range width.val).allM (fun lane => (List.range g.blockWidth).allM
        (batchRawCoordinate g random.val test.val values.val
          (groups.map fun group => (group.1.val, group.2.val)) index.val lane)) else ok false) = ok true := by
  let stepCall := statement.single_gold_authenticated_worker.closure.Insts.CoreOpsFunctionFnMutTupleTupleU64U64U64U64 Unit
  have step (state : Unit) (acc weight value : Std.U64) :
      stepCall.call_mut state (acc, weight, value) = (do
        let result ← singleDotStep acc weight value
        ok (result, state)) := by
    change (do let result ← statement.single_gold_dot_step (acc, weight, value)
               ok (result, state)) = _
    rw [single_gold_dot_step_extracted_exact]
  let rawGroups := groups.map fun group => (group.1.val, group.2.val)
  have rawSizes : ∀ group ∈ rawGroups,
      group.1.length = width.val * g.rows ∧ group.2.length = width.val * g.stride := by
    intro group member
    obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
    simpa only [← rowsAt, ← strideAt] using groupSizes source present
  apply batch_check_authenticated_from_arrays _ g random.val test.val values.val rawGroups width block
    index.val () authError coordinateError authenticated blockAt layout indexBound
    (by simpa only [← rowsAt] using randomSize) (by simpa only [← strideAt] using testSize)
    (by simpa only [← rowsAt, ← blockAt] using valuesSize) rawSizes
  intro _ lane coordinate laneBound coordinateBound
  change (do
    let passed ← batchSliceCoordinate stepCall random test values groups lane rows stride index block coordinate ()
    ok (passed, ())) = _
  rw [batchSliceCoordinate_exact stepCall g random test values groups width lane rows stride index block
    coordinate () rowsAt strideAt blockAt layout laneBound indexBound coordinateBound randomSize testSize
    valuesSize groupSizes step]

open FormalProof4FHE.HasteBoots in
/-- The extracted authentication gate and coordinate loop for one native
batch callback. -/
def PreparedBatchCallbackChecks {E : Type} (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) (sampledIndex : Nat)
    (column : NativeGoldColumnAuthentication.Column) (flow : statement.rayon_control.Flow E) : Prop :=
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height sampledIndex work.root column)) world).run.1
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  let groups := work.groups.map (fun pair => (words pair.1, words pair.2))
  flow = .Continue () ↔
    (if auth then (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
      (batchRawCoordinate work.geometry (words work.random) (words work.test)
        (words column.values.val) groups sampledIndex lane)) else ok false) = ok true

open FormalProof4FHE.HasteBoots in
/-- A returned extracted callback supplies the batch callback check.
Preparation provides all array bounds, including the response groups. -/
theorem prepared_batch_callback_of_extracted_return {E F : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length)
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (width block : Std.Usize) (widthAt : width.val = work.width) (blockAt : block.val = work.geometry.blockWidth)
    (check : F) (authError coordinateError : E)
    (item : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch item = ok flow) :
    let job := work.jobs.get slot
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let groups := work.groups.map (fun pair => (words pair.1, words pair.2))
    (∀ lane coordinate : Std.Usize, auth = true → lane.val < width.val → coordinate.val < block.val →
      call.call_mut check (lane, coordinate) = (do
        let value ← batchRawCoordinate work.geometry (words work.random) (words work.test)
          (words job.column.values.val) groups job.index lane.val coordinate.val
        ok (value, check))) →
    statement.single_check_authenticated call auth width block check authError coordinateError = ok item →
    PreparedBatchCallbackChecks world work job.index job.column flow := by
  dsimp only
  intro agrees returned
  let job := work.jobs.get slot
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  let groups := work.groups.map (fun pair => (words pair.1, words pair.2))
  obtain ⟨layout, bounded, randomSize, testSize, columnSize, groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message blockSize blowup constructed job (List.get_mem _ _)
  have rawSizes : ∀ group ∈ groups,
      group.1.length = width.val * work.geometry.rows ∧ group.2.length = width.val * work.geometry.stride := by
    intro group member
    obtain ⟨pair, inGroups, rfl⟩ := List.mem_map.mp member
    simpa only [words, List.length_map, widthAt] using groupSizes pair inGroups
  have checked := batch_check_authenticated_from_arrays call work.geometry (words work.random)
    (words work.test) (words job.column.values.val) groups width block job.index check authError coordinateError
    auth blockAt layout bounded
    (by simpa only [words, List.length_map, widthAt] using randomSize)
    (by simpa only [words, List.length_map, widthAt] using testSize)
    (by simpa only [words, List.length_map] using columnSize) rawSizes
    (fun authenticated lane coordinate => agrees lane coordinate authenticated)
  rw [returned, Result.ok.injEq, widthAt] at checked
  exact (rayon_callback_result_success item flow branched).trans checked

open FormalProof4FHE.HasteBoots in
/-- A return from the composed Goldilocks worker establishes the callback
check once its slices are identified with the prepared operands. -/
theorem prepared_batch_callback_of_gold_return {E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (random test values : Slice Std.U64)
    (groups : List (Slice Std.U64 × Slice Std.U64))
    (width rows stride index block : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (indexAt : index.val = (work.jobs.get slot).index)
    (blockAt : block.val = work.geometry.blockWidth)
    (authError coordinateError : E) (item : core.result.Result Unit E) (flow : statement.rayon_control.Flow E)
    (branched : statement.rayon_control.result_branch item = ok flow) :
    let job := work.jobs.get slot
    let words := fun raw : List NativeFieldRepresentation.GoldWord =>
      raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
    let auth := (OracleProgram.run (NativeHashOracleBridge.compile
      (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
    random.val = words work.random →
    test.val = words work.test →
    values.val = words job.column.values.val →
    (groups.map fun group => (group.1.val, group.2.val)) =
      work.groups.map (fun group => (words group.1, words group.2)) →
    batchGoldAuthenticatedWorker random test values groups width rows stride index block
      auth authError coordinateError = ok item →
    PreparedBatchCallbackChecks world work job.index job.column flow := by
  dsimp only
  intro randomRead testRead valuesRead groupsRead returned
  let job := work.jobs.get slot
  let words := fun raw : List NativeFieldRepresentation.GoldWord =>
    raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
  obtain ⟨layout, bounded, randomSize, testSize, columnSize, groupSizes⟩ :=
    prepared_batch_worker_shape ctx world work prepared tables message blockSize blowup constructed job (List.get_mem _ _)
  have nativeGroups : ∀ group ∈ groups,
      group.1.length = width.val * rows.val ∧ group.2.length = width.val * stride.val := by
    intro group member
    have mapped : (group.1.val, group.2.val) ∈ groups.map (fun pair => (pair.1.val, pair.2.val)) :=
      List.mem_map.mpr ⟨group, member, rfl⟩
    rw [groupsRead] at mapped
    obtain ⟨source, present, equal⟩ := List.mem_map.mp mapped
    have left : words source.1 = group.1.val := congrArg Prod.fst equal
    have right : words source.2 = group.2.val := congrArg Prod.snd equal
    change group.1.val.length = _ ∧ group.2.val.length = _
    rw [← left, ← right, widthAt, rowsAt, strideAt]
    simpa only [words, List.length_map] using groupSizes source present
  let auth := (OracleProgram.run (NativeHashOracleBridge.compile
    (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column)) world).run.1
  change batchGoldAuthenticatedWorker random test values groups width rows stride index block
    auth authError coordinateError = ok item at returned
  have checked := batchGoldAuthenticatedWorker_exact work.geometry random test values groups width rows
    stride index block auth authError coordinateError rowsAt strideAt blockAt layout (indexAt.symm ▸ bounded)
    (by change random.val.length = _; rw [randomRead, widthAt, rowsAt, List.length_map]; exact randomSize)
    (by change test.val.length = _; rw [testRead, widthAt, strideAt, List.length_map]; exact testSize)
    (by change values.val.length = _; rw [valuesRead, rowsAt, blockAt, List.length_map]; exact columnSize)
    nativeGroups
  rw [returned, Result.ok.injEq, randomRead, testRead, valuesRead, groupsRead, widthAt, indexAt] at checked
  exact (rayon_callback_result_success item flow branched).trans checked

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- A callback on the prepared job has the modeled worker's verdict,
without requiring a capture of the producer's pointer offsets. -/
theorem prepared_batch_callback_value {E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (slot : Fin work.jobs.length) (flow : statement.rayon_control.Flow E)
    (callback : PreparedBatchCallbackChecks world work (work.jobs.get slot).index (work.jobs.get slot).column flow) :
    flow = .Continue () ↔
      (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
        world).run.1 = true := by
  let auth := NativeGoldColumnWorker.authentication work.geometry.height
    (work.jobs.get slot).index work.root (work.jobs.get slot).column
  let executed := (simulateQ (NativeHashOracleBridge.implementation world) auth).run
  have replay := NativeHashOracleBridge.replay_actual auth world [] (by simp [ObservationReplay.Agrees])
  change simulateQ (JointHashCache.project ([] ++ executed.2)).cache.toPartialImpl auth =
    some executed.1 at replay
  obtain ⟨value, native, worker⟩ := prepared_batch_worker_verdict ctx world work prepared tables message
    block blowup constructed slot (JointHashCache.project ([] ++ executed.2)).cache executed.1 replay
  have truthful : ObservationReplay.Agrees world ([] ++ executed.2) := by
    simpa using NativeHashOracleBridge.truthful auth world
  have exactValue := NativeHashOracleBridge.value_of_replay (NativeGoldBatchPcsProgram.workers work slot)
    world _ (JointHashCache.project_valid world _ truthful).2 value worker
  dsimp only [PreparedBatchCallbackChecks] at callback
  dsimp only at native
  rw [NativeHashOracleBridge.run_compile] at callback ⊢
  change (flow = .Continue () ↔ _) at callback
  change (flow = .Continue () ↔
    (simulateQ (NativeHashOracleBridge.implementation world) (NativeGoldBatchPcsProgram.workers work slot)).run.1 =
      true)
  rw [exactValue, callback]
  change (if executed.1 then _ else ok false) = ok true ↔ _
  rw [native, Result.ok.injEq]

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Carry an extracted column callback to its prepared worker using the
two native operand offsets and the authentication result in the same world. -/
theorem prepared_batch_zip_callback_value {E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (columnOffset indexOffset : Nat) (slot : Fin work.jobs.length)
    (checked : rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val)
    (sampledIndex : Nat) (column : NativeGoldColumnAuthentication.Column)
    (indexRead : work.sample.indices[slot.val]? = some sampledIndex)
    (columnRead : ctx.opening.columns.val[slot.val]? = some column)
    (flow : statement.rayon_control.Flow E)
    (callback : PreparedBatchCallbackChecks world work sampledIndex column flow) :
    flow = .Continue () ↔
      (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
        world).run.1 = true := by
  obtain ⟨_, _, indexAt, columnAt⟩ := prepared_batch_zip_offsets ctx world work prepared
    columnOffset indexOffset slot checked
  have sameIndex := Option.some.inj (indexRead.symm.trans indexAt)
  have sameColumn := Option.some.inj (columnRead.symm.trans columnAt)
  subst sampledIndex
  subst column
  exact prepared_batch_callback_value ctx world work prepared tables message block blowup constructed
    slot flow callback

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- A checked capture and per-callback agreement with the prepared pool
supply the native return gate for the modeled batch verifier. -/
theorem replayCapturedRayon_batch_verdict {M E : Type} [BEq E]
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent E))
    (result : core.result.Result Unit E) (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers (Fin.ofNat work.jobs.length slot) = pure true))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    (match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript := by
  let indexed := drive.mapJobs (Fin.ofNat work.jobs.length)
  obtain ⟨run, finished, returned⟩ :=
    replayCapturedRayonDrive_finRange workers work.jobs.length capture result flag drive checked
  have refines : ∀ slot flow, (slot, flow) ∈ indexed.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true) := by
    intro slot flow member
    rw [RayonDrive.mapJobs_completed] at member
    obtain ⟨⟨source, control⟩, present, mapped⟩ := List.mem_map.mp member
    cases mapped
    exact callbacks source control present
  have gate := rayon_batch_suffix_verdict target ctx world work prepared pool indexed flag run finished
    refines c width cols w right
  rw [← rayon_reduction_returned_gate, returned, bind_tc_ok] at gate
  cases result <;> exact gate

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- With the per-worker observations, a checked Rayon capture gives both
the batch verdict and the interleaved hash history used by the scheduler. -/
theorem replayCapturedRayon_batch_interleaved_hashes {E : Type} [BEq E]
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent E))
    (result : core.result.Result Unit E) (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      let index := Fin.ofNat work.jobs.length slot
      remaining index = [] ∧ (flow = .Continue () ↔ value index = true))
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  dsimp only
  obtain ⟨final, trace, residual⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldBatchPcsProgram.workers work) events value remaining observed
  have refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ final (Fin.ofNat work.jobs.length slot) = pure true) := by
    intro slot flow member
    obtain ⟨exhausted, agrees⟩ := callbacks slot flow member
    have localResult := residual (Fin.ofNat work.jobs.length slot)
    rw [exhausted] at localResult
    rw [recorded_worker_finished _ world _ localResult, agrees]
    cases value (Fin.ofNat work.jobs.length slot) <;> simp
  have queued : memory (recordedBatchOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  have replay := recorded_batch_opening_program_exact ctx world work prepared trace extra memory queued
  dsimp only at replay
  simp only [List.length_map] at replay
  rw [replay]
  have verdict := replayCapturedRayon_batch_verdict target ctx world work prepared
    ⟨final, Function.update memory (recordedBatchOpeningScheduleKey work) []⟩
    workers capture result flag drive checked refines c width cols w right
  cases result <;> exact ⟨verdict, rfl⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- Compose each extracted callback with the checked batch verdict and
its interleaved hash observations. -/
theorem replayCapturedRayon_batch_extracted_callbacks {E : Type} [BEq E]
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent E))
    (result : core.result.Result Unit E) (flag : Bool) (drive : RayonDrive Nat E)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      remaining slot = [] ∧
      ∃ columnOffset indexOffset sampledIndex column,
        rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        work.sample.indices[slot.val]? = some sampledIndex ∧
        ctx.opening.columns.val[slot.val]? = some column ∧
        PreparedBatchCallbackChecks world work sampledIndex column flow)
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((match result with
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  obtain ⟨_, _, _, _, _, _, run, _, _⟩ :=
    replayCapturedRayonDrive_sound workers work.jobs.length capture result flag drive checked
  have refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      let index := Fin.ofNat work.jobs.length slot
      remaining index = [] ∧ (flow = .Continue () ↔ value index = true) := by
    intro slot flow member
    have within := rayon_run_completed_sublist drive run
    have bound : slot < work.jobs.length :=
      List.mem_range.mp (within.subset (List.mem_map.mpr ⟨(slot, flow), member, rfl⟩))
    let index := Fin.ofNat work.jobs.length slot
    have indexValue : index.val = slot := Nat.mod_eq_of_lt bound
    obtain ⟨exhausted, columnOffset, indexOffset, sampled, column, paired, indexRead, columnRead, callback⟩ :=
      callbacks index flow (by simpa only [indexValue] using member)
    have localValue := prepared_batch_zip_callback_value ctx world work prepared tables message
      block blowup constructed columnOffset indexOffset index paired sampled column indexRead columnRead flow callback
    have actualValue := congrArg Prod.fst (observed index)
    change _ = value index at actualValue
    exact ⟨exhausted, localValue.trans (by rw [actualValue])⟩
  have composed := replayCapturedRayon_batch_interleaved_hashes target ctx world work prepared workers capture
    result flag drive checked events value remaining observed refines extra memory pending c width cols w right
  cases result <;> exact composed

end HasteBootsExtractedStatement
