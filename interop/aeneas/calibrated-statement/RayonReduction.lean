namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result
open statement.rayon_control

/-- Rayon branches on the callback's actual Rust result. The failure
residual carries the same error passed to the reduction. -/
theorem rayon_callback_result_branch {E : Type} (item : core.result.Result Unit E) :
    result_branch item = ok (match item with
      | .Ok () => .Continue ()
      | .Err error => .Break error) := by
  cases item with
  | Ok value => cases value; rfl
  | Err error => rfl

theorem rayon_callback_result_success {E : Type} (item : core.result.Result Unit E) (flow : Flow E)
    (branched : result_branch item = ok flow) : flow = .Continue () ↔ item = .Ok () := by
  rw [rayon_callback_result_branch, Result.ok.injEq] at branched
  rw [← branched]
  cases item with
  | Ok value => cases value; simp
  | Err error => simp

/-- The locked Result conversion preserves which continuation runs
after the Rayon reduction. -/
theorem rayon_result_finish_success_path {E A : Type} (reduction : Result (Flow E))
    (onSuccess : Result A) (onError : E → Result A) :
    (do let flow ← reduction
        let returned ← result_finish flow
        match returned with
        | .Ok () => onSuccess
        | .Err reason => onError reason) =
      (reduction >>= fun
        | .Continue () => onSuccess
        | .Break reason => onError reason) := by
  cases reduction with
  | fail reason => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | Continue output => cases output; rfl
    | Break reason => rfl

/-- The folder observes cancellation only after a successful callback.
Both closures retain their updated state while the range continues. -/
def runRayonFolder {E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool) :
    Nat → Std.Usize → F → O → Result (Flow E)
  | 0, _, _, _ => ok (.Continue ())
  | remaining + 1, index, callback, observer => do
    let (result, updated) ← call.call_mut callback index
    match result with
    | .Err error => ok (.Break error)
    | .Ok () =>
      let (full, observed) ← load.call_mut observer index
      if full then ok (.Continue ()) else
        let next ← index + 1#usize
        runRayonFolder call load remaining next updated observed

private theorem rayon_folder_consume_unfold {E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (range : core.ops.range.Range Std.Usize) (callback : F) (observer : O) :
    folder_consume_loop call load range callback observer =
      match folder_consume_loop.body call load range callback observer with
      | ok (.cont (next, updated, observed)) => folder_consume_loop call load next updated observed
      | ok (.done flow) => ok flow
      | fail error => fail error
      | div => div := by
  unfold folder_consume_loop
  rw [loop]
  dsimp only
  cases folder_consume_loop.body call load range callback observer with
  | ok action =>
    cases action with
    | cont state => cases state; rfl
    | done flow => rfl
  | fail _ | div => rfl

private theorem rayon_folder_consume_range_exact {E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (range : core.ops.range.Range Std.Usize) (callback : F) (observer : O)
    (remaining : Nat) (count : range.end.val - range.start.val = remaining) :
    folder_consume_loop call load range callback observer =
      runRayonFolder call load remaining range.start callback observer := by
  induction remaining generalizing range callback observer with
  | zero =>
    have exhausted : range.end.val ≤ range.start.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, _⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec range exhausted)
    subst index
    rw [rayon_folder_consume_unfold]
    simp only [folder_consume_loop.body, fetched, bind_tc_ok, runRayonFolder]
  | succ remaining ih =>
    have nonempty : range.start.val < range.end.val := by omega
    obtain ⟨⟨index, next⟩, fetched, indexEq, startEq, endEq⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec range nonempty)
    subst index
    have nextCount : next.end.val - next.start.val = remaining := by rw [endEq, startEq]; omega
    rw [rayon_folder_consume_unfold]
    simp only [folder_consume_loop.body, fetched, bind_tc_ok, runRayonFolder]
    cases called : call.call_mut callback range.start with
    | fail _ | div => rfl
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error => rfl
      | Ok success =>
        cases success
        cases loaded : load.call_mut observer range.start with
        | fail _ | div => rfl
        | ok pair =>
          obtain ⟨full, observed⟩ := pair
          cases full with
          | true => rfl
          | false =>
            have fits : range.start.val + (1#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
            obtain ⟨nextIndex, added, value⟩ := WP.spec_imp_exists
              (Usize.add_spec (x := range.start) (y := 1#usize) fits)
            have same : nextIndex = next.start := UScalar.eq_of_val_eq (value.trans startEq.symm)
            subst nextIndex
            simp only [result_branch, consume, bind_tc_ok, Bool.false_eq_true, ite_false, added]
            exact ih next updated observed nextCount

/-- The extracted sequential folder returns the first callback error or
success at exhaustion or the first observed cancellation. -/
theorem rayon_folder_consume_exact {E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (callback : F) (observer : O) (count : Std.Usize) :
    folder_consume call load callback observer count =
      runRayonFolder call load count.val 0#usize callback observer :=
  rayon_folder_consume_range_exact call load ⟨0#usize, count⟩ callback observer count.val
    (Nat.sub_zero count.val)

/-- A folder stops only after its own callback fails or it observes a
previously set cancellation flag. A stale false observation is allowed. -/
theorem rayon_folder_stop_has_reason {E : Type} (control : Flow E) (observed flag : Bool)
    (observation : observed = true → flag = true)
    (stopped : statement.rayon_control.folder_full control observed = ok true) :
    flag = true ∨ ∃ error, control = .Break error := by
  cases control with
  | Continue success =>
    exact Or.inl (observation (Result.ok.inj stopped))
  | Break error =>
    exact Or.inr ⟨error, rfl⟩

private def combineFlow {E : Type} : Flow E → Flow E → Flow E
  | .Continue (), right => right
  | .Break err, _ => .Break err

private theorem consume_flow {E : Type} (left right : Flow E) :
    consume left right = ok (combineFlow left right) := by
  cases left <;> cases right <;> rfl

private theorem join_flow {E : Type} (left right : Flow E) :
    join left right = ok (combineFlow left right) := by
  cases left <;> cases right <;> rfl

private def summarizeFlow {E : Type} (items : List (Flow E)) : Flow E :=
  items.foldr combineFlow (.Continue ())

private theorem flow_append {E : Type} (left right : List (Flow E)) :
    summarizeFlow (left ++ right) = combineFlow (summarizeFlow left) (summarizeFlow right) := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    cases head <;> simp [summarizeFlow,combineFlow] at *
    exact ih

private theorem folder_flow {E : Type} (items : List (Flow E)) (initial : Flow E) :
    items.foldlM consume initial = ok (combineFlow initial (summarizeFlow items)) := by
  induction items generalizing initial with
  | nil => cases initial <;> rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons,consume_flow,bind_tc_ok,ih]
    cases initial <;> cases x <;> rfl

/-- A completed reduction tree records the worker results consumed by each folder. -/
inductive RayonReduction (E : Type) where
  | folder (consumed : List (Flow E))
  | join (left right : RayonReduction E)

def RayonReduction.items {E : Type} : RayonReduction E → List (Flow E)
  | .folder consumed => consumed
  | .join left right => left.items ++ right.items

def RayonReduction.run {E : Type} : RayonReduction E → Result (Flow E)
  | .folder consumed => consumed.foldlM consume (.Continue ())
  | .join left right => do
    let l ← left.run
    let r ← right.run
    statement.rayon_control.join l r

theorem rayon_reduction_exact {E : Type} (tree : RayonReduction E) :
    tree.run = ok (summarizeFlow tree.items) := by
  induction tree with
  | folder consumed => exact folder_flow consumed (.Continue ())
  | join left right hl hr =>
    simp only [RayonReduction.run,RayonReduction.items,hl,hr,bind_tc_ok,join_flow,flow_append]

/-- Converting each child to a Rust Result before joining preserves the
same control as joining the two completed child controls directly. -/
private theorem rayon_join_results_exact {E : Type} (left right : Flow E) :
    (do
      let a ← result_finish left
      let b ← result_finish right
      join_results (a, b)) =
    (join left right >>= result_finish) := by
  cases left <;> cases right <;> rfl

/-- Evaluate each folder's Rust result and pass the ordered pair returned
by the join to the extracted reducer. -/
def RayonReduction.returned {E : Type} : RayonReduction E → Result (core.result.Result Unit E)
  | .folder consumed => consumed.foldlM consume (.Continue ()) >>= result_finish
  | .join left right => do
    let a ← left.returned
    let b ← right.returned
    join_results (a, b)

theorem rayon_reduction_returned_exact {E : Type} (tree : RayonReduction E) :
    tree.returned = (tree.run >>= result_finish) := by
  induction tree with
  | folder consumed => rfl
  | join left right leftIH rightIH =>
    simp only [RayonReduction.returned, RayonReduction.run, leftIH, rightIH]
    cases left.run with
    | fail error => rfl
    | div => rfl
    | ok leftFlow =>
      cases right.run with
      | fail error => cases leftFlow <;> rfl
      | div => cases leftFlow <;> rfl
      | ok rightFlow => exact rayon_join_results_exact leftFlow rightFlow

/-- The joined Rust result gates the caller suffix using the same branch
as the reduction control, preserving the original callback error. -/
theorem rayon_reduction_returned_gate {E A : Type} (tree : RayonReduction E)
    (suffix : Result A) (rejected : E → Result A) :
    (tree.returned >>= fun | .Ok _ => suffix | .Err error => rejected error) =
      (tree.run >>= fun | .Continue _ => suffix | .Break error => rejected error) := by
  rw [rayon_reduction_returned_exact, rayon_reduction_exact]
  cases summarizeFlow tree.items <;> rfl

/-- For a fixed set of consumed callbacks, the joined Rust result
reports the first error in producer order. -/
theorem rayon_reduction_first_error {E : Type} (tree : RayonReduction E) :
    tree.returned = ok (match tree.items.findSome? (fun
      | .Continue _ => none
      | .Break error => some error) with
      | none => .Ok ()
      | some error => .Err error) := by
  rw [rayon_reduction_returned_exact, rayon_reduction_exact, bind_tc_ok]
  generalize tree.items = items
  induction items with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | Break error => rfl
    | Continue value =>
      cases value
      exact ih

private theorem summarize_success {E : Type} (items : List (Flow E)) :
    summarizeFlow items = .Continue () ↔ ∀ x ∈ items, x = .Continue () := by
  induction items with
  | nil => simp [summarizeFlow]
  | cons x xs ih =>
    cases x <;> simp [summarizeFlow,combineFlow] at *
    exact ih

theorem rayon_reduction_success {E : Type} (tree : RayonReduction E) :
    tree.run = ok (.Continue ()) ↔ ∀ x ∈ tree.items, x = .Continue () := by
  rw [rayon_reduction_exact,Result.ok.injEq,summarize_success]

/-- A successful join rules out every cancellation store from the consumed
prefix of any contributing folder, even when other folders finish later. -/
theorem rayon_success_no_cancel_store {E : Type} (tree : RayonReduction E)
    (success : tree.run = ok (.Continue ())) (consumed : List (Flow E))
    (inTree : ∀ x ∈ consumed, x ∈ tree.items) (err : E) :
    consumed.foldlM consume (.Continue ()) ≠ ok (.Break err) := by
  have accepted := (rayon_reduction_success tree).mp success
  have all := (summarize_success consumed).mpr (fun x hx => accepted x (inTree x hx))
  rw [folder_flow,all]
  intro impossible
  cases impossible

/-- Each drive leaf owns its input segment. A short-circuited folder retains
the unconsumed suffix, including the whole segment for a cancelled split. -/
inductive RayonDrive (J E : Type) where
  | folder (consumed : List (J × Flow E)) (skipped : List J)
  | split (left right : RayonDrive J E)

def RayonDrive.assigned {J E : Type} : RayonDrive J E → List J
  | .folder consumed skipped => consumed.map Prod.fst ++ skipped
  | .split left right => left.assigned ++ right.assigned

def RayonDrive.completed {J E : Type} : RayonDrive J E → List (J × Flow E)
  | .folder consumed _ => consumed
  | .split left right => left.completed ++ right.completed

def RayonDrive.reduction {J E : Type} : RayonDrive J E → RayonReduction E
  | .folder consumed _ => .folder (consumed.map Prod.snd)
  | .split left right => .join left.reduction right.reduction

/-- Execute only the callbacks consumed by the scheduled folders and join
their results with the extracted Rayon reducer. -/
def RayonDrive.runCallbacks {J E : Type} (callback : J → Result (statement.rayon_control.Flow E)) :
    RayonDrive J E → Result (statement.rayon_control.Flow E)
  | .folder consumed _ => do
    let items ← (consumed.map Prod.fst).mapM callback
    (.folder items : RayonReduction E).run
  | .split left right => do
    let first ← left.runCallbacks callback
    let second ← right.runCallbacks callback
    statement.rayon_control.join first second

/-- A finished drive's reduction is recovered by running the callback
on each consumed job. The recorded flow is used only as proof evidence. -/
theorem rayon_run_callbacks_exact {J E : Type} (drive : RayonDrive J E)
    (callback : J → Result (statement.rayon_control.Flow E))
    (returns : ∀ job flow, (job, flow) ∈ drive.completed → callback job = ok flow) :
    drive.runCallbacks callback = drive.reduction.run := by
  have folder (consumed : List (J × statement.rayon_control.Flow E))
      (each : ∀ job flow, (job, flow) ∈ consumed → callback job = ok flow) :
      (consumed.map Prod.fst).mapM callback = ok (consumed.map Prod.snd) := by
    induction consumed with
    | nil => rfl
    | cons head tail ih =>
      have first := each head.1 head.2 (List.mem_cons_self ..)
      have rest := ih (fun j f member => each j f (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, List.mapM_cons, first, rest, bind_tc_ok]
      rfl
  induction drive with
  | folder consumed skipped =>
    rw [RayonDrive.runCallbacks, RayonDrive.reduction, folder consumed returns, bind_tc_ok]
  | split left right ihLeft ihRight =>
    have leftAt := ihLeft (fun job flow member => returns job flow (List.mem_append_left _ member))
    have rightAt := ihRight (fun job flow member => returns job flow (List.mem_append_right _ member))
    rw [RayonDrive.runCallbacks, RayonDrive.reduction, RayonReduction.run, leftAt, rightAt]

private theorem completed_items {J E : Type} (drive : RayonDrive J E) :
    drive.reduction.items = drive.completed.map Prod.snd := by
  induction drive with
  | folder => rfl
  | split left right hl hr => simp [RayonDrive.reduction,RayonReduction.items,RayonDrive.completed,hl,hr]

/-- Record the origin of each stop at a folder with remaining work. The
witness is a consumed prefix whose control caused the shared flag to be set. -/
def RayonDrive.stopsAccounted {J E : Type} (whole : RayonReduction E) : RayonDrive J E → Prop
  | .folder _ skipped => skipped ≠ [] → ∃ prefixItems : List (Flow E), ∃ e : E,
      (∀ x ∈ prefixItems, x ∈ whole.items) ∧ prefixItems.foldlM consume (.Continue ()) = ok (.Break e)
  | .split left right => left.stopsAccounted whole ∧ right.stopsAccounted whole

private theorem no_skipped_jobs {J E : Type} (drive : RayonDrive J E) (whole : RayonReduction E)
    (stops : drive.stopsAccounted whole) (success : whole.run = ok (.Continue ())) :
    drive.assigned = drive.completed.map Prod.fst := by
  induction drive with
  | folder done skipped =>
    have empty : skipped = [] := by
      by_contra nonempty
      obtain ⟨items,e,inTree,store⟩ := stops nonempty
      exact rayon_success_no_cancel_store whole success items inTree e store
    simp [RayonDrive.assigned,RayonDrive.completed,empty]
  | split left right hl hr =>
    simp [RayonDrive.assigned,RayonDrive.completed,hl stops.1,hr stops.2]

theorem rayon_drive_success {J E : Type} (drive : RayonDrive J E)
    (stops : drive.stopsAccounted drive.reduction) (success : drive.reduction.run = ok (.Continue ())) :
    drive.completed = drive.assigned.map (fun job => (job,Flow.Continue ())) := by
  rw [no_skipped_jobs drive drive.reduction stops success,List.map_map]
  have all := (rayon_reduction_success drive.reduction).mp success
  rw [completed_items] at all
  apply List.ext_getElem
  · simp
  · intro i ha hb
    rw [List.getElem_map]
    exact Prod.ext rfl (all _ (List.mem_map.mpr ⟨_,List.getElem_mem ha,rfl⟩))

open FormalProof4FHE.HasteBoots

/-- A successful reduction of the checked zip returns one successful result
per original sampled index and received column, in producer order. -/
theorem rayon_opening_jobs {E : Type} (indices : List Nat) (columns : List NativeGoldColumnAuthentication.Column)
    (drive : RayonDrive NativeGoldColumnWorker.Job E)
    (attached : NativeGoldPcsWorkers.attach indices columns = some drive.assigned)
    (stops : drive.stopsAccounted drive.reduction) (success : drive.reduction.run = ok (.Continue ())) :
    drive.completed.map (fun result => result.1.index) = indices ∧
    drive.completed.map (fun result => result.1.column) = columns ∧
    ∀ result ∈ drive.completed, result.2 = .Continue () := by
  have paired := NativeGoldPcsWorkers.attach_spec _ _ _ attached
  rw [rayon_drive_success drive stops success]
  refine ⟨?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def] using paired.1
  · simpa only [List.map_map,Function.comp_def] using paired.2
  · intro result member
    obtain ⟨job,_,rfl⟩ := List.mem_map.mp member
    rfl

/-- One scheduler step. A split partitions one untouched segment. Consumption
advances only its head and sets the shared flag on a failed folder control.
Sibling steps may interleave arbitrarily, including after cancellation. -/
inductive RayonStep {J E : Type} : Bool → RayonDrive J E → Bool → RayonDrive J E → Prop where
  | split (left right : List J) (flag : Bool) :
      RayonStep flag (.folder [] (left ++ right)) flag (.split (.folder [] left) (.folder [] right))
  | consume (done : List (J × Flow E)) (job : J) (rest : List J) (item : Flow E) (flag : Bool)
      (control : Flow E)
      (ran : ((done.map Prod.snd) ++ [item]).foldlM statement.rayon_control.consume (.Continue ()) = ok control) :
      RayonStep flag (.folder done (job :: rest))
        (match control with | .Continue _ => flag | .Break _ => true) (.folder (done ++ [(job,item)]) rest)
  | left {flag next a b} (sibling : RayonDrive J E) (step : RayonStep flag a next b) :
      RayonStep flag (.split a sibling) next (.split b sibling)
  | right {flag next a b} (sibling : RayonDrive J E) (step : RayonStep flag a next b) :
      RayonStep flag (.split sibling a) next (.split sibling b)

inductive RayonRun {J E : Type} (jobs : List J) : Bool → RayonDrive J E → Prop where
  | initial : RayonRun jobs false (.folder [] jobs)
  | advance {flag next a b} (prior : RayonRun jobs flag a) (step : RayonStep flag a next b) :
      RayonRun jobs next b

/-- Events recorded at a folder, addressed by its path in the split
tree. The checker reads the consumed job from the producer segment. -/
inductive RayonEvent (E : Type) where
  | split (offset : Nat)
  | callback (result : Flow E)

private def replayRayonStep {J E : Type} (event : RayonEvent E) :
    List Bool → Bool → RayonDrive J E → Option (Bool × RayonDrive J E)
  | [], flag, .folder taken todo =>
    match event with
    | .split offset =>
      if taken = [] ∧ offset ≤ todo.length then
        some (flag, .split (.folder [] (todo.take offset)) (.folder [] (todo.drop offset)))
      else none
    | .callback result =>
      match todo with
      | [] => none
      | job :: rest =>
        match (taken.map Prod.snd ++ [result]).foldlM consume (.Continue ()) with
        | ok control => some ((match control with | .Continue _ => flag | .Break _ => true),
            .folder (taken ++ [(job, result)]) rest)
        | _ => none
  | false :: path, flag, .split left right =>
    (replayRayonStep event path flag left).map fun (next, subtree) => (next, .split subtree right)
  | true :: path, flag, .split left right =>
    (replayRayonStep event path flag right).map fun (next, subtree) => (next, .split left subtree)
  | _, _, _ => none

private theorem rayon_max_usize_exact (a b : Std.Usize) :
    ∃ value, max_usize a b = ok value ∧ value.val = max a.val b.val := by
  by_cases smaller : a < b
  · have bounded := (UScalar.lt_equiv ..).mp smaller
    exact ⟨b, by simp [max_usize, smaller], (Nat.max_eq_right bounded.le).symm⟩
  · have bounded : b.val ≤ a.val := Nat.le_of_not_gt (fun lt => smaller ((UScalar.lt_equiv ..).mpr lt))
    exact ⟨a, by simp [max_usize, smaller], (Nat.max_eq_left bounded).symm⟩

/-- The pinned splitter clamps the minimum and divisor to one and raises
the initial split budget only if the prescribed maximum requires it. -/
theorem rayon_splitter_bounds_exact (minimum maximum len threads : Std.Usize) :
    ∃ bound budget, splitter_bounds minimum maximum len threads = ok (bound, budget) ∧
      bound.val = max minimum.val 1 ∧ budget.val = max threads.val (len.val / max maximum.val 1) := by
  obtain ⟨bound, minimumAt, boundVal⟩ := rayon_max_usize_exact minimum 1#usize
  obtain ⟨divisor, maximumAt, divisorVal⟩ := rayon_max_usize_exact maximum 1#usize
  change divisor.val = max maximum.val 1 at divisorVal
  have positive : divisor.val ≠ 0 := by
    rw [divisorVal]
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < (1#usize : Std.Usize).val) (Nat.le_max_right ..))
  obtain ⟨quotient, divided, quotientVal⟩ := WP.spec_imp_exists (Usize.div_spec len positive)
  by_cases grow : threads < quotient
  · have larger := (UScalar.lt_equiv ..).mp grow
    refine ⟨bound, quotient, ?_, boundVal, ?_⟩
    · simp [splitter_bounds, LengthSplitter.new, Splitter.new, minimumAt, maximumAt, divided, larger]
    · simpa only [quotientVal, divisorVal] using (Nat.max_eq_right larger.le).symm
  · have retained : quotient.val ≤ threads.val :=
      Nat.le_of_not_gt (fun lt => grow ((UScalar.lt_equiv ..).mpr lt))
    refine ⟨bound, threads, ?_, boundVal, ?_⟩
    · simp [splitter_bounds, LengthSplitter.new, Splitter.new, minimumAt, maximumAt, divided, Nat.not_lt.mpr retained]
    · simpa only [quotientVal, divisorVal] using (Nat.max_eq_left retained).symm

/-- An upper working length at least as large as the producer does not
increase the initial budget when there is at least one worker. -/
theorem rayon_splitter_large_maximum {minimum maximum len threads : Std.Usize}
    (fits : len.val ≤ maximum.val) (workers : 0 < threads.val) :
    ∃ bound, splitter_bounds minimum maximum len threads = ok (bound, threads) ∧
      bound.val = max minimum.val 1 := by
  obtain ⟨bound, budget, initialized, minimumVal, budgetVal⟩ :=
    rayon_splitter_bounds_exact minimum maximum len threads
  let divisor := max maximum.val 1
  have positive : 0 < divisor := lt_of_lt_of_le (by decide) (Nat.le_max_right ..)
  have cap : len.val / divisor ≤ 1 := by
    have bounded : len.val ≤ divisor := fits.trans (Nat.le_max_left ..)
    simpa only [Nat.div_self positive] using (Nat.div_le_div_right (c := divisor) bounded)
  have same : budget = threads := UScalar.eq_of_val_eq
    (budgetVal.trans (Nat.max_eq_left (cap.trans workers)))
  exact ⟨bound, same ▸ initialized, minimumVal⟩

/-- A length-qualified fork halves the budget, with a stolen job allowed
to restore it to the current worker count. Rejected forks retain the budget. -/
theorem rayon_splitter_step_exact (minimum splits len : Std.Usize) (stolen : Bool) (threads : Std.Usize) :
    ∃ fork budget, splitter_step minimum splits len stolen threads = ok (fork, budget) ∧
      fork = (decide (minimum.val ≤ len.val / 2) && (stolen || decide (0 < splits.val))) ∧
      budget.val = if fork then
        if stolen then max threads.val (splits.val / 2) else splits.val / 2
      else splits.val := by
  have two : (2#usize : Std.Usize).val ≠ 0 := by decide
  obtain ⟨mid, divided, midVal⟩ := WP.spec_imp_exists (Usize.div_spec len two)
  change mid.val = len.val / 2 at midVal
  by_cases fits : minimum.val ≤ mid.val
  · have fitsNat : minimum.val ≤ len.val / 2 := by
      rw [← midVal]
      exact fits
    cases stolen with
    | false =>
      by_cases hasBudget : 0#usize < splits
      · have positive : 0 < splits.val := (UScalar.lt_equiv ..).mp hasBudget
        obtain ⟨half, halved, halfVal⟩ := WP.spec_imp_exists (Usize.div_spec splits two)
        refine ⟨true, half, ?_, ?_, halfVal⟩
        · simp [splitter_step, LengthSplitter.try_split, Splitter.try_split, divided, fits, hasBudget, halved]
        · simp [fitsNat, positive]
      · have empty : ¬ 0 < splits.val := fun positive => hasBudget ((UScalar.lt_equiv ..).mpr positive)
        refine ⟨false, splits, ?_, ?_, rfl⟩
        · simp [splitter_step, LengthSplitter.try_split, Splitter.try_split, divided, hasBudget]
        · simp [fitsNat, empty]
    | true =>
      obtain ⟨half, halved, halfVal⟩ := WP.spec_imp_exists (Usize.div_spec splits two)
      obtain ⟨restored, restoredAt, restoredVal⟩ := rayon_max_usize_exact threads half
      refine ⟨true, restored, ?_, ?_, restoredVal.trans (congrArg (max threads.val) halfVal)⟩
      · simp [splitter_step, LengthSplitter.try_split, Splitter.try_split, divided, fits, halved, restoredAt]
      · simp [fitsNat]
  · have missing : ¬ minimum.val ≤ len.val / 2 := by
      rw [← midVal]
      exact fits
    refine ⟨false, splits, ?_, ?_, rfl⟩
    · simp [splitter_step, LengthSplitter.try_split, divided, fits]
    · simp [missing]

/-- The bridge first checks the consumer flag. Only a clear read reaches
the splitter, and a fork returns the arguments of the two child calls. -/
theorem rayon_bridge_choice_exact (observed : Bool)
    (minimum budget len : Std.Usize) (migrated : Bool) (threads : Std.Usize) :
    ∃ choice, bridge_choice observed minimum budget len migrated threads = ok choice ∧
      (match choice with
      | .Cancelled => observed = true
      | .Fold => observed = false ∧ splitter_step minimum budget len migrated threads = ok (false, budget)
      | .Fork left right remaining => observed = false ∧
          splitter_step minimum budget len migrated threads = ok (true, remaining) ∧
          left.val = len.val / 2 ∧ right.val = len.val - left.val) := by
  cases observed with
  | true => exact ⟨.Cancelled, rfl, rfl⟩
  | false =>
    obtain ⟨fork, remaining, ran, _, budgetVal⟩ :=
      rayon_splitter_step_exact minimum budget len migrated threads
    cases fork with
    | false =>
      have retained : remaining = budget := UScalar.eq_of_val_eq (by simpa using budgetVal)
      exact ⟨.Fold, by simp [bridge_choice, ran], rfl, retained ▸ ran⟩
    | true =>
      obtain ⟨mid, divided, leftLength⟩ := WP.spec_imp_exists
        (Usize.div_spec len (by decide : (2#usize : Std.Usize).val ≠ 0))
      change mid.val = len.val / 2 at leftLength
      have fits : mid.val ≤ len.val := by rw [leftLength]; exact Nat.div_le_self _ _
      obtain ⟨right, subtracted, rightLength⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := len) (y := mid) fits)
      exact ⟨.Fork mid right remaining, by simp [bridge_choice, ran, divided, subtracted],
        rfl, ran, leftLength, rightLength.1⟩

/-- The clear-flag bridge decision can be checked using natural arithmetic.
A fork reports the left length, right length, and inherited budget. -/
theorem rayon_clear_bridge_choice_values (minimum budget len : Std.Usize)
    (migrated : Bool) (threads : Std.Usize) :
    (match bridge_choice false minimum budget len migrated threads with
    | ok (.Fork left right remaining) => some (left.val, right.val, remaining.val)
    | _ => none) =
      if minimum.val ≤ len.val / 2 ∧ (migrated = true ∨ 0 < budget.val) then
        some (len.val / 2, len.val - len.val / 2,
          if migrated then max threads.val (budget.val / 2) else budget.val / 2)
      else none := by
  obtain ⟨choice, ran, related⟩ := rayon_bridge_choice_exact false minimum budget len migrated threads
  obtain ⟨fork, remaining, stepped, decision, remainingVal⟩ :=
    rayon_splitter_step_exact minimum budget len migrated threads
  rw [ran]
  cases choice with
  | Cancelled => contradiction
  | Fold =>
    rw [related.2] at stepped
    cases stepped
    have denied : ¬ (minimum.val ≤ len.val / 2 ∧ (migrated = true ∨ 0 < budget.val)) := by
      intro allowed
      have enabled :
          (decide (minimum.val ≤ len.val / 2) && (migrated || decide (0 < budget.val))) = true := by
        simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using allowed
      rw [enabled] at decision
      contradiction
    simp [denied]
  | Fork left right next =>
    obtain ⟨_, permitted, leftVal, rightVal⟩ := related
    rw [permitted] at stepped
    cases stepped
    have allowed : minimum.val ≤ len.val / 2 ∧ (migrated = true ∨ 0 < budget.val) := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] using decision.symm
    simp [allowed, leftVal, rightVal, remainingVal]

/-- Replay a clear-flag decision using arithmetic that reduces in the kernel.
Use the extracted operation when a result lies outside the portable bounds. -/
def rayonClearBridgeChoice (minimum budget len : Std.Usize)
    (migrated : Bool) (threads : Std.Usize) : Result statement.rayon_control.BridgeChoice :=
  let left := len.val / 2
  let right := len.val - left
  let next := if migrated then max threads.val (budget.val / 2) else budget.val / 2
  if minimum.val ≤ left ∧ (migrated = true ∨ 0 < budget.val) then
    if h : left ≤ UScalar.cMax .Usize ∧ right ≤ UScalar.cMax .Usize ∧ next ≤ UScalar.cMax .Usize then
      ok (.Fork (UScalar.ofNat left h.1) (UScalar.ofNat right h.2.1) (UScalar.ofNat next h.2.2))
    else bridge_choice false minimum budget len migrated threads
  else ok .Fold

@[simp] theorem rayonClearBridgeChoice_eq (minimum budget len : Std.Usize)
    (migrated : Bool) (threads : Std.Usize) :
    rayonClearBridgeChoice minimum budget len migrated threads =
      bridge_choice false minimum budget len migrated threads := by
  have values := rayon_clear_bridge_choice_values minimum budget len migrated threads
  obtain ⟨choice, ran, related⟩ :=
    rayon_bridge_choice_exact false minimum budget len migrated threads
  rw [ran] at values
  unfold rayonClearBridgeChoice
  dsimp only
  split
  next allowed =>
    by_cases fits : len.val / 2 ≤ UScalar.cMax .Usize ∧
        len.val - len.val / 2 ≤ UScalar.cMax .Usize ∧
        (if migrated then max threads.val (budget.val / 2) else budget.val / 2) ≤
          UScalar.cMax .Usize
    · rw [dite_eq_left fits]
      rw [ite_eq_left allowed] at values
      rw [ran]
      cases choice with
      | Cancelled => contradiction
      | Fold => contradiction
      | Fork left right next =>
        simp only [Option.some.injEq, Prod.mk.injEq] at values
        have l : left = UScalar.ofNat (len.val / 2) fits.1 := UScalar.eq_of_val_eq values.1
        have r : right = UScalar.ofNat (len.val - len.val / 2) fits.2.1 :=
          UScalar.eq_of_val_eq values.2.1
        have n : next = UScalar.ofNat
            (if migrated then max threads.val (budget.val / 2) else budget.val / 2) fits.2.2 :=
          UScalar.eq_of_val_eq values.2.2
        rw [l, r, n]
    · rw [dite_eq_right fits]
  next denied =>
    rw [ite_eq_right denied] at values
    rw [ran]
    cases choice <;> first | rfl | contradiction

/-- The locked indexed bridge uses this midpoint for both the producer
and consumer. Replaying the split preserves the two contiguous job segments. -/
theorem rayon_bridge_midpoint_replay {J E : Type} (jobs : List J) (flag : Bool)
    (length : Std.Usize) (lengthEq : length.val = jobs.length) :
    ∃ midpoint : Std.Usize,
      statement.rayon_control.bridge_midpoint length = ok midpoint ∧
      midpoint.val = jobs.length / 2 ∧
      replayRayonStep (E := E) (.split midpoint.val) [] flag (.folder [] jobs) =
        some (flag, .split (.folder [] (jobs.take (jobs.length / 2)))
          (.folder [] (jobs.drop (jobs.length / 2)))) := by
  obtain ⟨midpoint, divided, value⟩ := WP.spec_imp_exists
    (Usize.div_spec length (by decide : (2#usize : Std.Usize).val ≠ 0))
  have two : (2#usize : Std.Usize).val = 2 := by decide
  have atHalf : midpoint.val = jobs.length / 2 := by simpa only [lengthEq, two] using value
  refine ⟨midpoint, divided, atHalf, ?_⟩
  simp [replayRayonStep, atHalf, Nat.div_le_self]

/-- A successful callback invocation contributes its Rust result to the
folder that owns the next job. The replay sets the flag on a failed control. -/
theorem rayon_replay_callback_result {J E : Type} (consumed : List (J × Flow E))
    (job : J) (rest : List J) (flag : Bool) (item : core.result.Result Unit E) :
    ∃ flow control : Flow E,
      result_branch item = ok flow ∧
      (consumed.map Prod.snd ++ [flow]).foldlM consume (.Continue ()) = ok control ∧
      replayRayonStep (.callback flow) [] flag (.folder consumed (job :: rest)) =
        some ((match control with | .Continue _ => flag | .Break _ => true),
          .folder (consumed ++ [(job, flow)]) rest) := by
  let flow := match item with | .Ok () => Flow.Continue () | .Err error => Flow.Break error
  let control := summarizeFlow (consumed.map Prod.snd ++ [flow])
  have branched : result_branch item = ok flow := rayon_callback_result_branch item
  have folded : (consumed.map Prod.snd ++ [flow]).foldlM consume (.Continue ()) = ok control :=
    folder_flow _ (.Continue ())
  exact ⟨flow, control, branched, folded, by simp only [replayRayonStep, folded]⟩

/-- Identify the folder or subtree referred to by a replay event. -/
def RayonDrive.atPath {J E : Type} (drive : RayonDrive J E) (path : List Bool) :
    Option (RayonDrive J E) :=
  match path with
  | [] => some drive
  | direction :: path =>
    match drive with
    | .folder .. => none
    | .split left right => (if direction then right else left).atPath path
termination_by structural path

/-- A local split or callback can be replayed at its path in the current
tree, retaining the sibling at every level. -/
theorem replayRayonStep_atPath {J E : Type} (event : RayonEvent E) (path : List Bool)
    (flag next : Bool) (before localBefore localAfter : RayonDrive J E)
    (located : before.atPath path = some localBefore)
    (step : replayRayonStep event [] flag localBefore = some (next, localAfter)) :
    ∃ after, replayRayonStep event path flag before = some (next, after) ∧
      after.atPath path = some localAfter := by
  induction path generalizing before with
  | nil =>
    change some before = some localBefore at located
    cases located
    exact ⟨localAfter, step, rfl⟩
  | cons direction path ih =>
    cases before with
    | folder consumed rest => cases direction <;> cases located
    | split left right =>
      cases direction with
      | false =>
        obtain ⟨after, replayed, atPath⟩ := ih left located
        exact ⟨.split after right, by simp only [replayRayonStep, replayed, Option.map_some], atPath⟩
      | true =>
        obtain ⟨after, replayed, atPath⟩ := ih right located
        exact ⟨.split left after, by simp only [replayRayonStep, replayed, Option.map_some], atPath⟩

private theorem replayRayonStep_sound {J E : Type} (event : RayonEvent E)
    (path : List Bool) (flag next : Bool) (before after : RayonDrive J E)
    (ran : replayRayonStep event path flag before = some (next, after)) :
    RayonStep flag before next after := by
  induction path generalizing flag next before after with
  | nil =>
    cases before with
    | split left right => cases ran
    | folder taken todo =>
      cases event with
      | split offset =>
        cases taken with
        | cons head tail => cases ran
        | nil =>
          by_cases inside : offset ≤ todo.length
          · simp only [replayRayonStep, eq_self, inside, and_true, ite_true,
              Option.some.injEq, Prod.mk.injEq] at ran
            obtain ⟨rfl, rfl⟩ := ran
            simpa only [List.take_append_drop] using
              (RayonStep.split (todo.take offset) (todo.drop offset) _)
          · simp [replayRayonStep, inside] at ran
      | callback result =>
        cases todo with
        | nil => cases ran
        | cons job rest =>
          cases reduced : (taken.map Prod.snd ++ [result]).foldlM consume (.Continue ()) with
          | ok control =>
            simp only [replayRayonStep, reduced, Option.some.injEq, Prod.mk.injEq] at ran
            obtain ⟨rfl, rfl⟩ := ran
            cases control <;> exact RayonStep.consume taken job rest result flag _ reduced
          | fail reason => simp only [replayRayonStep, reduced] at ran; contradiction
          | div => simp only [replayRayonStep, reduced] at ran; contradiction
  | cons direction path ih =>
    cases before with
    | folder taken todo => cases direction <;> cases ran
    | split left right =>
      cases direction with
      | false =>
        cases step : replayRayonStep event path flag left with
        | none => simp [replayRayonStep, step] at ran
        | some pair =>
          obtain ⟨mid, tree⟩ := pair
          simp only [replayRayonStep, step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
          obtain ⟨rfl, rfl⟩ := ran
          exact RayonStep.left right (ih _ _ _ _ step)
      | true =>
        cases step : replayRayonStep event path flag right with
        | none => simp [replayRayonStep, step] at ran
        | some pair =>
          obtain ⟨mid, tree⟩ := pair
          simp only [replayRayonStep, step, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ran
          obtain ⟨rfl, rfl⟩ := ran
          exact RayonStep.right left (ih _ _ _ _ step)

/-- Replay the worker log from the original producer jobs. A callback
cannot choose a different slot or run beyond its assigned segment. -/
def replayRayonRun {J E : Type} (jobs : List J) (events : List (List Bool × RayonEvent E)) :
    Option (Bool × RayonDrive J E) :=
  events.foldlM (fun (flag, drive) (path, event) => replayRayonStep event path flag drive)
    (false, .folder [] jobs)

private theorem replayRayonStep_complete {J E : Type}
    {flag next : Bool} {before after : RayonDrive J E}
    (step : RayonStep flag before next after) :
    ∃ path event, replayRayonStep event path flag before = some (next, after) := by
  induction step with
  | split left right flag =>
    exact ⟨[], .split left.length, by simp [replayRayonStep]⟩
  | consume done job rest item flag control ran =>
    exact ⟨[], .callback item, by cases control <;> simp only [replayRayonStep, ran]⟩
  | left sibling step ih =>
    obtain ⟨path, event, replayed⟩ := ih
    exact ⟨false :: path, event, by simp only [replayRayonStep, replayed, Option.map_some]⟩
  | right sibling step ih =>
    obtain ⟨path, event, replayed⟩ := ih
    exact ⟨true :: path, event, by simp only [replayRayonStep, replayed, Option.map_some]⟩

theorem replayRayonRun_complete {J E : Type} {jobs : List J} {flag : Bool} {drive : RayonDrive J E}
    (run : RayonRun jobs flag drive) :
    ∃ events, replayRayonRun jobs events = some (flag, drive) := by
  induction run with
  | initial => exact ⟨[], rfl⟩
  | advance prior step ih =>
    obtain ⟨events, recorded⟩ := ih
    obtain ⟨path, event, replayed⟩ := replayRayonStep_complete step
    refine ⟨events ++ [(path, event)], ?_⟩
    unfold replayRayonRun at recorded ⊢
    simp [List.foldlM_append, List.foldlM_cons, recorded, replayed]

theorem replayRayonRun_sound {J E : Type} (jobs : List J) (events : List (List Bool × RayonEvent E))
    (flag : Bool) (drive : RayonDrive J E)
    (ran : replayRayonRun jobs events = some (flag, drive)) : RayonRun jobs flag drive := by
  have replay (events : List (List Bool × RayonEvent E)) (start : Bool) (before : RayonDrive J E)
      (prior : RayonRun jobs start before)
      (done : events.foldlM (fun (flag, drive) (path, event) => replayRayonStep event path flag drive)
        (start, before) = some (flag, drive)) : RayonRun jobs flag drive := by
    induction events generalizing start before with
    | nil =>
      change some (start, before) = some (flag, drive) at done
      cases done
      exact prior
    | cons event todo ih =>
      obtain ⟨path, event⟩ := event
      simp only [List.foldlM_cons] at done
      cases first : replayRayonStep event path start before with
      | none => rw [first] at done; contradiction
      | some pair =>
        obtain ⟨next, after⟩ := pair
        rw [first] at done
        exact ih next after (prior.advance (replayRayonStep_sound event path start next before after first)) done
  exact replay events false (.folder [] jobs) .initial ran

/-- The native trace reports a producer length at a fork and a Rust
result and job at a callback. Replay checks the job against the head of
the producer segment before applying the result. -/
inductive NativeRayonEvent (J E : Type) where
  | split (length : Std.Usize)
  | callback (job : J) (result : core.result.Result Unit E)

private def nativeRayonEvent {J E : Type} [DecidableEq J] (before : RayonDrive J E) (path : List Bool) :
    NativeRayonEvent J E → Option (RayonEvent E)
  | .split length => do
    let .folder [] jobs ← before.atPath path | none
    if length.val = jobs.length ∧ 2 ≤ length.val then
      match statement.rayon_control.bridge_midpoint length with
      | ok midpoint => some (.split midpoint.val)
      | _ => none
    else none
  | .callback recordedJob result => do
    let .folder consumed (expectedJob :: _) ← before.atPath path | none
    if recordedJob ≠ expectedJob then none else
      -- A folder whose own result broke stops even if the shared load is stale.
      match (consumed.map Prod.snd).foldlM consume (.Continue ()) with
      | ok (.Continue ()) =>
        match result_branch result with
        | ok flow => some (.callback flow)
        | _ => none
      | _ => none

private def replayNativeRayonStep {J E : Type} [DecidableEq J] (event : NativeRayonEvent J E)
    (path : List Bool) (flag : Bool) (before : RayonDrive J E) : Option (Bool × RayonDrive J E) := do
  let translated ← nativeRayonEvent before path event
  replayRayonStep translated path flag before

/-- A fork permitted by the extracted splitter is a replayable native
fork. Its positive minimum gives nonempty contiguous child segments. -/
theorem rayon_splitter_fork_replay {J E : Type} [DecidableEq J]
    (jobs : List J) (flag stolen : Bool) (minimum budget len threads remaining : Std.Usize)
    (positive : 0 < minimum.val) (length : len.val = jobs.length)
    (forked : splitter_step minimum budget len stolen threads = ok (true, remaining)) :
    0 < jobs.length / 2 ∧ jobs.length / 2 < jobs.length ∧
    replayNativeRayonStep (E := E) (.split len) [] flag (.folder [] jobs) =
      some (flag, .split (.folder [] (jobs.take (jobs.length / 2))) (.folder [] (jobs.drop (jobs.length / 2)))) := by
  obtain ⟨fork, after, ran, decision, _⟩ := rayon_splitter_step_exact minimum budget len stolen threads
  rw [forked] at ran
  cases ran
  have valid := decision.symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  have atLeast := valid.1
  rw [length] at atLeast
  have nonempty : 0 < jobs.length / 2 := positive.trans_le atLeast
  have right : jobs.length / 2 < jobs.length := by omega
  have two : 1 < jobs.length := by omega
  obtain ⟨mid, divided, midpoint, replayed⟩ := rayon_bridge_midpoint_replay (E := E) jobs flag len length
  refine ⟨nonempty, right, ?_⟩
  have translated : nativeRayonEvent (.folder [] jobs) [] (.split len : NativeRayonEvent J E) =
      some (.split (jobs.length / 2)) := by
    simp [nativeRayonEvent, RayonDrive.atPath, length, two, divided, midpoint]
  simpa [replayNativeRayonStep, translated, midpoint] using replayed

/-- The lengths supplied to Rayon join agree with the corresponding
producer segments in native replay. -/
theorem rayon_bridge_choice_fork_replay {J E : Type} [DecidableEq J]
    (jobs : List J) (flag observed migrated : Bool)
    (minimum budget len threads left right remaining : Std.Usize)
    (positive : 0 < minimum.val) (length : len.val = jobs.length)
    (forked : bridge_choice observed minimum budget len migrated threads = ok (.Fork left right remaining)) :
    observed = false ∧
    0 < left.val ∧ 0 < right.val ∧ left.val + right.val = jobs.length ∧
    replayNativeRayonStep (E := E) (.split len) [] flag (.folder [] jobs) =
      some (flag, .split (.folder [] (jobs.take left.val)) (.folder [] (jobs.drop left.val))) := by
  obtain ⟨choice, ran, related⟩ := rayon_bridge_choice_exact observed minimum budget len migrated threads
  rw [forked] at ran
  cases ran
  obtain ⟨clear, allowed, leftLength, rightLength⟩ := related
  obtain ⟨nonempty, beforeEnd, replay⟩ :=
    rayon_splitter_fork_replay (E := E) jobs flag migrated minimum budget len threads remaining positive length allowed
  refine ⟨clear, ?_, ?_, ?_, ?_⟩
  · simpa only [leftLength, length] using nonempty
  · rw [rightLength, leftLength, length]
    omega
  · rw [rightLength, leftLength, length]
    omega
  · simpa only [leftLength, length] using replay

/-- A native split or callback checked within a folder can be replayed
at its path in the complete drive with the same flag and local result. -/
theorem replayNativeRayonStep_atPath {J E : Type} [DecidableEq J]
    (event : NativeRayonEvent J E) (path : List Bool) (flag next : Bool)
    (before localBefore localAfter : RayonDrive J E)
    (located : before.atPath path = some localBefore)
    (step : replayNativeRayonStep event [] flag localBefore = some (next, localAfter)) :
    ∃ after, replayNativeRayonStep event path flag before = some (next, after) ∧
      after.atPath path = some localAfter := by
  have translatedSame : nativeRayonEvent before path event = nativeRayonEvent localBefore [] event := by
    cases event <;> simp only [nativeRayonEvent, located, RayonDrive.atPath]
  cases translated : nativeRayonEvent localBefore [] event with
  | none => simp [replayNativeRayonStep, translated] at step
  | some projected =>
    have localStep : replayRayonStep projected [] flag localBefore = some (next, localAfter) := by
      simpa [replayNativeRayonStep, translated] using step
    obtain ⟨after, replayed, atPath⟩ :=
      replayRayonStep_atPath projected path flag next before localBefore localAfter located localStep
    exact ⟨after, by simpa [replayNativeRayonStep, translatedSame, translated] using replayed, atPath⟩

private theorem replayNativeRayonStep_sound {J E : Type} [DecidableEq J] (event : NativeRayonEvent J E)
    (path : List Bool) (flag next : Bool) (before after : RayonDrive J E)
    (ran : replayNativeRayonStep event path flag before = some (next, after)) :
    RayonStep flag before next after := by
  cases translated : nativeRayonEvent before path event with
  | none => simp [replayNativeRayonStep, translated] at ran
  | some event =>
    exact replayRayonStep_sound event path flag next before after
      (by simpa [replayNativeRayonStep, translated] using ran)

def replayNativeRayonRun {J E : Type} [DecidableEq J] (jobs : List J) (events : List (List Bool × NativeRayonEvent J E)) :
    Option (Bool × RayonDrive J E) :=
  events.foldlM (fun (flag, drive) (path, event) => replayNativeRayonStep event path flag drive)
    (false, .folder [] jobs)

theorem replayNativeRayonRun_sound {J E : Type} [DecidableEq J] (jobs : List J) (events : List (List Bool × NativeRayonEvent J E))
    (flag : Bool) (drive : RayonDrive J E)
    (ran : replayNativeRayonRun jobs events = some (flag, drive)) : RayonRun jobs flag drive := by
  have replay (todo : List (List Bool × NativeRayonEvent J E)) (start : Bool) (before : RayonDrive J E)
      (prior : RayonRun jobs start before)
      (done : todo.foldlM (fun (flag, drive) (path, event) => replayNativeRayonStep event path flag drive)
        (start, before) = some (flag, drive)) : RayonRun jobs flag drive := by
    induction todo generalizing start before with
    | nil =>
      change some (start, before) = some (flag, drive) at done
      cases done
      exact prior
    | cons event todo ih =>
      obtain ⟨path, event⟩ := event
      simp only [List.foldlM_cons] at done
      cases first : replayNativeRayonStep event path start before with
      | none => rw [first] at done; contradiction
      | some pair =>
        obtain ⟨next, after⟩ := pair
        rw [first] at done
        exact ih next after (prior.advance (replayNativeRayonStep_sound event path start next before after first)) done
  exact replay events false (.folder [] jobs) .initial ran

-- The pinned length splitter never forks a one-job producer.
example : replayNativeRayonRun (E := Nat) [0] [([], .split 1#usize)] = none := by
  rfl

-- A local error stops this folder before it can consume its second job.
example : replayNativeRayonRun [0, 1]
    [([], .callback 0 (.Err 7)), ([], .callback 1 (.Ok ()))] = none := by
  rfl

-- A callback cannot be attributed to the next job if it names a different job.
example : replayNativeRayonRun [0, 1] [([], .callback 1 (.Err 7))] = none := by
  rfl

private def failedItem {J E : Type} (d : RayonDrive J E) : Prop := ∃ e, Flow.Break e ∈ d.reduction.items

private theorem step_history {J E : Type} {a b : RayonDrive J E} {flag next : Bool}
    (step : RayonStep flag a next b) :
    b.assigned = a.assigned ∧ (∀ x ∈ a.reduction.items, x ∈ b.reduction.items) ∧
      (next = true → flag = true ∨ failedItem b) := by
  induction step with
  | split left right flag =>
    simp [RayonDrive.assigned,RayonDrive.reduction,RayonReduction.items]
    exact fun h => Or.inl h
  | consume done job rest item flag control ran =>
    refine ⟨by simp [RayonDrive.assigned,List.append_assoc],?_,?_⟩
    · intro x hx
      simpa [RayonDrive.reduction,RayonReduction.items] using
        (show x ∈ done.map Prod.snd ++ [item] from List.mem_append_left _ hx)
    · cases control with
      | Continue => exact fun h => Or.inl h
      | Break e =>
        intro _
        right
        rw [folder_flow] at ran
        have bad : ¬ ∀ x ∈ done.map Prod.snd ++ [item], x = .Continue () := by
          intro all
          rw [(summarize_success _).mpr all] at ran
          cases ran
        push Not at bad
        obtain ⟨x,member,hx⟩ := bad
        cases x with
        | Continue => exact False.elim (hx rfl)
        | Break e => exact ⟨e,by simpa [RayonDrive.reduction,RayonReduction.items] using member⟩
  | left sibling step ih =>
    obtain ⟨assigned,keep,store⟩ := ih
    refine ⟨by simp [RayonDrive.assigned,assigned],?_,?_⟩
    · exact fun x hx => (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (keep x h))
          (List.mem_append_right _)
    · intro h
      exact (store h).imp_right (fun ⟨e,mem⟩ => ⟨e,List.mem_append_left _ mem⟩)
  | right sibling step ih =>
    obtain ⟨assigned,keep,store⟩ := ih
    refine ⟨by simp [RayonDrive.assigned,assigned],?_,?_⟩
    · exact fun x hx => (List.mem_append.mp hx).elim (List.mem_append_left _)
          (fun h => List.mem_append_right _ (keep x h))
    · intro h
      exact (store h).imp_right (fun ⟨e,mem⟩ => ⟨e,List.mem_append_right _ mem⟩)

private theorem run_history {J E : Type} {jobs : List J} {flag : Bool} {d : RayonDrive J E}
    (run : RayonRun jobs flag d) : d.assigned = jobs ∧ (flag = true → failedItem d) := by
  induction run with
  | initial => simp [RayonDrive.assigned]
  | advance prior step ih =>
    obtain ⟨assigned,keep,store⟩ := step_history step
    refine ⟨assigned.trans ih.1,fun h => (store h).elim (fun old => ?_) id⟩
    obtain ⟨e,mem⟩ := ih.2 old
    exact ⟨e,keep _ mem⟩

private theorem step_no_failure_without_cancel {J E : Type} {before after : RayonDrive J E}
    {flag next : Bool} (step : RayonStep flag before next after) (clear : next = false) :
    flag = false ∧ ((∀ x ∈ before.reduction.items, x = .Continue ()) →
      ∀ x ∈ after.reduction.items, x = .Continue ()) := by
  induction step with
  | split left right flag => exact ⟨clear, by simp [RayonDrive.reduction, RayonReduction.items]⟩
  | consume done job rest item flag control ran =>
    cases control with
    | Break error => contradiction
    | Continue success =>
      cases success
      rw [folder_flow, Result.ok.injEq] at ran
      refine ⟨clear, fun _ => ?_⟩
      simpa [RayonDrive.reduction, RayonReduction.items] using
        (summarize_success (done.map Prod.snd ++ [item])).mp ran
  | left sibling step ih =>
    obtain ⟨clear, keep⟩ := ih clear
    refine ⟨clear, ?_⟩
    intro accepted x member
    change x ∈ _ ++ _ at member
    rcases List.mem_append.mp member with member | member
    · exact keep (fun y hy => accepted y (List.mem_append_left _ hy)) x member
    · exact accepted x (List.mem_append_right _ member)
  | right sibling step ih =>
    obtain ⟨clear, keep⟩ := ih clear
    refine ⟨clear, ?_⟩
    intro accepted x member
    change x ∈ _ ++ _ at member
    rcases List.mem_append.mp member with member | member
    · exact accepted x (List.mem_append_left _ member)
    · exact keep (fun y hy => accepted y (List.mem_append_right _ hy)) x member

/-- A modeled execution with a clear shared flag has no failed callbacks. -/
theorem rayon_run_no_failure_without_cancel {J E : Type} {jobs : List J}
    {flag : Bool} {drive : RayonDrive J E} (run : RayonRun jobs flag drive) (clear : flag = false) :
    ∀ x ∈ drive.reduction.items, x = .Continue () := by
  induction run with
  | initial => simp [RayonDrive.reduction, RayonReduction.items]
  | advance prior step ih =>
    obtain ⟨beforeClear, keep⟩ := step_no_failure_without_cancel step clear
    exact keep (ih beforeClear)

/-- A folder may finish with work outstanding only on a full check. A stale
false load permits further consumption, and a true load requires a set flag. -/
def RayonDrive.finished {J E : Type} (flag : Bool) : RayonDrive J E → Prop
  | .folder _ rest => rest = [] ∨ flag = true
  | .split a b => a.finished flag ∧ b.finished flag

/-- Replace producer slots with their jobs while retaining callback controls
and the original split tree. -/
def RayonDrive.mapJobs {J K E : Type} (jobAt : J → K) : RayonDrive J E → RayonDrive K E
  | .folder consumed rest => .folder (consumed.map (fun entry => (jobAt entry.1, entry.2))) (rest.map jobAt)
  | .split left right => .split (left.mapJobs jobAt) (right.mapJobs jobAt)

theorem RayonDrive.mapJobs_reduction {J K E : Type} (jobAt : J → K) (drive : RayonDrive J E) :
    (drive.mapJobs jobAt).reduction = drive.reduction := by
  induction drive with
  | folder => simp [mapJobs, reduction, List.map_map, Function.comp_def]
  | split left right ihLeft ihRight => simp [mapJobs, reduction, ihLeft, ihRight]

theorem RayonDrive.mapJobs_completed {J K E : Type} (jobAt : J → K) (drive : RayonDrive J E) :
    (drive.mapJobs jobAt).completed = drive.completed.map (fun entry => (jobAt entry.1, entry.2)) := by
  induction drive with
  | folder => rfl
  | split left right ihLeft ihRight => simp [mapJobs, completed, ihLeft, ihRight]

theorem RayonDrive.mapJobs_finished {J K E : Type} (jobAt : J → K) (flag : Bool) (drive : RayonDrive J E) :
    (drive.mapJobs jobAt).finished flag ↔ drive.finished flag := by
  induction drive with
  | folder => simp [mapJobs, finished]
  | split left right ihLeft ihRight => simp [mapJobs, finished, ihLeft, ihRight]

theorem RayonStep.mapJobs {J K E : Type} (jobAt : J → K)
    {flag next : Bool} {before after : RayonDrive J E}
    (step : RayonStep flag before next after) :
    RayonStep flag (before.mapJobs jobAt) next (after.mapJobs jobAt) := by
  induction step with
  | split left right flag =>
    simpa [RayonDrive.mapJobs] using (RayonStep.split (E := E) (left.map jobAt) (right.map jobAt) flag)
  | consume done job rest item flag control ran =>
    have mapped :
        ((done.map (fun entry => (jobAt entry.1, entry.2))).map Prod.snd ++ [item]).foldlM
          statement.rayon_control.consume (.Continue ()) = ok control := by
      simpa [List.map_map, Function.comp_def] using ran
    cases control <;> simpa [RayonDrive.mapJobs] using
      (RayonStep.consume _ (jobAt job) (rest.map jobAt) item flag _ mapped)
  | left sibling step ih => exact .left (sibling.mapJobs jobAt) ih
  | right sibling step ih => exact .right (sibling.mapJobs jobAt) ih

theorem RayonRun.mapJobs {J K E : Type} (jobAt : J → K)
    {jobs : List J} {flag : Bool} {drive : RayonDrive J E} (run : RayonRun jobs flag drive) :
    RayonRun (jobs.map jobAt) flag (drive.mapJobs jobAt) := by
  induction run with
  | initial => exact .initial
  | advance prior step ih => exact .advance ih (step.mapJobs jobAt)

/-- A returned folder either exhausted its inputs or recorded a full check.
The shared value is the value observed by that folder, which may be stale. -/
def RayonDrive.folderStops {J E : Type} (flag : Bool) : RayonDrive J E → Prop
  | .folder consumed rest => rest = [] ∨ ∃ control observed,
      (consumed.map Prod.snd).foldlM consume (.Continue ()) = ok control ∧
      (observed = true → flag = true) ∧
      statement.rayon_control.folder_full control observed = ok true
  | .split left right => left.folderStops flag ∧ right.folderStops flag

/-- A folder that stops on another worker's cancellation records the
observed flag. Exhaustion and a local error need no load observation. -/
inductive RayonStopTrace where
  | folder (observed : Option Bool)
  | split (left right : RayonStopTrace)

def checkRayonFolderStops {J E : Type} (flag : Bool) :
    RayonDrive J E → RayonStopTrace → Bool
  | .folder consumed rest, .folder observed =>
    let loaded := observed.getD false
    (!loaded || flag) &&
      (rest.isEmpty ||
        match (consumed.map Prod.snd).foldlM consume (.Continue ()) with
        | ok control =>
          match statement.rayon_control.folder_full control loaded with
          | ok stopped => stopped
          | _ => false
        | _ => false)
  | .split left right, .split leftTrace rightTrace =>
    checkRayonFolderStops flag left leftTrace && checkRayonFolderStops flag right rightTrace
  | _, _ => false

theorem checkRayonFolderStops_sound {J E : Type} (flag : Bool) (drive : RayonDrive J E)
    (trace : RayonStopTrace) (checked : checkRayonFolderStops flag drive trace = true) :
    drive.folderStops flag := by
  induction drive generalizing trace with
  | folder consumed rest =>
    cases trace with
    | split left right => cases checked
    | folder observed =>
      cases rest with
      | nil => exact Or.inl rfl
      | cons next rest =>
        let loaded := observed.getD false
        cases folded : (consumed.map Prod.snd).foldlM consume (.Continue ()) with
        | fail error => simp [checkRayonFolderStops, folded] at checked
        | div => simp [checkRayonFolderStops, folded] at checked
        | ok control =>
          simp only [checkRayonFolderStops, List.isEmpty_cons, Bool.false_or, folded] at checked
          change ((!loaded || flag) &&
            (match statement.rayon_control.folder_full control loaded with
            | ok stopped => stopped
            | _ => false)) = true at checked
          cases stopped : statement.rayon_control.folder_full control loaded with
          | fail error => simp [stopped] at checked
          | div => simp [stopped] at checked
          | ok full =>
            simp only [stopped, Bool.and_eq_true] at checked
            refine Or.inr ⟨control, loaded, folded, ?_, checked.2 ▸ stopped⟩
            intro seen
            simpa [seen] using checked.1
  | split left right leftDone rightDone =>
    cases trace with
    | folder observed => cases checked
    | split leftTrace rightTrace =>
      simp only [checkRayonFolderStops, Bool.and_eq_true] at checked
      exact ⟨leftDone leftTrace checked.1, rightDone rightTrace checked.2⟩

/-- A folder execution with valid exit observations can be serialized
into a stop trace accepted by the native replay checker. -/
theorem checkRayonFolderStops_complete {J E : Type} (flag : Bool) (drive : RayonDrive J E)
    (stops : drive.folderStops flag) :
    ∃ trace, checkRayonFolderStops flag drive trace = true := by
  induction drive with
  | folder consumed rest =>
    rcases stops with exhausted | ⟨control, observed, folded, visible, stopped⟩
    · subst rest
      exact ⟨.folder none, rfl⟩
    · refine ⟨.folder (some observed), ?_⟩
      have allowed : (!observed || flag) = true := by
        cases observed with
        | false => rfl
        | true => simpa using visible rfl
      simp [checkRayonFolderStops, allowed, folded, stopped]
  | split left right leftIH rightIH =>
    obtain ⟨leftTrace, leftChecked⟩ := leftIH stops.1
    obtain ⟨rightTrace, rightChecked⟩ := rightIH stops.2
    exact ⟨.split leftTrace rightTrace, by simp [checkRayonFolderStops, leftChecked, rightChecked]⟩

/-- A folder exit is recorded in the same timeline as forks and worker
returns. A local error or exhaustion can exit without a flag observation. -/
inductive NativeRayonObservation (J E : Type) where
  | step (event : NativeRayonEvent J E)
  | exit (observed : Option Bool)

/-- A local folder's events retain the producer order and the callback error.
A flag observation appears only when a successful callback stops the folder. -/
inductive RayonFolderExecution {J E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool) :
    List J → Std.Usize → F → O → Flow E → List (NativeRayonObservation J E) → Prop
  | exhausted index callback observer :
      RayonFolderExecution call load [] index callback observer (.Continue ()) [.exit none]
  | rejected job rest index callback observer updated error
      (returned : call.call_mut callback index = ok (.Err error, updated)) :
      RayonFolderExecution call load (job :: rest) index callback observer (.Break error)
        [.step (.callback job (.Err error)), .exit none]
  | cancelled job rest index callback observer updated observed
      (returned : call.call_mut callback index = ok (.Ok (), updated))
      (stopped : load.call_mut observer index = ok (true, observed)) :
      RayonFolderExecution call load (job :: rest) index callback observer (.Continue ())
        [.step (.callback job (.Ok ())), .exit (some true)]
  | continued job rest index next callback observer updated observed flow events
      (returned : call.call_mut callback index = ok (.Ok (), updated))
      (running : load.call_mut observer index = ok (false, observed))
      (advanced : index + 1#usize = ok next)
      (tail : RayonFolderExecution call load rest next updated observed flow events) :
      RayonFolderExecution call load (job :: rest) index callback observer flow
        (.step (.callback job (.Ok ())) :: events)

/-- Each returning folder produces a trace of exactly its callbacks and exit. -/
theorem rayon_folder_execution_of_return {J E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (jobs : List J) (index : Std.Usize) (callback : F) (observer : O) (flow : Flow E)
    (returned : runRayonFolder call load jobs.length index callback observer = ok flow) :
    ∃ events, RayonFolderExecution call load jobs index callback observer flow events := by
  induction jobs generalizing index callback observer with
  | nil =>
    change ok (.Continue ()) = ok flow at returned
    cases returned
    exact ⟨_, .exhausted ..⟩
  | cons job rest ih =>
    simp only [List.length_cons, runRayonFolder] at returned
    cases called : call.call_mut callback index with
    | fail error => simp [called] at returned
    | div => simp [called] at returned
    | ok pair =>
      obtain ⟨result, updated⟩ := pair
      cases result with
      | Err error =>
        simp only [called, bind_tc_ok, Result.ok.injEq] at returned
        subst flow
        exact ⟨_, .rejected _ _ _ _ _ _ _ called⟩
      | Ok success =>
        cases success
        cases loaded : load.call_mut observer index with
        | fail error => simp [called, loaded] at returned
        | div => simp [called, loaded] at returned
        | ok pair =>
          obtain ⟨full, observed⟩ := pair
          cases full with
          | true =>
            simp only [called, loaded, bind_tc_ok, ite_true, Result.ok.injEq] at returned
            subst flow
            exact ⟨_, .cancelled _ _ _ _ _ _ _ called loaded⟩
          | false =>
            cases advanced : index + 1#usize with
            | fail error => simp [called, loaded, advanced] at returned
            | div => simp [called, loaded, advanced] at returned
            | ok next =>
              simp only [called, loaded, bind_tc_ok, Bool.false_eq_true, ite_false, advanced] at returned
              obtain ⟨events, tail⟩ := ih next updated observed returned
              exact ⟨_, .continued _ _ _ _ _ _ _ _ _ events called loaded advanced tail⟩

/-- Associate the extracted loop with its producer segment once the
indexed range and the segment have the same length. -/
theorem rayon_extracted_folder_execution {J E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (jobs : List J) (count : Std.Usize) (callback : F) (observer : O) (flow : Flow E)
    (length : count.val = jobs.length)
    (returned : folder_consume call load callback observer count = ok flow) :
    ∃ events, RayonFolderExecution call load jobs 0#usize callback observer flow events := by
  rw [rayon_folder_consume_exact, length] at returned
  exact rayon_folder_execution_of_return call load jobs 0#usize callback observer flow returned

/-- A bridge that enters a fold after its clear read exposes the
sequential folder execution over the complete producer segment. -/
theorem rayon_bridge_fold_execution {J E F O : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (jobs : List J) (count minimum budget threads : Std.Usize) (observed migrated : Bool)
    (callback : F) (observer : O) (flow : Flow E)
    (length : count.val = jobs.length)
    (folded : bridge_choice observed minimum budget count migrated threads = ok .Fold)
    (returned : folder_consume call load callback observer count = ok flow) :
    observed = false ∧ splitter_step minimum budget count migrated threads = ok (false, budget) ∧
      ∃ events, RayonFolderExecution call load jobs 0#usize callback observer flow events := by
  obtain ⟨choice, ran, related⟩ := rayon_bridge_choice_exact observed minimum budget count migrated threads
  rw [folded] at ran
  cases ran
  exact ⟨related.1, related.2, rayon_extracted_folder_execution
    call load jobs count callback observer flow length returned⟩

private def RayonDrive.exitsRecorded {J E : Type} (flag : Bool) (exits : List (List Bool)) :
    RayonDrive J E → List Bool → Bool
  | .folder _ rest, path => exits.contains path && (rest.isEmpty || flag)
  | .split left right, path =>
    left.exitsRecorded flag exits (path ++ [false]) && right.exitsRecorded flag exits (path ++ [true])

private theorem RayonDrive.finished_of_exitsRecorded {J E : Type} (flag : Bool)
    (exits : List (List Bool)) (drive : RayonDrive J E) (path : List Bool)
    (checked : drive.exitsRecorded flag exits path = true) : drive.finished flag := by
  induction drive generalizing path with
  | folder consumed rest =>
    simp only [RayonDrive.exitsRecorded, Bool.and_eq_true] at checked
    simpa [RayonDrive.finished] using checked.2
  | split left right leftIH rightIH =>
    simp only [RayonDrive.exitsRecorded, Bool.and_eq_true] at checked
    exact ⟨leftIH (path ++ [false]) checked.1, rightIH (path ++ [true]) checked.2⟩

private def replayNativeRayonObservation {J E : Type} [DecidableEq J]
    (state : Bool × RayonDrive J E × List (List Bool))
    (entry : List Bool × NativeRayonObservation J E) :
    Option (Bool × RayonDrive J E × List (List Bool)) := do
  let (flag, drive, exits) := state
  let (path, event) := entry
  if exits.contains path then none else
    match event with
    | .step step => do
      let (next, after) ← replayNativeRayonStep step path flag drive
      some (next, after, exits)
    | .exit observed => do
      let folder@(.folder _ _) ← drive.atPath path | none
      if checkRayonFolderStops flag folder (.folder observed) then
        some (flag, drive, path :: exits)
      else none

/-- An entry load that observes cancellation returns the untouched
folder. The skipped jobs are retained for the replay's coverage check. -/
theorem rayon_bridge_cancelled_folder_replays {J E : Type} [DecidableEq J]
    (jobs : List J) (minimum budget len threads : Std.Usize) (migrated : Bool) :
    bridge_choice true minimum budget len migrated threads = ok .Cancelled ∧
      replayNativeRayonObservation (E := E) (true, .folder [] jobs, []) ([], .exit (some true)) =
        some (true, .folder [] jobs, [[]]) := by
  refine ⟨rfl, ?_⟩
  simp [replayNativeRayonObservation, RayonDrive.atPath, checkRayonFolderStops, folder_full]

/-- Lift one local observation to a live path in the joined drive.
Only an exit adds a path to the set of completed folders. -/
private theorem replayNativeRayonObservation_atPath {J E : Type} [DecidableEq J]
    (event : NativeRayonObservation J E) (path : List Bool) (flag next : Bool)
    (before localBefore localAfter : RayonDrive J E) (exits localExits : List (List Bool))
    (located : before.atPath path = some localBefore)
    (fresh : path ∉ exits)
    (step : replayNativeRayonObservation (flag, localBefore, []) ([], event) =
      some (next, localAfter, localExits)) :
    ∃ after, replayNativeRayonObservation (flag, before, exits) (path, event) =
        some (next, after, if localExits.isEmpty then exits else path :: exits) ∧
      after.atPath path = some localAfter := by
  cases event with
  | step event =>
    cases advanced : replayNativeRayonStep event [] flag localBefore with
    | none => simp [replayNativeRayonObservation, advanced] at step
    | some pair =>
      obtain ⟨seen, drive⟩ := pair
      have same : seen = next ∧ drive = localAfter ∧ [] = localExits := by
        simpa [replayNativeRayonObservation, advanced] using step
      obtain ⟨rfl, rfl, rfl⟩ := same
      obtain ⟨after, replayed, localAt⟩ :=
        replayNativeRayonStep_atPath event path flag seen before localBefore drive located advanced
      exact ⟨after, by simp [replayNativeRayonObservation, fresh, replayed], localAt⟩
  | exit load =>
    cases localBefore with
    | split left right => simp [replayNativeRayonObservation, RayonDrive.atPath] at step
    | folder taken rest =>
      cases checked : checkRayonFolderStops flag (.folder taken rest) (.folder load) with
      | false => simp [replayNativeRayonObservation, RayonDrive.atPath, checked] at step
      | true =>
        have same : flag = next ∧ RayonDrive.folder taken rest = localAfter ∧ [[]] = localExits := by
          simpa [replayNativeRayonObservation, RayonDrive.atPath, checked] using step
        obtain ⟨rfl, rfl, rfl⟩ := same
        exact ⟨before, by simp [replayNativeRayonObservation, fresh, located, checked], located⟩

/-- Paths in different branches can be advanced independently of each
other's folder state. Their observations still share the cancellation flag. -/
def rayonPathsDisjoint : List Bool → List Bool → Prop
  | a :: as, b :: bs => a ≠ b ∨ rayonPathsDisjoint as bs
  | _, _ => False

private theorem replayRayonStep_preserves_disjoint {J E : Type}
    (event : RayonEvent E) (path other : List Bool)
    (separate : rayonPathsDisjoint path other) (flag next : Bool) (before after : RayonDrive J E)
    (ran : replayRayonStep event path flag before = some (next, after)) :
    after.atPath other = before.atPath other := by
  induction path generalizing other flag next before after with
  | nil => simp [rayonPathsDisjoint] at separate
  | cons direction path ih =>
    cases other with
    | nil => simp [rayonPathsDisjoint] at separate
    | cons side other =>
      cases before with
      | folder consumed rest => cases direction <;> cases ran
      | split left right =>
        cases direction with
        | false =>
          cases changed : replayRayonStep event path flag left with
          | none => simp [replayRayonStep, changed] at ran
          | some pair =>
            obtain ⟨seen, drive⟩ := pair
            have equal : (seen, RayonDrive.split drive right) = (next, after) := by
              simpa [replayRayonStep, changed] using ran
            cases equal
            cases side with
            | true => rfl
            | false =>
              have disjoint : rayonPathsDisjoint path other := by
                simpa [rayonPathsDisjoint] using separate
              exact ih other disjoint flag next left drive changed
        | true =>
          cases changed : replayRayonStep event path flag right with
          | none => simp [replayRayonStep, changed] at ran
          | some pair =>
            obtain ⟨seen, drive⟩ := pair
            have equal : (seen, RayonDrive.split left drive) = (next, after) := by
              simpa [replayRayonStep, changed] using ran
            cases equal
            cases side with
            | false => rfl
            | true =>
              have disjoint : rayonPathsDisjoint path other := by
                simpa [rayonPathsDisjoint] using separate
              exact ih other disjoint flag next right drive changed

/-- A native callback, fork, or exit changes no folder in a disjoint branch. -/
theorem replayNativeRayonObservation_preserves_disjoint {J E : Type} [DecidableEq J]
    (event : NativeRayonObservation J E) (path other : List Bool)
    (separate : rayonPathsDisjoint path other) (flag next : Bool) (before after : RayonDrive J E)
    (exits returned : List (List Bool))
    (ran : replayNativeRayonObservation (flag, before, exits) (path, event) =
      some (next, after, returned)) :
    after.atPath other = before.atPath other := by
  unfold replayNativeRayonObservation at ran
  dsimp only at ran
  split at ran
  · contradiction
  next fresh =>
    cases event with
    | step event =>
      cases translated : nativeRayonEvent before path event with
      | none => simp [replayNativeRayonStep, translated] at ran
      | some projected =>
        cases advanced : replayRayonStep projected path flag before with
        | none => simp [replayNativeRayonStep, translated, advanced] at ran
        | some pair =>
          obtain ⟨seen, drive⟩ := pair
          have same : (seen, drive, exits) = (next, after, returned) := by
            simpa [replayNativeRayonStep, translated, advanced] using ran
          cases same
          exact replayRayonStep_preserves_disjoint projected path other separate flag next before after advanced
    | exit load =>
      cases located : before.atPath path with
      | none => simp [located] at ran
      | some drive =>
        cases drive with
        | split left right => simp [located] at ran
        | folder taken rest =>
          simp only [located] at ran
          change (if checkRayonFolderStops flag (.folder taken rest) (.folder load) then
            some (flag, before, path :: exits) else none) = some (next, after, returned) at ran
          split at ran
          · cases ran
            rfl
          · contradiction

private theorem RayonDrive.eq_of_disjoint_paths {J E : Type}
    (path : List Bool) (left right subtree : RayonDrive J E)
    (leftAt : left.atPath path = some subtree) (rightAt : right.atPath path = some subtree)
    (siblings : ∀ other, rayonPathsDisjoint path other → left.atPath other = right.atPath other) :
    left = right := by
  induction path generalizing left right with
  | nil =>
    simp only [RayonDrive.atPath, Option.some.injEq] at leftAt rightAt
    exact leftAt.trans rightAt.symm
  | cons side tail ih =>
    cases left with
    | folder taken rest => cases side <;> cases leftAt
    | split l₁ l₂ =>
      cases right with
      | folder taken rest => cases side <;> cases rightAt
      | split r₁ r₂ =>
        cases side with
        | false =>
          have sameSibling : l₂ = r₂ := by
            have same := siblings [true] (Or.inl (by decide))
            exact Option.some.inj same
          have sameChild : l₁ = r₁ :=
            ih l₁ r₁ leftAt rightAt (fun other separate => siblings (false :: other) (Or.inr separate))
          rw [sameChild, sameSibling]
        | true =>
          have sameSibling : l₁ = r₁ := by
            have same := siblings [false] (Or.inl (by decide))
            exact Option.some.inj same
          have sameChild : l₂ = r₂ :=
            ih l₂ r₂ leftAt rightAt (fun other separate => siblings (true :: other) (Or.inr separate))
          rw [sameChild, sameSibling]

/-- Reconstruct a joined observation from the event at its local path and
the unchanged siblings, using the flag visible at the time of the event. -/
theorem replayNativeRayonObservation_of_local {J E : Type} [DecidableEq J]
    (event : NativeRayonObservation J E) (path : List Bool) (flag next : Bool)
    (before after localBefore localAfter : RayonDrive J E) (exits localExits : List (List Bool))
    (located : before.atPath path = some localBefore) (updated : after.atPath path = some localAfter)
    (fresh : path ∉ exits)
    (step : replayNativeRayonObservation (flag, localBefore, []) ([], event) =
      some (next, localAfter, localExits))
    (siblings : ∀ other, rayonPathsDisjoint path other → after.atPath other = before.atPath other) :
    replayNativeRayonObservation (flag, before, exits) (path, event) =
      some (next, after, if localExits.isEmpty then exits else path :: exits) := by
  obtain ⟨joined, replayed, atPath⟩ :=
    replayNativeRayonObservation_atPath event path flag next before localBefore localAfter exits localExits
      located fresh step
  have same : joined = after := RayonDrive.eq_of_disjoint_paths path joined after localAfter atPath updated
    (fun other disjoint => (replayNativeRayonObservation_preserves_disjoint event path other disjoint
      flag next before joined exits _ replayed).trans (siblings other disjoint).symm)
  simpa only [same] using replayed

/-- Check each exit against the flag at that point in the execution, and
require all folders to return before yielding the final drive. -/
def replayNativeRayonTimeline {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonObservation J E)) : Option (Bool × RayonDrive J E) := do
  let (flag, drive, exits) ← events.foldlM replayNativeRayonObservation (false, .folder [] jobs, [])
  if drive.exitsRecorded flag exits [] then some (flag, drive) else none

/-- Each observation comes from a local producer segment, with sibling
segments retained. The same cancellation flag is threaded between events. -/
inductive RayonLocalTimeline (J E : Type) [DecidableEq J] :
    (Bool × RayonDrive J E × List (List Bool)) →
    List (List Bool × NativeRayonObservation J E) →
    (Bool × RayonDrive J E × List (List Bool)) → Prop
  | done state : RayonLocalTimeline J E state [] state
  | step (event : NativeRayonObservation J E) (path : List Bool) (flag next : Bool)
      (before after localBefore localAfter : RayonDrive J E) (exits localExits : List (List Bool))
      (events : List (List Bool × NativeRayonObservation J E))
      (final : Bool × RayonDrive J E × List (List Bool))
      (located : before.atPath path = some localBefore) (updated : after.atPath path = some localAfter)
      (fresh : path ∉ exits)
      (observed : replayNativeRayonObservation (flag, localBefore, []) ([], event) =
        some (next, localAfter, localExits))
      (siblings : ∀ other, rayonPathsDisjoint path other → after.atPath other = before.atPath other)
      (later : RayonLocalTimeline J E (next, after, if localExits.isEmpty then exits else path :: exits)
        events final) :
      RayonLocalTimeline J E (flag, before, exits) ((path, event) :: events) final

/-- A complete interleaving of valid local observations is accepted by
the timeline replay and leaves the same joined reduction. -/
theorem replayNativeRayonTimeline_of_local {J E : Type} [DecidableEq J]
    (jobs : List J) (events : List (List Bool × NativeRayonObservation J E))
    (flag : Bool) (drive : RayonDrive J E) (exits : List (List Bool))
    (timeline : RayonLocalTimeline J E (false, .folder [] jobs, []) events (flag, drive, exits))
    (completed : drive.exitsRecorded flag exits [] = true) :
    replayNativeRayonTimeline jobs events = some (flag, drive) := by
  have replay {initial events final}
      (trace : RayonLocalTimeline J E initial events final) :
      events.foldlM replayNativeRayonObservation initial = some final := by
    induction trace with
    | done state => rfl
    | step event path flag next before after localBefore localAfter exits localExits events final
        located updated fresh observed siblings later ih =>
      have head := replayNativeRayonObservation_of_local event path flag next before after
        localBefore localAfter exits localExits located updated fresh observed siblings
      rw [List.foldlM_cons, head]
      exact ih
  rw [replayNativeRayonTimeline, replay timeline]
  change (if drive.exitsRecorded flag exits [] then some (flag, drive) else none) = some (flag, drive)
  simp only [completed, ite_true]

/-- A failed callback returns its error before the folder publishes the
shared cancellation store. Other folders may advance between these events. -/
inductive RayonPublicationEvent (J E : Type) where
  | observe (event : NativeRayonObservation J E)
  | returnedError (job : J) (error : E)
  | publishError (before : Option Bool := none)
  | loadCancel (observed : Bool)

private structure RayonPublicationState (J E : Type) where
  live : List (List Bool)
  awaitingLoad : List (List Bool)
  pending : List (List Bool × (J × E))
  stopping : List (List Bool × Option Bool)
  published : Bool
  reversed : List (List Bool × NativeRayonObservation J E)

private def expandRayonPublicationStep {J E : Type} (requireLoads : Bool) (state : RayonPublicationState J E)
    (entry : List Bool × RayonPublicationEvent J E) : Option (RayonPublicationState J E) := do
  let (path, event) := entry
  let isLoad := match event with | .loadCancel _ => true | _ => false
  if !state.live.contains path || (requireLoads && state.awaitingLoad.contains path != isLoad) then none else
    let waiting := state.pending.find? (fun pair => pair.1 == path)
    if let some (_, required) := state.stopping.find? (fun pair => pair.1 == path) then
      match event with
      | .observe (.exit observed) =>
        if observed != required then none else
          some { state with
            live := state.live.filter (· != path)
            stopping := state.stopping.filter (fun pair => pair.1 != path)
            reversed := (path, .exit observed) :: state.reversed }
      | _ => none
    else
      match event with
      | .observe (.step (.callback _ (.Err _))) => none
      | .observe event =>
        let exitWithFlag := match event with | .exit (some _) => true | _ => false
        if waiting.isSome || (requireLoads && exitWithFlag) then none else
          let remaining := state.live.filter (· != path)
          let live := match event with
            | .step (.split _) => (path ++ [false]) :: (path ++ [true]) :: remaining
            | .exit _ => remaining
            | .step (.callback ..) => state.live
          let awaitingLoad := if requireLoads then
            match event with
            | .step (.split _) => (path ++ [false]) :: (path ++ [true]) :: state.awaitingLoad
            | .step (.callback ..) => path :: state.awaitingLoad
            | .exit _ => state.awaitingLoad
          else state.awaitingLoad
          some { state with live, awaitingLoad, reversed := (path, event) :: state.reversed }
      | .returnedError job error =>
        if waiting.isSome then none else
          some { state with pending := (path, (job, error)) :: state.pending }
      | .publishError before =>
        if before.any (· != state.published) then none else
        let some (_, job, error) := waiting | none
        some { state with
          pending := state.pending.filter (fun pair => pair.1 != path)
          stopping := (path, none) :: state.stopping
          published := true
          reversed := (path, .step (.callback job (.Err error))) :: state.reversed }
      | .loadCancel observed =>
        if waiting.isSome then none else
          let state := { state with awaitingLoad := state.awaitingLoad.filter (· != path) }
          if observed then
            if state.published then some { state with stopping := (path, some true) :: state.stopping } else none
          else some state

/-- Turn each pending error into a replay callback at publication.
An observed pre-store flag must match earlier publications. A recorded
true load forces an exit and requires an earlier publication. A false
load may be stale.
Complete logs must include the entry load and each post-success load. -/
def expandRayonPublications {J E : Type} (events : List (List Bool × RayonPublicationEvent J E))
    (requireLoads : Bool := false) :
    Option (List (List Bool × NativeRayonObservation J E)) := do
  let awaitingLoad := if requireLoads then [[]] else []
  let state ← events.foldlM (expandRayonPublicationStep requireLoads) ⟨[[]], awaitingLoad, [], [], false, []⟩
  if state.live.isEmpty && state.awaitingLoad.isEmpty && state.pending.isEmpty && state.stopping.isEmpty then
    some state.reversed.reverse
  else none

def replayRayonPublications {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × RayonPublicationEvent J E)) (requireLoads : Bool := false) :
    Option (Bool × RayonDrive J E) :=
  (expandRayonPublications events requireLoads).bind (replayNativeRayonTimeline jobs)

/-- Publication replay supplies the existing native timeline premise,
including the same completed drive and final cancellation flag. -/
theorem replayRayonPublications_refines {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × RayonPublicationEvent J E)) (flag : Bool) (drive : RayonDrive J E)
    {requireLoads : Bool} (returned : replayRayonPublications jobs events requireLoads = some (flag, drive)) :
    ∃ timeline, expandRayonPublications events requireLoads = some timeline ∧
      replayNativeRayonTimeline jobs timeline = some (flag, drive) := by
  cases expanded : expandRayonPublications events requireLoads with
  | none => simp [replayRayonPublications, expanded] at returned
  | some timeline =>
    exact ⟨timeline, rfl, by simpa [replayRayonPublications, expanded] using returned⟩

/-- The same independently checked local evidence can establish a replay
for the expanded sequence, with publication in the shared event order. -/
theorem replayRayonPublications_of_local {J E : Type} [DecidableEq J]
    (jobs : List J) (events : List (List Bool × RayonPublicationEvent J E))
    (timeline : List (List Bool × NativeRayonObservation J E)) (flag : Bool)
    (drive : RayonDrive J E) (exits : List (List Bool))
    {requireLoads : Bool} (expanded : expandRayonPublications events requireLoads = some timeline)
    (observed : RayonLocalTimeline J E (false, .folder [] jobs, []) timeline (flag, drive, exits))
    (completed : drive.exitsRecorded flag exits [] = true) :
    replayRayonPublications jobs events requireLoads = some (flag, drive) := by
  simp only [replayRayonPublications, expanded, Option.bind_some]
  exact replayNativeRayonTimeline_of_local jobs timeline flag drive exits observed completed

/-- A decision records the current worker count, migration bit, and the
splitter's returned flag and budget. The checker reconstructs the child
lengths from the branch's inherited state. -/
inductive RayonBridgeEvent (J E : Type) where
  | publication (event : RayonPublicationEvent J E)
  | decision (migrated : Bool) (threads : Std.Usize) (fork : Bool) (remaining : Std.Usize)

private inductive RayonBridgeBranch where
  | entry (len budget : Std.Usize)
  | deciding (len budget : Std.Usize)
  | forking (len left right budget : Std.Usize)
  | folding
  | cancelled

private def checkRayonBridgeEvent {J E : Type} (minimum : Std.Usize)
    (state : List (List Bool × RayonBridgeBranch) × List (List Bool × RayonPublicationEvent J E))
    (entry : List Bool × RayonBridgeEvent J E) :
    Option (List (List Bool × RayonBridgeBranch) × List (List Bool × RayonPublicationEvent J E)) := do
  let (branches, observed) := state
  let (path, event) := entry
  let some (_, branch) := branches.find? (fun entry => entry.1 == path) | none
  let others := branches.filter (fun entry => entry.1 != path)
  let record := fun event => (path, event) :: observed
  match branch, event with
  | .entry _ _, .publication (.loadCancel true) =>
    some ((path, .cancelled) :: others, record (.loadCancel true))
  | .entry len budget, .publication (.loadCancel false) =>
    some ((path, .deciding len budget) :: others, record (.loadCancel false))
  | .deciding len budget, .decision migrated threads fork remaining =>
    if path.isEmpty && migrated then none else
      match rayonClearBridgeChoice minimum budget len migrated threads with
      | ok (.Fork left right next) =>
        if fork && decide (remaining = next) then
          some ((path, .forking len left right next) :: others, observed)
        else none
      | ok .Fold =>
        if !fork && decide (remaining = budget) then some ((path, .folding) :: others, observed)
        else none
      | _ => none
  | .forking len left right budget, .publication (.observe (.step (.split recorded))) =>
    if recorded = len then
      some (((path ++ [false]), .entry left budget) :: ((path ++ [true]), .entry right budget) :: others,
        record (.observe (.step (.split recorded))))
    else none
  | .cancelled, .publication (.observe (.exit (some true))) =>
    some (others, record (.observe (.exit (some true))))
  | .folding, .publication (.observe (.exit flag)) => some (others, record (.observe (.exit flag)))
  | .folding, .publication (.observe (.step (.split _))) => none
  | .folding, .publication event => some (branches, record event)
  | _, _ => none

/-- Starting from the extracted constructor, check each branch decision
and copy the parent's updated budget and verified lengths into its children. -/
def checkRayonBridgeEvents {J E : Type}
    (minimum maximum len threads : Std.Usize) (events : List (List Bool × RayonBridgeEvent J E)) :
    Option (List (List Bool × RayonPublicationEvent J E)) := do
  let ok (bound, budget) := splitter_bounds minimum maximum len threads | none
  let (branches, reversed) ← events.foldlM (checkRayonBridgeEvent bound) ([([], .entry len budget)], [])
  if branches.isEmpty then some reversed.reverse else none

def replayRayonBridgeEvents {J E : Type} [DecidableEq J]
    (jobs : List J) (minimum maximum len threads : Std.Usize) (events : List (List Bool × RayonBridgeEvent J E)) :
    Option (Bool × RayonDrive J E) := do
  if len.val ≠ jobs.length then none else
    let observed ← checkRayonBridgeEvents minimum maximum len threads events
    replayRayonPublications jobs observed true

/-- For the borrowed slice producer (and a zip of borrowed slices),
the source minimum is one and its maximum covers the full input.
The same trace is therefore checked using the input length as maximum. -/
theorem replayRayonSliceBridgeEvents_eq {J E : Type} [DecidableEq J]
    (jobs : List J) (maximum len threads : Std.Usize)
    (events : List (List Bool × RayonBridgeEvent J E))
    (covers : len.val ≤ maximum.val) (workers : 0 < threads.val) :
    replayRayonBridgeEvents jobs 1#usize maximum len threads events =
      replayRayonBridgeEvents jobs 1#usize len len threads events := by
  obtain ⟨sourceBound, sourceInit, sourceVal⟩ :=
    rayon_splitter_large_maximum (minimum := 1#usize) covers workers
  obtain ⟨replayBound, replayInit, replayVal⟩ :=
    rayon_splitter_large_maximum (minimum := 1#usize) (maximum := len) (le_refl len.val) workers
  have same : sourceBound = replayBound := UScalar.eq_of_val_eq (sourceVal.trans replayVal.symm)
  simp only [replayRayonBridgeEvents, checkRayonBridgeEvents, sourceInit, replayInit, same]

/-- Bridge replay establishes the existing verifier premise with a
complete record of flag loads and cancellation publication. -/
theorem replayRayonBridgeEvents_refines {J E : Type} [DecidableEq J]
    (jobs : List J) (minimum maximum len threads : Std.Usize) (events : List (List Bool × RayonBridgeEvent J E))
    (flag : Bool) (drive : RayonDrive J E)
    (replayed : replayRayonBridgeEvents jobs minimum maximum len threads events = some (flag, drive)) :
    len.val = jobs.length ∧ ∃ observed timeline,
      checkRayonBridgeEvents minimum maximum len threads events = some observed ∧
      expandRayonPublications observed true = some timeline ∧
      replayNativeRayonTimeline jobs timeline = some (flag, drive) := by
  by_cases length : len.val = jobs.length
  · refine ⟨length, ?_⟩
    cases recorded : checkRayonBridgeEvents minimum maximum len threads events with
    | none => simp [replayRayonBridgeEvents, length, recorded] at replayed
    | some observed =>
      have checked : replayRayonPublications jobs observed true = some (flag, drive) := by
        simpa [replayRayonBridgeEvents, length, recorded] using replayed
      obtain ⟨timeline, expanded, ran⟩ := replayRayonPublications_refines jobs observed flag drive checked
      exact ⟨observed, timeline, rfl, expanded, ran⟩
  · simp [replayRayonBridgeEvents, length] at replayed

private theorem replay_folder_callback {J E : Type} [DecidableEq J]
    (flag : Bool) (taken : List (J × Flow E)) (job : J) (rest : List J)
    (result : core.result.Result Unit E) (flow : Flow E)
    (prior : (taken.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ()))
    (branched : result_branch result = ok flow) :
    replayNativeRayonObservation (flag, .folder taken (job :: rest), [])
      ([], .step (.callback job result)) =
      some ((match flow with | .Continue _ => flag | .Break _ => true),
        .folder (taken ++ [(job, flow)]) rest, []) := by
  cases flow <;> simp [replayNativeRayonObservation, replayNativeRayonStep, nativeRayonEvent,
    RayonDrive.atPath, prior, branched, replayRayonStep, List.foldlM_append, consume_flow, combineFlow]

/-- At the callback's publication point, the extracted store sets the
flag for a local error and otherwise preserves its current value. -/
theorem rayon_callback_publication {J E : Type} [DecidableEq J]
    (flag : Bool) (taken : List (J × Flow E)) (job : J) (rest : List J)
    (result : core.result.Result Unit E)
    (prior : (taken.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ())) :
    ∃ flow next, result_branch result = ok flow ∧
      publish_cancel flow flag = ok next ∧
      replayNativeRayonObservation (flag, .folder taken (job :: rest), [])
        ([], .step (.callback job result)) =
        some (next, .folder (taken ++ [(job, flow)]) rest, []) := by
  cases result with
  | Ok value =>
    cases value
    exact ⟨.Continue (), flag, rfl, rfl,
      replay_folder_callback flag taken job rest (.Ok ()) (.Continue ()) prior rfl⟩
  | Err error =>
    exact ⟨.Break error, true, rfl, rfl,
      replay_folder_callback flag taken job rest (.Err error) (.Break error) prior rfl⟩

/-- The extracted store and replay agree at any active folder path.
Publication changes the shared flag without recording a folder exit. -/
theorem rayon_callback_publication_at_path {J E : Type} [DecidableEq J]
    (flag : Bool) (before : RayonDrive J E) (path : List Bool) (exits : List (List Bool))
    (taken : List (J × Flow E)) (job : J) (rest : List J)
    (result : core.result.Result Unit E)
    (located : before.atPath path = some (.folder taken (job :: rest)))
    (fresh : path ∉ exits)
    (prior : (taken.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ())) :
    ∃ flow next after, result_branch result = ok flow ∧ publish_cancel flow flag = ok next ∧
      replayNativeRayonObservation (flag, before, exits) (path, .step (.callback job result)) =
        some (next, after, exits) ∧
      after.atPath path = some (.folder (taken ++ [(job, flow)]) rest) := by
  obtain ⟨flow, next, branched, published, recorded⟩ :=
    rayon_callback_publication flag taken job rest result prior
  obtain ⟨after, replayed, localAt⟩ := replayNativeRayonObservation_atPath (.step (.callback job result))
    path flag next before _ _ exits [] located fresh recorded
  exact ⟨flow, next, after, branched, published, replayed, localAt⟩

/-- A folder execution replays on its own segment if any observed
cancellation is already visible at the start of this replay. -/
private theorem rayon_folder_execution_replays {J E F O : Type} [DecidableEq J]
    {call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)}
    {load : core.ops.function.FnMut O Std.Usize Bool}
    {jobs : List J} {index : Std.Usize} {callback : F} {observer : O}
    {flow : Flow E} {events : List (NativeRayonObservation J E)}
    (execution : RayonFolderExecution call load jobs index callback observer flow events)
    (flag : Bool) (visible : NativeRayonObservation.exit (some true) ∈ events → flag = true) :
    ∃ next drive, (events.map (fun event => ([], event))).foldlM replayNativeRayonObservation
      (flag, .folder [] jobs, []) = some (next, drive, [[]]) ∧
      drive.exitsRecorded next [[]] [] = true ∧ drive.reduction.run = ok flow := by
  have replay {jobs index callback observer flow events}
      (trace : RayonFolderExecution call load jobs index callback observer flow events)
      (taken : List (J × Flow E))
      (prior : (taken.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ()))
      (visible : NativeRayonObservation.exit (some true) ∈ events → flag = true) :
      ∃ next drive, (events.map (fun event => ([], event))).foldlM replayNativeRayonObservation
        (flag, .folder taken jobs, []) = some (next, drive, [[]]) ∧
        drive.exitsRecorded next [[]] [] = true ∧ drive.reduction.run = ok flow := by
    induction trace generalizing taken with
    | exhausted index callback observer =>
      exact ⟨flag, .folder taken [], by simp [replayNativeRayonObservation, RayonDrive.atPath,
        checkRayonFolderStops], by simp [RayonDrive.exitsRecorded], prior⟩
    | rejected job rest index callback observer updated error returned =>
      let taken' := taken ++ [(job, Flow.Break error)]
      have advanced := replay_folder_callback flag taken job rest (.Err error) (.Break error) prior rfl
      have folded : (taken'.map Prod.snd).foldlM consume (.Continue ()) = ok (.Break error) := by
        simp [taken', List.foldlM_append, prior, consume_flow, combineFlow]
      refine ⟨true, .folder taken' rest, ?_, by simp [RayonDrive.exitsRecorded], folded⟩
      simp [List.foldlM_cons, advanced]
      change replayNativeRayonObservation (true, .folder taken' rest, []) ([], .exit none) =
        some (true, .folder taken' rest, [[]])
      simp [replayNativeRayonObservation, RayonDrive.atPath, checkRayonFolderStops,
        folded, statement.rayon_control.folder_full]
    | cancelled job rest index callback observer updated observed returned stopped =>
      have clear : flag = true := visible (by simp)
      let taken' := taken ++ [(job, Flow.Continue ())]
      have advanced := replay_folder_callback flag taken job rest (.Ok ()) (.Continue ()) prior rfl
      have folded : (taken'.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ()) := by
        simp [taken', List.foldlM_append, prior, consume_flow, combineFlow]
      refine ⟨flag, .folder taken' rest, ?_, by simp [RayonDrive.exitsRecorded, clear], folded⟩
      simp [List.foldlM_cons, advanced]
      change replayNativeRayonObservation (flag, .folder taken' rest, []) ([], .exit (some true)) =
        some (flag, .folder taken' rest, [[]])
      simp [replayNativeRayonObservation, RayonDrive.atPath, checkRayonFolderStops,
        folded, statement.rayon_control.folder_full, clear]
    | continued job rest index next callback observer updated observed flow events returned running advanced tail ih =>
      let taken' := taken ++ [(job, Flow.Continue ())]
      have step := replay_folder_callback flag taken job rest (.Ok ()) (.Continue ()) prior rfl
      have folded : (taken'.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ()) := by
        simp [taken', List.foldlM_append, prior, consume_flow, combineFlow]
      obtain ⟨final, drive, replayed, exited, reduced⟩ :=
        ih taken' folded (fun member => visible (List.mem_cons_of_mem _ member))
      refine ⟨final, drive, ?_, exited, reduced⟩
      simp only [List.map_cons, List.foldlM_cons, step]
      exact replayed
  exact replay execution [] rfl visible

/-- A returning unsplit folder can supply the replay premise directly.
Its flag reader may report true only when cancellation was already visible. -/
theorem rayon_extracted_unsplit_replay {J E F O : Type} [DecidableEq J]
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (load : core.ops.function.FnMut O Std.Usize Bool)
    (jobs : List J) (count : Std.Usize) (callback : F) (observer : O) (flow : Flow E)
    (length : count.val = jobs.length)
    (returned : folder_consume call load callback observer count = ok flow)
    (clear : ∀ state index updated, load.call_mut state index ≠ ok (true, updated)) :
    ∃ events flag drive, replayNativeRayonTimeline jobs events = some (flag, drive) ∧
      drive.reduction.run = ok flow := by
  obtain ⟨events, execution⟩ := rayon_extracted_folder_execution
    call load jobs count callback observer flow length returned
  have noCancel {jobs : List J} {index callback observer flow events}
      (trace : RayonFolderExecution call load jobs index callback observer flow events) :
      NativeRayonObservation.exit (some true) ∉ events := by
    induction trace with
    | exhausted => simp
    | rejected => simp
    | cancelled job rest index callback observer updated observed returned stopped =>
      exact (clear _ _ _ stopped).elim
    | continued job rest index next callback observer updated observed flow events returned running advanced tail ih =>
      simpa using ih
  obtain ⟨flag, drive, traced, exited, reduced⟩ :=
    rayon_folder_execution_replays execution false (fun observed => (noCancel execution observed).elim)
  refine ⟨events.map (fun event => ([], event)), flag, drive, ?_, reduced⟩
  rw [replayNativeRayonTimeline, traced]
  change (if drive.exitsRecorded flag [[]] [] then some (flag, drive) else none) = some (flag, drive)
  simp only [exited, ite_true]

private theorem replayNativeRayonObservation_run {J E : Type} [DecidableEq J]
    {jobs : List J} (flag next : Bool) (before after : RayonDrive J E)
    (exits returned : List (List Bool)) (path : List Bool) (event : NativeRayonObservation J E)
    (run : RayonRun jobs flag before)
    (observed : replayNativeRayonObservation (flag, before, exits) (path, event) =
      some (next, after, returned)) : RayonRun jobs next after := by
  unfold replayNativeRayonObservation at observed
  dsimp only at observed
  split at observed
  · contradiction
  next fresh =>
    cases event with
    | step step =>
      cases replayed : replayNativeRayonStep step path flag before with
      | none => simp [replayed] at observed
      | some state =>
        obtain ⟨newFlag, newDrive⟩ := state
        simp only [replayed] at observed
        change some (newFlag, newDrive, exits) = some (next, after, returned) at observed
        have equal : newFlag = next ∧ newDrive = after ∧ exits = returned := by
          simpa only [Option.some.injEq, Prod.mk.injEq] using observed
        obtain ⟨rfl, rfl, _⟩ := equal
        exact run.advance (replayNativeRayonStep_sound step path flag newFlag before newDrive replayed)
    | exit load =>
      cases located : before.atPath path with
      | none => simp [located] at observed
      | some node =>
        cases node with
        | split left right => simp [located] at observed
        | folder consumed rest =>
          simp only [located] at observed
          change (if checkRayonFolderStops flag (.folder consumed rest) (.folder load) then
            some (flag, before, path :: exits) else none) = some (next, after, returned) at observed
          split at observed
          · cases observed
            exact run
          · contradiction

/-- Timeline exit checks preserve the reduction, and each executed worker
or fork is a step of the indexed Rayon reduction. -/
theorem replayNativeRayonTimeline_run {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonObservation J E)) (flag : Bool) (drive : RayonDrive J E)
    (returned : replayNativeRayonTimeline jobs events = some (flag, drive)) :
    RayonRun jobs flag drive := by
  have loop (todo : List (List Bool × NativeRayonObservation J E)) (start : Bool)
      (before : RayonDrive J E) (exits : List (List Bool)) (finalExits : List (List Bool))
      (run : RayonRun jobs start before)
      (ran : todo.foldlM replayNativeRayonObservation (start, before, exits) =
        some (flag, drive, finalExits)) : RayonRun jobs flag drive := by
    induction todo generalizing start before exits with
    | nil =>
      change some (start, before, exits) = some (flag, drive, finalExits) at ran
      cases ran
      exact run
    | cons entry todo ih =>
      obtain ⟨path, event⟩ := entry
      simp only [List.foldlM_cons] at ran
      cases observed : replayNativeRayonObservation (start, before, exits) (path, event) with
      | none => rw [observed] at ran; contradiction
      | some state =>
        obtain ⟨next, after, recorded⟩ := state
        rw [observed] at ran
        exact ih next after recorded
          (replayNativeRayonObservation_run _ _ _ _ _ _ _ _ run observed) ran
  unfold replayNativeRayonTimeline at returned
  cases ran : events.foldlM replayNativeRayonObservation (false, .folder [] jobs, []) with
  | none => simp [ran] at returned
  | some state =>
    obtain ⟨next, after, exits⟩ := state
    rw [ran] at returned
    change (if after.exitsRecorded next exits [] then some (next, after) else none) =
      some (flag, drive) at returned
    split at returned
    · cases returned
      exact loop events false (.folder [] jobs) [] exits .initial ran
    · contradiction

/-- The checked timeline reconstructs an indexed run whose folders have
all exited with their assigned work exhausted or cancelled. -/
theorem replayNativeRayonTimeline_sound {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonObservation J E)) (flag : Bool) (drive : RayonDrive J E)
    (returned : replayNativeRayonTimeline jobs events = some (flag, drive)) :
    RayonRun jobs flag drive ∧ drive.finished flag := by
  refine ⟨replayNativeRayonTimeline_run jobs events flag drive returned, ?_⟩
  unfold replayNativeRayonTimeline at returned
  cases ran : events.foldlM replayNativeRayonObservation (false, .folder [] jobs, []) with
  | none => simp [ran] at returned
  | some state =>
    obtain ⟨next, after, exits⟩ := state
    rw [ran] at returned
    change (if after.exitsRecorded next exits [] then some (next, after) else none) =
      some (flag, drive) at returned
    split at returned
    next checked =>
      cases returned
      exact RayonDrive.finished_of_exitsRecorded flag exits drive [] checked
    next => contradiction

-- The right folder can skip its job after the left folder publishes a failure.
example : (replayNativeRayonTimeline (E := Nat) [0, 1]
    [([], .step (.split 2#usize)), ([false], .step (.callback 0 (.Err 7))),
     ([true], .exit (some true)), ([false], .exit none)]).map Prod.fst = some true := by
  decide

-- The same exit cannot report a true flag before a failure has published it.
example : (replayNativeRayonTimeline (E := Nat) [0, 1]
    [([], .step (.split 2#usize)), ([true], .exit (some true)),
     ([false], .step (.callback 0 (.Err 7))), ([false], .exit none)]).isNone = true := by
  decide

-- A local error ends the folder before its relaxed load, even with jobs left.
example : (replayNativeRayonTimeline (E := Nat) [0, 1]
    [([], .step (.callback 0 (.Err 7))), ([], .exit none)]).map Prod.fst = some true := by
  decide

-- A successful callback cannot stop early without observing cancellation.
example : (replayNativeRayonTimeline (E := Nat) [0, 1]
    [([], .step (.callback 0 (.Ok ()))), ([], .exit none)]).isNone = true := by
  decide

private theorem finished_of_folder_stops {J E : Type} (drive : RayonDrive J E) (flag : Bool)
    (stops : drive.folderStops flag)
    (accepted : flag = false → ∀ x ∈ drive.reduction.items, x = .Continue ()) :
    drive.finished flag := by
  induction drive with
  | folder consumed rest =>
    rcases stops with exhausted | ⟨control, observed, folded, observation, stopped⟩
    · exact Or.inl exhausted
    · right
      cases flag with
      | true => rfl
      | false =>
        have reduced := (rayon_reduction_success (.folder (consumed.map Prod.snd))).mpr (accepted rfl)
        have same : control = .Continue () := Result.ok.inj (folded.symm.trans reduced)
        subst control
        exact observation (Result.ok.inj stopped)
  | split left right leftDone rightDone =>
    refine ⟨leftDone stops.1 ?_, rightDone stops.2 ?_⟩
    · exact fun clear x member => accepted clear x (List.mem_append_left _ member)
    · exact fun clear x member => accepted clear x (List.mem_append_right _ member)

/-- A modeled run with an observed stop for every unfinished folder is
complete enough to replay the parent's verdict. -/
theorem rayon_run_finished_of_folder_stops {J E : Type} {jobs : List J}
    {flag : Bool} {drive : RayonDrive J E}
    (run : RayonRun jobs flag drive) (stops : drive.folderStops flag) :
    drive.finished flag :=
  finished_of_folder_stops drive flag stops (rayon_run_no_failure_without_cancel run)

/-- Replay native fork and callback observations and check all folder exits
before treating the reduction as complete. -/
def replayFinishedNativeRayonRun {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonEvent J E)) (stops : RayonStopTrace) :
    Option (Bool × RayonDrive J E) := do
  let (flag, drive) ← replayNativeRayonRun jobs events
  if checkRayonFolderStops flag drive stops then some (flag, drive) else none

theorem replayFinishedNativeRayonRun_sound {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonEvent J E)) (stops : RayonStopTrace)
    (flag : Bool) (drive : RayonDrive J E)
    (ran : replayFinishedNativeRayonRun jobs events stops = some (flag, drive)) :
    RayonRun jobs flag drive ∧ drive.finished flag := by
  cases recorded : replayNativeRayonRun jobs events with
  | none => simp [replayFinishedNativeRayonRun, recorded] at ran
  | some pair =>
    obtain ⟨seenFlag, seenDrive⟩ := pair
    simp only [replayFinishedNativeRayonRun, recorded] at ran
    change (if checkRayonFolderStops seenFlag seenDrive stops then some (seenFlag, seenDrive) else none) =
      some (flag, drive) at ran
    split at ran
    next exits =>
      cases ran
      have run := replayNativeRayonRun_sound jobs events _ _ recorded
      exact ⟨run, rayon_run_finished_of_folder_stops run (checkRayonFolderStops_sound _ _ stops exits)⟩
    next => contradiction

/-- After the fork and callback events replay, a native completion trace
exists exactly when every returned folder satisfies its exit condition. -/
theorem replayFinishedNativeRayonRun_iff_stops {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonEvent J E)) (flag : Bool) (drive : RayonDrive J E)
    (ran : replayNativeRayonRun jobs events = some (flag, drive)) :
    (∃ trace, replayFinishedNativeRayonRun jobs events trace = some (flag, drive)) ↔
      drive.folderStops flag := by
  have replay (trace : RayonStopTrace) :
      replayFinishedNativeRayonRun jobs events trace =
        (if checkRayonFolderStops flag drive trace then some (flag, drive) else none) := by
    simp [replayFinishedNativeRayonRun, ran]
  constructor
  · rintro ⟨trace, finished⟩
    rw [replay trace] at finished
    split at finished
    next checked => exact checkRayonFolderStops_sound flag drive trace checked
    next => contradiction
  · intro stops
    obtain ⟨trace, checked⟩ := checkRayonFolderStops_complete flag drive stops
    exact ⟨trace, by simp [replay trace, checked]⟩

private def RayonDrive.finishedCheck {J E : Type} (flag : Bool) : RayonDrive J E → Bool
  | .folder _ rest => rest.isEmpty || flag
  | .split left right => left.finishedCheck flag && right.finishedCheck flag

private theorem RayonDrive.finishedCheck_iff {J E : Type} (flag : Bool) (drive : RayonDrive J E) :
    drive.finishedCheck flag = true ↔ drive.finished flag := by
  induction drive with
  | folder taken rest => cases rest <;> simp [RayonDrive.finishedCheck, RayonDrive.finished]
  | split left right leftCheck rightCheck =>
    simp only [RayonDrive.finishedCheck, RayonDrive.finished, Bool.and_eq_true, leftCheck, rightCheck]

/-- Check the recorded schedule and require every remaining segment to
be accounted for by completion or a recorded cancellation. -/
def replayFinishedRayonRun {J E : Type} (jobs : List J) (events : List (List Bool × RayonEvent E)) :
    Option (Bool × RayonDrive J E) := do
  let (flag, drive) ← replayRayonRun jobs events
  if drive.finishedCheck flag then some (flag, drive) else none

/-- Every completed run in the scheduler model has a trace accepted by replay. -/
theorem replayFinishedRayonRun_complete {J E : Type}
    {jobs : List J} {flag : Bool} {drive : RayonDrive J E}
    (run : RayonRun jobs flag drive) (finished : drive.finished flag) :
    ∃ events, replayFinishedRayonRun jobs events = some (flag, drive) := by
  obtain ⟨events, recorded⟩ := replayRayonRun_complete run
  refine ⟨events, ?_⟩
  have checked := (RayonDrive.finishedCheck_iff flag drive).mpr finished
  simp [replayFinishedRayonRun, recorded, checked]

theorem replayFinishedRayonRun_sound {J E : Type} (jobs : List J) (events : List (List Bool × RayonEvent E))
    (flag : Bool) (drive : RayonDrive J E)
    (ran : replayFinishedRayonRun jobs events = some (flag, drive)) :
    RayonRun jobs flag drive ∧ drive.finished flag := by
  unfold replayFinishedRayonRun at ran
  cases recorded : replayRayonRun jobs events with
  | none => rw [recorded] at ran; contradiction
  | some pair =>
    obtain ⟨checkedFlag, checkedDrive⟩ := pair
    rw [recorded] at ran
    change (if checkedDrive.finishedCheck checkedFlag then some (checkedFlag, checkedDrive) else none) =
      some (flag, drive) at ran
    split at ran
    next finished =>
      cases ran
      exact ⟨replayRayonRun_sound jobs events _ _ recorded, (RayonDrive.finishedCheck_iff _ _).mp finished⟩
    next => contradiction

private theorem finished_false {J E : Type} (d : RayonDrive J E) (done : d.finished false) :
    d.assigned = d.completed.map Prod.fst := by
  induction d with
  | folder taken rest =>
    have empty : rest = [] := done.resolve_right (by decide)
    simp [RayonDrive.assigned,RayonDrive.completed,empty]
  | split a b ha hb => simp [RayonDrive.assigned,RayonDrive.completed,ha done.1,hb done.2]

theorem rayon_run_success {J E : Type} (jobs : List J) (flag : Bool) (d : RayonDrive J E)
    (run : RayonRun jobs flag d) (done : d.finished flag) (success : d.reduction.run = ok (.Continue ())) :
    d.completed = jobs.map (fun job => (job,Flow.Continue ())) := by
  obtain ⟨assigned,stored⟩ := run_history run
  have all := (rayon_reduction_success d.reduction).mp success
  cases flag with
  | true =>
    obtain ⟨e,h⟩ := stored rfl
    cases all _ h
  | false =>
    rw [← assigned,finished_false d done,List.map_map]
    rw [completed_items] at all
    apply List.ext_getElem
    · simp
    · intro i ha hb
      rw [List.getElem_map]
      exact Prod.ext rfl (all _ (List.mem_map.mpr ⟨_,List.getElem_mem ha,rfl⟩))

/-- An accepted timeline reaches the post-worker comparison precisely
when no worker published cancellation. On that path it ran every job. -/
theorem rayon_timeline_success_iff_clear {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonObservation J E)) (flag : Bool) (drive : RayonDrive J E)
    (returned : replayNativeRayonTimeline jobs events = some (flag, drive)) :
    (drive.reduction.run = ok (.Continue ()) ↔ flag = false) ∧
      (flag = false → drive.completed = jobs.map (fun job => (job, Flow.Continue ()))) := by
  obtain ⟨run, finished⟩ := replayNativeRayonTimeline_sound jobs events flag drive returned
  have accepts (clear : flag = false) : drive.reduction.run = ok (.Continue ()) :=
    (rayon_reduction_success drive.reduction).mpr (rayon_run_no_failure_without_cancel run clear)
  refine ⟨⟨?_, accepts⟩, fun clear => rayon_run_success jobs flag drive run finished (accepts clear)⟩
  intro accepted
  cases flag with
  | false => rfl
  | true =>
    obtain ⟨err, failed⟩ := (run_history run).2 rfl
    cases (rayon_reduction_success drive.reduction).mp accepted (.Break err) failed

/-- For a completed native timeline the joined Rust result reaches the
post-worker comparison exactly when cancellation was never published. -/
theorem rayon_timeline_join_return {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × NativeRayonObservation J E)) (flag : Bool) (drive : RayonDrive J E)
    (returned : replayNativeRayonTimeline jobs events = some (flag, drive)) :
    drive.reduction.returned = ok (.Ok ()) ↔ flag = false := by
  have verdict : drive.reduction.returned = ok (.Ok ()) ↔ drive.reduction.run = ok (.Continue ()) := by
    rw [rayon_reduction_returned_exact]
    cases drive.reduction.run with
    | fail error => simp
    | div => simp
    | ok flow =>
      cases flow with
      | Continue value => cases value; simp [result_finish]
      | Break error => simp [result_finish]
  exact verdict.trans (rayon_timeline_success_iff_clear jobs events flag drive returned).1

/-- The joined verifier result can be obtained directly from the timeline
that records flag reads and separates returns from publication. -/
theorem rayon_publication_join_return {J E : Type} [DecidableEq J] (jobs : List J)
    (events : List (List Bool × RayonPublicationEvent J E)) (flag : Bool) (drive : RayonDrive J E)
    {requireLoads : Bool} (returned : replayRayonPublications jobs events requireLoads = some (flag, drive)) :
    drive.reduction.returned = ok (.Ok ()) ↔ flag = false := by
  obtain ⟨timeline, _, replayed⟩ := replayRayonPublications_refines jobs events flag drive returned
  exact rayon_timeline_join_return jobs timeline flag drive replayed

/-- A checked bridge replay supplies the legal Rayon steps and the
finished drive required by the opening verifier. -/
theorem replayRayonBridgeEvents_sound {J E : Type} [DecidableEq J]
    (jobs : List J) (minimum maximum len threads : Std.Usize)
    (events : List (List Bool × RayonBridgeEvent J E))
    (flag : Bool) (drive : RayonDrive J E)
    (replayed : replayRayonBridgeEvents jobs minimum maximum len threads events = some (flag, drive)) :
    RayonRun jobs flag drive ∧ drive.finished flag := by
  obtain ⟨_, _, timeline, _, _, native⟩ :=
    replayRayonBridgeEvents_refines jobs minimum maximum len threads events flag drive replayed
  exact replayNativeRayonTimeline_sound jobs timeline flag drive native

/-- A checked bridge execution exposes the joined Rust verdict used to
gate the final verifier comparison. -/
theorem rayon_bridge_events_join_return {J E : Type} [DecidableEq J]
    (jobs : List J) (minimum maximum len threads : Std.Usize) (events : List (List Bool × RayonBridgeEvent J E))
    (flag : Bool) (drive : RayonDrive J E)
    (replayed : replayRayonBridgeEvents jobs minimum maximum len threads events = some (flag, drive)) :
    drive.reduction.returned = ok (.Ok ()) ↔ flag = false := by
  obtain ⟨_, _, timeline, _, _, native⟩ :=
    replayRayonBridgeEvents_refines jobs minimum maximum len threads events flag drive replayed
  exact rayon_timeline_join_return jobs timeline flag drive native

/-- Completed callbacks retain their producer order within each folder. -/
theorem rayon_run_completed_sublist {J E : Type} {jobs : List J} {flag : Bool}
    (drive : RayonDrive J E) (run : RayonRun jobs flag drive) :
    (drive.completed.map Prod.fst).Sublist jobs := by
  rw [← (run_history run).1]
  clear run
  induction drive with
  | folder taken rest => exact List.sublist_append_left _ _
  | split left right hl hr =>
    simpa only [RayonDrive.completed, RayonDrive.assigned, List.map_append] using hl.append hr

/-- Execute an unsplit folder, polling immediately after each callback.
Keep the consumed prefix reversed until the folder returns. -/
def runRayonUnsplit {J E : Type} (callback : J → Result (statement.rayon_control.Flow E)) :
    List J → List (J × statement.rayon_control.Flow E) → Result (Bool × RayonDrive J E)
  | [], consumed => ok (false, .folder consumed.reverse [])
  | job :: rest, consumed => do
    match ← callback job with
    | .Continue _ => runRayonUnsplit callback rest ((job, .Continue ()) :: consumed)
    | .Break error => ok (true, .folder ((job, .Break error) :: consumed).reverse rest)

open statement.rayon_control in
/-- The unsplit drive supplies a finished legal schedule and its actual
callback returns whenever the underlying column callbacks are total. -/
theorem rayon_unsplit_callback_run {J E : Type}
    (jobs : List J) (callback : J → Result (Flow E))
    (total : ∀ job ∈ jobs, ∃ flow, callback job = ok flow) :
    ∃ flag drive, runRayonUnsplit callback jobs [] = ok (flag, drive) ∧
      RayonRun jobs flag drive ∧ drive.finished flag ∧
      ∀ job flow, (job, flow) ∈ drive.completed → callback job = ok flow := by
  have remaining (pending : List J) (consumed : List (J × Flow E))
      (run : RayonRun jobs false (.folder consumed.reverse pending))
      (bounds : ∀ job ∈ pending, job ∈ jobs)
      (returns : ∀ job flow, (job, flow) ∈ consumed → callback job = ok flow) :
      ∃ flag drive, runRayonUnsplit callback pending consumed = ok (flag, drive) ∧
        RayonRun jobs flag drive ∧ drive.finished flag ∧
        ∀ job flow, (job, flow) ∈ drive.completed → callback job = ok flow := by
    induction pending generalizing consumed with
    | nil =>
      exact ⟨false, .folder consumed.reverse [], rfl, run, Or.inl rfl,
        fun job flow member => returns job flow (List.mem_reverse.mp member)⟩
    | cons job rest ih =>
      obtain ⟨flow, called⟩ := total job (bounds job (List.mem_cons_self ..))
      have clear := rayon_run_no_failure_without_cancel run rfl
      have summarized : (consumed.reverse.map Prod.snd).foldlM consume (.Continue ()) = ok (.Continue ()) :=
        (rayon_reduction_success (.folder (consumed.reverse.map Prod.snd))).mpr clear
      have fold :
          (consumed.reverse.map Prod.snd ++ [flow]).foldlM consume (.Continue ()) = ok flow := by
        rw [List.foldlM_append, summarized, bind_tc_ok, List.foldlM_cons]
        cases flow <;> rfl
      have next := RayonRun.advance run (RayonStep.consume consumed.reverse job rest flow false flow fold)
      have recorded : ∀ j f, (j, f) ∈ (job, flow) :: consumed → callback j = ok f := by
        intro j f member
        rcases List.mem_cons.mp member with same | prior
        · cases same
          exact called
        · exact returns j f prior
      cases flow with
      | Continue value =>
        cases value
        have nextRun : RayonRun jobs false (.folder ((job, .Continue ()) :: consumed).reverse rest) := by
          simpa only [List.reverse_cons] using next
        obtain ⟨flag, drive, executed, legal, done, reads⟩ :=
          ih _ nextRun (fun j member => bounds j (List.mem_cons_of_mem _ member)) recorded
        exact ⟨flag, drive, by simpa only [runRayonUnsplit, called, bind_tc_ok] using executed,
          legal, done, reads⟩
      | Break error =>
        refine ⟨true, .folder ((job, .Break error) :: consumed).reverse rest, ?_, ?_, Or.inr rfl, ?_⟩
        · simp only [runRayonUnsplit, called, bind_tc_ok]
        · simpa only [List.reverse_cons] using next
        · intro j f member
          exact recorded j f (List.mem_reverse.mp member)
  exact remaining jobs [] .initial (fun _ h => h) (by simp)

/-- Every finished legal schedule agrees on acceptance when it executes
the same column callbacks. Cancellation may change the rejection error. -/
theorem rayon_callbacks_schedule_independent {J E : Type}
    (jobs : List J) (callback : J → Result (statement.rayon_control.Flow E))
    (flag : Bool) (drive : RayonDrive J E)
    (run : RayonRun jobs flag drive) (finished : drive.finished flag)
    (returns : ∀ job flow, (job, flow) ∈ drive.completed → callback job = ok flow) :
    drive.runCallbacks callback = ok (.Continue ()) ↔ ∀ job ∈ jobs, callback job = ok (.Continue ()) := by
  rw [rayon_run_callbacks_exact drive callback returns]
  constructor
  · intro success job member
    apply returns job (.Continue ())
    rw [rayon_run_success jobs flag drive run finished success]
    exact List.mem_map.mpr ⟨job, member, rfl⟩
  · intro all
    rw [rayon_reduction_success, completed_items]
    intro flow member
    obtain ⟨⟨job, actual⟩, completed, rfl⟩ := List.mem_map.mp member
    have belongs := (rayon_run_completed_sublist drive run).subset
      (List.mem_map.mpr ⟨(job, actual), completed, rfl⟩)
    exact Result.ok.inj ((returns job actual completed).symm.trans (all job belongs))

/-- A failed drive returns a callback's error. Completed callbacks cover
a sublist of the assigned jobs even when cancellation leaves work outstanding. -/
theorem rayon_run_failure {J E : Type} {jobs : List J} {flag : Bool}
    (drive : RayonDrive J E) (run : RayonRun jobs flag drive) (err : E)
    (failure : drive.reduction.run = ok (.Break err)) :
    (drive.completed.map Prod.fst).Sublist jobs ∧
      ∃ job, (job, Flow.Break err) ∈ drive.completed := by
  have reported (items : List (Flow E)) (failed : summarizeFlow items = .Break err) :
      Flow.Break err ∈ items := by
    induction items with
    | nil => cases failed
    | cons item rest ih =>
      cases item with
      | Continue value => cases value; exact List.mem_cons_of_mem _ (ih failed)
      | Break first =>
        have same : first = err := Flow.Break.inj failed
        subst first
        exact List.mem_cons_self
  rw [rayon_reduction_exact] at failure
  have present := reported drive.reduction.items (Result.ok.inj failure)
  rw [completed_items] at present
  obtain ⟨⟨job, flow⟩, member, rfl⟩ := List.mem_map.mp present
  exact ⟨rayon_run_completed_sublist drive run, job, member⟩

open OracleSpec OracleComp in
/-- A Rayon drive whose completed callbacks agree with the finished batch
workers reaches the suffix exactly when every worker accepted. The slot
index preserves multiplicity even when two sampled jobs have equal values. -/
theorem rayon_batch_reduction_verdict {E : Type} {count : Nat}
    (drive : RayonDrive (Fin count) E)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (flag : Bool) (run : RayonRun (List.finRange count) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot,flow) ∈ drive.completed →
      (flow = .Continue () ↔ workers slot = pure true)) :
    drive.reduction.run = ok (.Continue ()) ↔ HashWorkerPool.allAccepted workers = true := by
  constructor
  · intro success
    have completed := rayon_run_success (List.finRange count) flag drive run finished success
    have each (slot : Fin count) : workers slot = pure true := by
      apply (refines slot (.Continue ()) ?_).mp rfl
      rw [completed]
      exact List.mem_map.mpr ⟨slot, List.mem_finRange slot, rfl⟩
    have done (slot : Fin count) : HashWorkerPool.done (workers slot) = true := by
      rw [each slot]
      rfl
    simp [HashWorkerPool.allAccepted,done]
  · intro accepted
    rw [rayon_reduction_success,completed_items]
    intro flow member
    obtain ⟨⟨slot,actual⟩,completed,rfl⟩ := List.mem_map.mp member
    exact (refines slot actual completed).mpr (HashWorkerPool.allAccepted_sound workers accepted slot)

open OracleSpec OracleComp in
/-- A finished Rayon reduction returns a worker verdict whose success agrees
with the causal worker pool, including executions with cancelled folders. -/
theorem rayon_batch_worker_return_exact {E : Type} {count : Nat}
    (drive : RayonDrive (Fin count) E)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (flag : Bool) (run : RayonRun (List.finRange count) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ workers slot = pure true)) :
    ∃ result, drive.reduction.returned = ok result ∧
      (result = .Ok () ↔ HashWorkerPool.allAccepted workers = true) := by
  have gate := rayon_batch_reduction_verdict drive workers flag run finished refines
  obtain ⟨flow, reduced⟩ : ∃ flow, drive.reduction.run = ok flow :=
    ⟨_, rayon_reduction_exact _⟩
  have returned := rayon_reduction_returned_exact drive.reduction
  rw [reduced, bind_tc_ok] at returned
  cases flow with
  | Continue value =>
    cases value
    exact ⟨.Ok (), returned, by simpa [reduced] using gate⟩
  | Break error =>
    exact ⟨.Err error, returned, by simpa [reduced] using gate⟩

open OracleSpec OracleComp in
/-- The batch's Rayon result gates the extracted suffix loop just as the
model's worker pool gates its claim checks. -/
theorem rayon_batch_suffix_verdict {M E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot,flow) ∈ drive.completed →
      (flow = .Continue () ↔ pool.workers slot = pure true))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    (drive.reduction.run >>= fun
      | .Continue _ =>
        batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Break _ => ok false) = ok true ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript := by
  have gate := rayon_batch_reduction_verdict drive pool.workers flag run finished refines
  by_cases success : drive.reduction.run = ok (.Continue ())
  · rw [success,bind_tc_ok]
    exact prepared_batch_suffix_verdict target ctx world work prepared pool (gate.mp success) c width cols w right
  · have rejects : NativeGoldBatchPcsProgram.status ctx work pool ≠ .accepted work.sample.transcript :=
      fun accepted => success (gate.mpr ((NativeGoldBatchPcsProgram.status_accepted ctx work pool _).mp accepted).1)
    rw [iff_false_intro rejects]
    cases result : drive.reduction.run with
    | fail error => simp
    | div => simp
    | ok flow =>
      cases flow with
      | Continue value =>
        cases value
        exact False.elim (success result)
      | Break error => simp

open OracleSpec OracleComp in
/-- A completed callback agrees with the model's worker when it uses the
authenticated column and coordinate checks from the same observed history. -/
theorem batch_callback_flow_exact {M E : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (fuel : Nat) (memory : M) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (completion : NativeGoldBatchPcsProgram.Completion M work.jobs.length)
    (executed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.1 =
      .completed work completion)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx choose fuel memory) world).run.2.Sublist history)
    (slot : Fin work.jobs.length) (verdict auth : Bool) (flow : Flow E)
    (finished : completion.pool.workers slot = pure verdict)
    (authenticated : simulateQ (JointHashCache.project history).cache.toPartialImpl
      (NativeGoldColumnWorker.authentication work.geometry.height
        (work.jobs.get slot).index work.root (work.jobs.get slot).column) = some auth)
    (callback :
      let job := work.jobs.get slot
      let words := fun raw : List NativeFieldRepresentation.GoldWord =>
        raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
      let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
      flow = .Continue () ↔
        (if auth then (List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
          (batchRawCoordinate work.geometry (words work.random) (words work.test)
            (words job.column.values.val) groups job.index lane)) else ok false) = ok true) :
    flow = .Continue () ↔ completion.pool.workers slot = pure true := by
  obtain ⟨flag,read,checked⟩ := prepared_batch_finished_column_replay ctx choose fuel memory
    world work completion executed tables message block blowup constructed history truthful observed slot verdict finished
  have same : flag = auth := Option.some.inj (read.symm.trans authenticated)
  subst flag
  dsimp only at callback checked
  rw [callback,checked,Result.ok.injEq,finished]
  constructor
  · exact congrArg (fun value : Bool => pure value)
  · intro equal
    have replay := congrArg (simulateQ (JointHashCache.project history).cache.toPartialImpl) equal
    simp only [simulateQ_pure] at replay
    exact Option.some.inj replay

/-- Splitting both immutable producers at the Rayon boundary preserves
the original pairing of sampled indices and columns. -/
theorem rayon_zip_split_exact {A B : Type} (left : List A) (right : List B) (mid : Nat) :
    ((left.take mid).zip (right.take mid)) ++ ((left.drop mid).zip (right.drop mid)) =
      left.zip right := by
  change List.zipWith Prod.mk (left.take mid) (right.take mid) ++
    List.zipWith Prod.mk (left.drop mid) (right.drop mid) = List.zipWith Prod.mk left right
  rw [← List.take_zipWith,← List.drop_zipWith,List.take_append_drop]

/-- A callback at a folder-local position reads both operands at the
same absolute position in the original zip. -/
theorem rayon_zip_segment_slot {A B : Type} (left : List A) (right : List B)
    (offset count localSlot : Nat) (inside : localSlot < count) :
    (((left.drop offset).take count).zip ((right.drop offset).take count))[localSlot]? =
      (left.zip right)[offset + localSlot]? := by
  change (List.zipWith Prod.mk ((left.drop offset).take count) ((right.drop offset).take count))[localSlot]? =
    (List.zipWith Prod.mk left right)[offset + localSlot]?
  rw [← List.take_zipWith, ← List.drop_zipWith]
  simp [List.getElem?_drop, inside]

/-- The checked Rust zip gets both inputs to a callback from the same
original slot, even if other callbacks complete out of order. -/
theorem prepared_batch_zip_slot (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (slot : Fin work.jobs.length) :
    work.sample.indices[slot.val]? = some (work.jobs.get slot).index ∧
      ctx.opening.columns.val[slot.val]? = some (work.jobs.get slot).column := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,_,_,_,_,attached,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨indices,columns⟩ := NativeGoldPcsWorkers.attach_spec sample.indices ctx.opening.columns.val jobs attached
  change sample.indices[slot.val]? = some (jobs.get slot).index ∧
    ctx.opening.columns.val[slot.val]? = some (jobs.get slot).column
  constructor
  · rw [← indices,List.getElem?_map,List.getElem?_eq_getElem slot.isLt]
    rfl
  · rw [← columns,List.getElem?_map,List.getElem?_eq_getElem slot.isLt]
    rfl

/-- The single-opening zip pairs each proof column with the sampled index
at the same producer slot, independently of callback completion order. -/
theorem prepared_single_zip_slots (ctx : NativeGoldPcsExecution.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work) :
    ∃ geometry state weights sample planRoot test evaluation,
      (OracleProgram.run (NativeGoldPcsEncoding.protocol ctx.tables ctx.parameters ctx.transcript
        ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run.1 =
        .encoded geometry state weights sample planRoot test evaluation ∧
      ∀ slot : Fin work.jobs.length,
        ctx.opening.columns.val[slot.val]? = some (work.jobs.get slot).column ∧
        sample.indices[slot.val]? = some (work.jobs.get slot).index := by
  obtain ⟨geometry, state, weights, sample, planRoot, test, evaluation, jobs, encoded, attached, rfl⟩ :=
    NativeGoldPcsWorkers.prepared_origin ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
      ctx.claimed ctx.opening ctx.fieldFuel world work prepared
  obtain ⟨indices, columns⟩ := NativeGoldPcsWorkers.attach_spec sample.indices ctx.opening.columns.val jobs attached
  refine ⟨geometry, state, weights, sample, planRoot, test, evaluation, encoded, ?_⟩
  intro slot
  change ctx.opening.columns.val[slot.val]? = some (jobs.get slot).column ∧
    sample.indices[slot.val]? = some (jobs.get slot).index
  constructor
  · rw [← columns, List.getElem?_map, List.getElem?_eq_getElem slot.isLt]
    rfl
  · rw [← indices, List.getElem?_map, List.getElem?_eq_getElem slot.isLt]
    rfl

/-- A callback inside a split producer receives the column and sampled
index of the same original prepared job. -/
theorem prepared_single_zip_segment_slot (ctx : NativeGoldPcsExecution.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work) :
    ∃ geometry state weights sample planRoot test evaluation,
      (OracleProgram.run (NativeGoldPcsEncoding.protocol ctx.tables ctx.parameters ctx.transcript
        ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel) world).run.1 =
        .encoded geometry state weights sample planRoot test evaluation ∧
      ∀ offset count localSlot, localSlot < count → ∀ bounds : offset + localSlot < work.jobs.length,
        (((ctx.opening.columns.val.drop offset).take count).zip
          ((sample.indices.drop offset).take count))[localSlot]? =
          some ((work.jobs.get ⟨offset + localSlot, bounds⟩).column,
            (work.jobs.get ⟨offset + localSlot, bounds⟩).index) := by
  obtain ⟨geometry, state, weights, sample, planRoot, test, evaluation, encoded, slots⟩ :=
    prepared_single_zip_slots ctx world work prepared
  refine ⟨geometry, state, weights, sample, planRoot, test, evaluation, encoded, ?_⟩
  intro offset count localSlot inside bounds
  rw [rayon_zip_segment_slot _ _ offset count localSlot inside]
  exact List.getElem?_zip_eq_some.mpr (slots ⟨offset + localSlot, bounds⟩)

/-- Replay the recorded worker selection order without issuing any
scheduler-owned hashes. Each selection advances one original worker. -/
def recordedBatchSchedule {count : Nat} (_ : HashWorkerPool.Workers
    InputIndexedOracle.Input NativeRootMessage.Digest count) (pending : List (Fin count)) :
    OracleProgram.Program (Option (Fin count) × List (Fin count)) :=
  match pending with
  | [] => .pure (none,[])
  | slot :: rest => .pure (some slot,rest)

/-- One slot label accompanies each recorded worker advance. The advance
supplies the observation before any subsequent worker is selected. -/
inductive RecordedBatchHashTrace {count : Nat} (world : InputIndexedOracle.World) :
    HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count →
    List (Fin count) → List NativeTranscript.Observation →
    HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count → Prop where
  | stop (workers) : RecordedBatchHashTrace world workers [] [] workers
  | step {workers remaining slots log} (slot : Fin count)
      (active : HashWorkerPool.allAccepted workers = false)
      (rest : RecordedBatchHashTrace world
        (Function.update workers slot
          (OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run.1)
        slots log remaining) :
      RecordedBatchHashTrace world workers (slot :: slots)
        ((OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run.2 ++ log) remaining

open OracleSpec OracleComp in
/-- A hash event advances the callback at its original slot with the digest
that was returned, preserving the event in the shared observation order. -/
theorem recorded_batch_hash_event {count : Nat} (world : InputIndexedOracle.World)
    {workers final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count}
    {slots : List (Fin count)} {log : List NativeTranscript.Observation} (slot : Fin count)
    (active : HashWorkerPool.allAccepted workers = false)
    (input : InputIndexedOracle.Input) (digest : NativeRootMessage.Digest)
    (next : NativeRootMessage.Digest →
      OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool)
    (pending : workers slot = .queryBind input next)
    (answer : InputIndexedOracle.sha512 world input = digest)
    (rest : RecordedBatchHashTrace world (Function.update workers slot (next digest)) slots log final) :
    RecordedBatchHashTrace world workers (slot :: slots)
      (.hash input (List.ofFn digest) :: log) final := by
  have tick : (OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run =
      (next digest,[.hash input (List.ofFn digest)]) := by
    rw [pending,← answer]
    rfl
  have tail : RecordedBatchHashTrace world (Function.update workers slot
      (OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run.1) slots log final := by
    rw [tick]
    exact rest
  have trace := RecordedBatchHashTrace.step slot active tail
  rw [tick] at trace
  exact trace

open OracleSpec OracleComp in
/-- Advancing the first hash of a compiled worker preserves its remaining
trace and verdict, including workers that still have Merkle nodes to hash. -/
theorem recorded_worker_hash_head
    (worker : OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool)
    (world : InputIndexedOracle.World) (value : Bool) (event : NativeTranscript.Observation)
    (remaining : List NativeTranscript.Observation)
    (executed : (OracleProgram.run (NativeHashOracleBridge.compile worker) world).run =
      (value, event :: remaining)) :
    let advanced := (OracleProgram.run (CausalHashWorkerPool.tick worker) world).run
    advanced.2 = [event] ∧
      (OracleProgram.run (NativeHashOracleBridge.compile advanced.1) world).run = (value, remaining) := by
  cases worker with
  | pure returned =>
    have observations := congrArg (fun result : Bool × List NativeTranscript.Observation => result.2) executed
    change ([] : List NativeTranscript.Observation) = event :: remaining at observations
    cases observations
  | queryBind input next =>
    let answer := InputIndexedOracle.sha512 world input
    let tail := (OracleProgram.run (NativeHashOracleBridge.compile (next answer)) world).run
    change (tail.1, .hash input (List.ofFn answer) :: tail.2) = (value, event :: remaining) at executed
    have returned := congrArg (fun result : Bool × List NativeTranscript.Observation => result.1) executed
    have observations := congrArg (fun result : Bool × List NativeTranscript.Observation => result.2) executed
    obtain ⟨first, rest⟩ := List.cons.inj observations
    exact ⟨congrArg List.singleton first, Prod.ext returned rest⟩

open OracleSpec OracleComp in
/-- A compiled worker with no remaining hash observations is already
at its recorded Boolean result. -/
theorem recorded_worker_finished
    (worker : OracleComp (InputIndexedOracle.Input →ₒ NativeRootMessage.Digest) Bool)
    (world : InputIndexedOracle.World) (value : Bool)
    (executed : (OracleProgram.run (NativeHashOracleBridge.compile worker) world).run = (value, [])) :
    worker = pure value := by
  cases worker with
  | pure returned =>
    have verdict := congrArg (fun result : Bool × List NativeTranscript.Observation => result.1) executed
    change returned = value at verdict
    subst value
    rfl
  | queryBind input next =>
    have observations := congrArg (fun result : Bool × List NativeTranscript.Observation => result.2) executed
    change _ :: _ = ([] : List NativeTranscript.Observation) at observations
    cases observations

open OracleSpec OracleComp in
/-- Interleave worker hash prefixes in the supplied global order. Each
worker keeps its remaining local trace and verdict, even after cancellation. -/
theorem recorded_interleaved_hash_prefixes {count : Nat} (world : InputIndexedOracle.World)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (events : List (Fin count × NativeTranscript.Observation))
    (value : Fin count → Bool) (remaining : Fin count → List NativeTranscript.Observation)
    (agrees : ∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (workers slot)) world).run =
      (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot)) :
    ∃ final, RecordedBatchHashTrace world workers (events.map Prod.fst) (events.map Prod.snd) final ∧
      ∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (final slot)) world).run =
        (value slot, remaining slot) := by
  induction events generalizing workers with
  | nil => exact ⟨workers, RecordedBatchHashTrace.stop workers, agrees⟩
  | cons first rest ih =>
    obtain ⟨selected, event⟩ := first
    have head := agrees selected
    simp only [List.filterMap_cons] at head
    have advanced := recorded_worker_hash_head (workers selected) world (value selected) event
      ((rest.filterMap (fun entry => if entry.1 = selected then some entry.2 else none)) ++ remaining selected) head
    have active : HashWorkerPool.allAccepted workers = false := by
      cases accepted : HashWorkerPool.allAccepted workers with
      | false => rfl
      | true =>
        have done := HashWorkerPool.allAccepted_sound workers accepted selected
        rw [done] at head
        have log := congrArg (fun result : Bool × List NativeTranscript.Observation => result.2) head
        change ([] : List NativeTranscript.Observation) = _ :: _ at log
        cases log
    let updated := Function.update workers selected
      (OracleProgram.run (CausalHashWorkerPool.tick (workers selected)) world).run.1
    have tail : ∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (updated slot)) world).run =
        (value slot, (rest.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot) := by
      intro slot
      by_cases same : slot = selected
      · subst slot
        simpa only [updated, Function.update_self] using advanced.2
      · simpa only [updated, Function.update_of_ne same, List.filterMap_cons, ite_eq_right (Ne.symm same)]
          using agrees slot
    obtain ⟨final, replay, residual⟩ := ih updated tail
    have executed := RecordedBatchHashTrace.step selected active replay
    rw [advanced.1, List.singleton_append] at executed
    exact ⟨final, executed, residual⟩

theorem recorded_batch_hash_trace_with_fuel {count : Nat} (world : InputIndexedOracle.World)
    {initial final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count}
    {slots : List (Fin count)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world initial slots log final) (extra : Nat) :
    (OracleProgram.run (CausalHashWorkerPool.program recordedBatchSchedule (extra + slots.length) initial slots) world).run =
      (⟨final,[]⟩,log) := by
  induction trace with
  | stop workers =>
    cases extra with
    | zero => rfl
    | succ remaining =>
      cases accepted : HashWorkerPool.allAccepted workers <;>
        simp [CausalHashWorkerPool.program, recordedBatchSchedule, accepted, OracleProgram.run_bind,
          OracleProgram.run] <;> rfl
  | @step workers remaining slots log slot active rest ih =>
    simp only [List.length_cons,Nat.add_succ,CausalHashWorkerPool.program,active,Bool.false_eq_true,ite_false,
      OracleProgram.run_bind,ObservationReplay.run_bind,recordedBatchSchedule,
      OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.nil_append]
    exact congrArg (fun result => (result.1,
      (OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run.2 ++ result.2)) ih

theorem recorded_batch_hash_trace_exact {count : Nat} (world : InputIndexedOracle.World)
    {initial final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count}
    {slots : List (Fin count)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world initial slots log final) :
    (OracleProgram.run (CausalHashWorkerPool.program recordedBatchSchedule slots.length initial slots) world).run =
      (⟨final,[]⟩,log) := by
  simpa only [Nat.zero_add] using recorded_batch_hash_trace_with_fuel world trace 0

open OracleSpec OracleComp in
/-- A callback result survives every later advance, including after another
worker has caused cancellation. -/
theorem recorded_batch_retains_finished {count : Nat} (world : InputIndexedOracle.World)
    {initial final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count}
    {slots : List (Fin count)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world initial slots log final)
    (slot : Fin count) (value : Bool) (finished : initial slot = pure value) :
    final slot = pure value := by
  induction trace with
  | stop workers => exact finished
  | @step workers remaining slots log selected active rest ih =>
    apply ih
    by_cases same : slot = selected
    · subst selected
      rw [Function.update_self,finished]
      rfl
    · rwa [Function.update_of_ne same]

/-- Install a recorded slot order only for batches with its job count.
The no-selection case covers other prepared work. -/
def recordedBatchScheduler {count : Nat} :
    NativeGoldBatchPcsProgram.Scheduler (List (Fin count)) :=
  fun work _ slots =>
    if same : count = work.jobs.length then
      match slots with
      | [] => .pure (none,[])
      | slot :: remaining => .pure (some (Fin.cast same slot),remaining)
    else .pure (none,slots)

/-- The recorded scheduler makes no oracle observations of its own.
Only the selected workers contribute to the batch hash history. -/
theorem recorded_batch_scheduler_quiet {count : Nat}
    (work : NativeGoldBatchPcsProgram.Prepared)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length)
    (slots : List (Fin count)) (world : InputIndexedOracle.World) :
    (OracleProgram.run (recordedBatchScheduler work workers slots) world).run.2 = [] := by
  unfold recordedBatchScheduler
  split
  · cases slots <;> rfl
  · rfl

theorem recorded_batch_program_exact
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldBatchPcsProgram.workers work) slots log final) :
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        (List (Fin work.jobs.length)) work.jobs.length := ⟨final,[]⟩
    (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx recordedBatchScheduler slots.length slots) world).run =
      (.completed work ⟨pool,NativeGoldBatchPcsProgram.status ctx work pool⟩,
        (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++ log) := by
  have schedule : recordedBatchScheduler work = recordedBatchSchedule := by
    funext workers pending
    cases pending <;> simp [recordedBatchScheduler,recordedBatchSchedule]
  have replay := recorded_batch_hash_trace_exact world trace
  simp only [NativeGoldBatchPcsProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,
    prepared,schedule,replay,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

open OracleSpec OracleComp in
/-- Each distinct one-hash callback advances its worker once and stores
the reported Boolean. Pending workers retain their original state. -/
theorem recorded_single_hash_trace {count : Nat} (world : InputIndexedOracle.World)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (slots : List (Fin count)) (distinct : slots.Nodup) (value : Fin count → Bool)
    (input digest : Fin count → InputIndexedOracle.Input)
    (observed : ∀ slot ∈ slots, (OracleProgram.run (NativeHashOracleBridge.compile (workers slot)) world).run =
      (value slot, [.hash (input slot) (digest slot)])) :
    RecordedBatchHashTrace world workers slots (slots.map (fun slot => .hash (input slot) (digest slot)))
      (fun slot => if slot ∈ slots then pure (value slot) else workers slot) := by
  induction slots generalizing workers with
  | nil =>
    simpa only [List.map_nil, List.not_mem_nil, ite_false] using
      (RecordedBatchHashTrace.stop (world := world) workers)
  | cons slot rest ih =>
    have head := observed slot List.mem_cons_self
    have tick := CausalHashWorkerPool.tick_of_single_hash (workers slot) world (value slot) (input slot) (digest slot) head
    have active : HashWorkerPool.allAccepted workers = false := by
      cases done : HashWorkerPool.allAccepted workers with
      | false => rfl
      | true =>
        have accepted := HashWorkerPool.allAccepted_sound workers done slot
        rw [accepted] at head
        have observations := congrArg (fun result : Bool × List NativeTranscript.Observation => result.2) head
        change ([] : List NativeTranscript.Observation) = [.hash (input slot) (digest slot)] at observations
        cases observations
    let updated := Function.update workers slot (pure (value slot))
    have remaining : ∀ other ∈ rest, (OracleProgram.run (NativeHashOracleBridge.compile (updated other)) world).run =
        (value other, [.hash (input other) (digest other)]) := by
      intro other member
      have ne : other ≠ slot := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ member)
      rw [show updated other = workers other from Function.update_of_ne ne _ _]
      exact observed other (List.mem_cons_of_mem slot member)
    have tail := ih updated (List.nodup_cons.mp distinct).2 remaining
    have finalEq : (fun other => if other ∈ rest then pure (value other) else updated other) =
        (fun other => if other ∈ slot :: rest then pure (value other) else workers other) := by
      funext other
      by_cases eq : other = slot
      · subst other
        simp [updated]
      · simp [updated, eq, Function.update_of_ne]
    rw [finalEq, ← show Function.update workers slot (OracleProgram.run
      (CausalHashWorkerPool.tick (workers slot)) world).run.1 = updated by rw [tick]] at tail
    have joined := RecordedBatchHashTrace.step slot active tail
    simpa only [tick, List.singleton_append, List.map_cons] using joined

open OracleSpec OracleComp in
/-- Replay distinct slots that each stop after one failed leaf hash. The
selected workers become false and every other worker stays untouched. -/
theorem recorded_rejected_leaf_schedule {count : Nat} (world : InputIndexedOracle.World)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (slots : List (Fin count)) (distinct : slots.Nodup)
    (extra : Nat) (input digest : Fin count → InputIndexedOracle.Input)
    (failed : ∀ slot ∈ slots, (OracleProgram.run (NativeHashOracleBridge.compile (workers slot)) world).run =
      (false, [.hash (input slot) (digest slot)])) :
    (OracleProgram.run (CausalHashWorkerPool.program recordedBatchSchedule (extra + slots.length) workers slots) world).run =
      (⟨fun slot => if slot ∈ slots then pure false else workers slot, []⟩,
       slots.map (fun slot => .hash (input slot) (digest slot))) := by
  classical
  exact recorded_batch_hash_trace_with_fuel world
    (recorded_single_hash_trace world workers slots distinct (fun _ => false) input digest failed) extra

/-- Install the recorded hash-event slot order at a matching single opening. -/
def recordedSingleScheduler {count : Nat} :
    NativeGoldPcsProgram.Scheduler (List (Fin count)) :=
  fun work _ slots =>
    if same : count = work.jobs.length then
      match slots with
      | [] => .pure (none,[])
      | slot :: remaining => .pure (some (Fin.cast same slot),remaining)
    else .pure (none,slots)

/-- Store each opening's pending slots under its prepared transcript.
Natural-number slots allow successive openings to have different job counts. -/
abbrev RecordedOpeningSchedules := (Bool × InputIndexedOracle.Input × InputIndexedOracle.Input) → List Nat

def recordedOpeningScheduleKey (work : NativeGoldPcsWorkers.Prepared) :
    Bool × InputIndexedOracle.Input × InputIndexedOracle.Input :=
  (false, work.transcript.input, List.ofFn work.transcript.profile)

def recordedOpeningSchedule {count : Nat}
    (key : Bool × InputIndexedOracle.Input × InputIndexedOracle.Input)
    (_ : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count)
    (memory : RecordedOpeningSchedules) :
    OracleProgram.Program (Option (Fin count) × RecordedOpeningSchedules) :=
  match memory key with
  | [] => .pure (none, memory)
  | slot :: remaining =>
    if valid : slot < count then
      .pure (some ⟨slot, valid⟩, Function.update memory key remaining)
    else .pure (none, memory)

def recordedOpeningScheduler : NativeGoldPcsProgram.Scheduler RecordedOpeningSchedules :=
  fun work => recordedOpeningSchedule (recordedOpeningScheduleKey work)

/-- Choosing a transcript-keyed worker slot issues no oracle observations. -/
theorem recorded_opening_scheduler_observations
    (work : NativeGoldPcsWorkers.Prepared)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length)
    (memory : RecordedOpeningSchedules) (world : InputIndexedOracle.World) :
    (OracleProgram.run (recordedOpeningScheduler work workers memory) world).run.2 = [] := by
  unfold recordedOpeningScheduler recordedOpeningSchedule
  split
  · rfl
  · split <;> rfl

def recordedBatchOpeningScheduleKey (work : NativeGoldBatchPcsProgram.Prepared) :
    Bool × InputIndexedOracle.Input × InputIndexedOracle.Input :=
  (true, work.sample.transcript.input, List.ofFn work.sample.transcript.profile)

def recordedBatchOpeningScheduler : NativeGoldBatchPcsProgram.Scheduler RecordedOpeningSchedules :=
  fun work => recordedOpeningSchedule (recordedBatchOpeningScheduleKey work)

/-- The batch scheduler also selects its recorded slot without querying the oracle. -/
theorem recorded_batch_opening_scheduler_observations
    (work : NativeGoldBatchPcsProgram.Prepared)
    (workers : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length)
    (memory : RecordedOpeningSchedules) (world : InputIndexedOracle.World) :
    (OracleProgram.run (recordedBatchOpeningScheduler work workers memory) world).run.2 = [] := by
  unfold recordedBatchOpeningScheduler recordedOpeningSchedule
  split
  · rfl
  · split <;> rfl

/-- Replaying a prepared opening empties its own schedule and leaves the
schedules of other prepared transcripts available for later calls. -/
theorem recorded_opening_schedule_exact {count : Nat} (world : InputIndexedOracle.World)
    (key : Bool × InputIndexedOracle.Input × InputIndexedOracle.Input)
    {initial final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest count}
    {slots : List (Fin count)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world initial slots log final)
    (extra : Nat) (memory : RecordedOpeningSchedules) (pending : memory key = slots.map Fin.val) :
    (OracleProgram.run (CausalHashWorkerPool.program (recordedOpeningSchedule key)
      (extra + slots.length) initial memory) world).run =
      (⟨final, Function.update memory key []⟩, log) := by
  induction trace generalizing memory with
  | stop workers =>
    have empty : memory key = [] := pending
    have unchanged : Function.update memory key [] = memory := by rw [← empty, Function.update_eq_self]
    rw [unchanged]
    cases extra with
    | zero => rfl
    | succ fuel =>
      cases accepted : HashWorkerPool.allAccepted workers <;>
        simp [CausalHashWorkerPool.program, recordedOpeningSchedule, empty, accepted,
          OracleProgram.run_bind, OracleProgram.run] <;> rfl
  | @step workers remaining slots log slot active rest ih =>
    let after := Function.update memory key (slots.map Fin.val)
    have tail := ih after (Function.update_self _ _ _)
    rw [show Function.update after key [] = Function.update memory key [] by
      exact Function.update_idem _ _ _] at tail
    have select : recordedOpeningSchedule key workers memory = .pure (some slot, after) := by
      simp [recordedOpeningSchedule, pending, slot.isLt, after]
    simp only [List.length_cons, Nat.add_succ, CausalHashWorkerPool.program, active,
      Bool.false_eq_true, ite_false, OracleProgram.run_bind, ObservationReplay.run_bind,
      select, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.nil_append]
    exact congrArg (fun result => (result.1,
      (OracleProgram.run (CausalHashWorkerPool.tick (workers slot)) world).run.2 ++ result.2)) tail

/-- A recorded opening consumes only its own slots and exposes the
updated schedule memory in the receipt for the next call. -/
theorem recorded_opening_program_exact
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedOpeningScheduleKey work) = slots.map Fin.val) :
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        RecordedOpeningSchedules work.jobs.length := ⟨final, Function.update memory (recordedOpeningScheduleKey work) []⟩
    (OracleProgram.run (NativeGoldPcsProgram.program ctx recordedOpeningScheduler
      (extra + slots.length) memory) world).run =
      (.completed work ⟨pool, NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩,
        (OracleProgram.run ctx.prefix world).run.2 ++ log) := by
  have schedule : recordedOpeningScheduler work = recordedOpeningSchedule (recordedOpeningScheduleKey work) := rfl
  have replay := recorded_opening_schedule_exact world (recordedOpeningScheduleKey work) trace extra memory pending
  simp only [NativeGoldPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    prepared, schedule, replay, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A recorded batch consumes its own slots, preserving the exact preparation
and hash observations while retaining the other scheduled openings. -/
theorem recorded_batch_opening_program_exact
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldBatchPcsProgram.workers work) slots log final)
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = slots.map Fin.val) :
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        RecordedOpeningSchedules work.jobs.length := ⟨final, Function.update memory (recordedBatchOpeningScheduleKey work) []⟩
    (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx recordedBatchOpeningScheduler
      (extra + slots.length) memory) world).run =
      (.completed work ⟨pool, NativeGoldBatchPcsProgram.status ctx work pool⟩,
        (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++ log) := by
  have schedule : recordedBatchOpeningScheduler work = recordedOpeningSchedule (recordedBatchOpeningScheduleKey work) := rfl
  have replay := recorded_opening_schedule_exact world (recordedBatchOpeningScheduleKey work) trace extra memory pending
  simp only [NativeGoldBatchPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    prepared, schedule, replay, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- Insert a recorded opening at any position of the relation trace.
An accepted opening forwards the updated schedule memory to the suffix. -/
theorem recorded_relation_opening_step
    (tables : NativeGoldBlockCode.Tables) (query : NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (world : InputIndexedOracle.World)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (before : NativeGoldRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldPcsWorkers.Prepared)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (enough : slots.length ≤ workerFuel)
    (pending : before.memory (recordedOpeningScheduleKey work) = slots.map Fin.val) :
    let call : NativeGoldRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context tables fieldFuel before.parent
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        RecordedOpeningSchedules work.jobs.length :=
      ⟨final, Function.update before.memory (recordedOpeningScheduleKey work) []⟩
    let outcome : NativeGoldPcsProgram.Outcome RecordedOpeningSchedules :=
      .completed work ⟨pool, NativeGoldPcsAcceptance.finish opening.parameters opening.query
        opening.opening opening.claimed work pool⟩
    let observations := (OracleProgram.run opening.prefix world).run.2 ++ log
    (OracleProgram.run opening.prefix world).run.1 = .prepared work →
    match NativeGoldRelationOpenings.advance before call outcome with
    | none => NativeGoldRelationOpenings.Trace tables query fieldFuel recordedOpeningScheduler workerFuel world
        index (item :: rest) before (.stopped before call outcome) observations
    | some after => ∀ result later,
        NativeGoldRelationOpenings.Trace tables query fieldFuel recordedOpeningScheduler workerFuel world
          (index+1) rest after result later →
        NativeGoldRelationOpenings.Trace tables query fieldFuel recordedOpeningScheduler workerFuel world
          index (item :: rest) before result (observations ++ later) := by
  dsimp only
  intro prepared
  let call : NativeGoldRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
  let opening := call.context tables fieldFuel before.parent
  have executed := recorded_opening_program_exact opening world work prepared trace
    (workerFuel - slots.length) before.memory pending
  dsimp only at executed
  rw [Nat.sub_add_cancel enough] at executed
  split
  next failed =>
    exact .stopped index item rest before _ _ executed failed
  next after advanced =>
    intro result later tail
    exact .passed index item rest before after _ _ result later executed advanced tail

/-- Insert a recorded batch at any position of the NTT opening trace.
An accepted batch passes the transcript and schedule memory to the suffix. -/
theorem recorded_ntt_batch_opening_step
    (tables : NativeGoldBlockCode.Tables) (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (fieldFuel workerFuel index : Nat) (world : InputIndexedOracle.World)
    (item : NativeGoldNttRelationOpenings.Item) (rest : List NativeGoldNttRelationOpenings.Item)
    (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldBatchPcsProgram.Prepared)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldBatchPcsProgram.workers work) slots log final)
    (enough : slots.length ≤ workerFuel)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = slots.map Fin.val) :
    let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context tables fieldFuel before.parent
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        RecordedOpeningSchedules work.jobs.length :=
      ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
    let outcome : NativeGoldBatchPcsProgram.Outcome RecordedOpeningSchedules :=
      .completed work ⟨pool, NativeGoldBatchPcsProgram.status opening work pool⟩
    let observations := (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.2 ++ log
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram opening) world).run.1 = .prepared work →
    match NativeGoldNttRelationOpenings.advance before call outcome with
    | none => NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
        index (item :: rest) before (.stopped before call outcome) observations
    | some after => ∀ result later,
        NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
          (index+1) rest after result later →
        NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler workerFuel world
          index (item :: rest) before result (observations ++ later) := by
  dsimp only
  intro prepared
  let call : NativeGoldNttRelationOpenings.Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
  let opening := call.context tables fieldFuel before.parent
  have executed := recorded_batch_opening_program_exact opening world work prepared trace
    (workerFuel - slots.length) before.memory pending
  dsimp only at executed
  rw [Nat.sub_add_cancel enough] at executed
  split
  next failed =>
    exact .stopped index item rest before _ _ executed failed
  next after advanced =>
    intro result later tail
    exact .passed index item rest before after _ _ result later executed advanced tail

open NativeGoldNttRelationOpenings InputIndexedOracle OracleProgram in
/-- A trace assembled from individual opening executions determines the
whole relation loop's verdict, receipts, and ordered observations. -/
theorem recorded_ntt_opening_trace_exact {Memory : Type} {tables : NativeGoldBlockCode.Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory}
    {result : NativeGoldNttRelationOpenings.Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    (run (NativeGoldNttRelationOpenings.loop tables query fieldFuel choose workerFuel index items before) world).run = (result, log) := by
  induction trace with
  | done => rfl
  | stopped index item rest before outcome log executed failed =>
    simp only [NativeGoldNttRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, failed,
      run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    simp only [NativeGoldNttRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advanced, ih]

open NativeGoldPbsNttLoop InputIndexedOracle OracleProgram in
/-- A trace assembled from verified NTT children determines the parent
loop’s verdict and observations across the executed children. -/
theorem recorded_ntt_child_trace_exact {Memory : Type} {tables : NativeGoldBlockCode.Tables} {shape : NativeGoldNttRelationWire.Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory}
    {result : NativeGoldPbsNttLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables shape fieldFuel choose workerFuel world index items before result log) :
    (run (NativeGoldPbsNttLoop.loop tables shape fieldFuel choose workerFuel index items before) world).run = (result, log) := by
  induction trace with
  | done => rfl
  | stopped index item rest before outcome log executed failed =>
    simp only [NativeGoldPbsNttLoop.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, failed,
      run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    simp only [NativeGoldPbsNttLoop.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advanced, ih]

/-- A successful Hadamard handoff starts the checked NTT trace without
adding observations, even when a later NTT child rejects. -/
theorem recorded_ntt_after_hadamard {R M : Type} (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalNttEntry.Context R M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables
      (NativeGoldPbsParameters.retained ctx.bundle 0) 1024 = some shape)
    (result : NativeGoldPbsNttLoop.Result M) (log : List NativeTranscript.Observation)
    (trace : NativeGoldPbsNttLoop.Trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch
      ctx.runtime.workerFuel world 0 (ConstructedGoldClassicalNttEntry.items ctx)
      ⟨prior.progress.parent, prior.progress.memory, []⟩ result log) :
    (OracleProgram.run (calibratedNttAfterPrefix target ctx prior.outcome) world).run =
      (.verification prior shape result, log) := by
  rw [calibrated_ntt_starts_from_hadamard target ctx prior shape shapeAt world]
  simp only [calibrated_ntt_loop_exact, recorded_ntt_child_trace_exact trace]

/-- The ordered NTT callbacks and their trace decide whether the guarded
stage advances, retaining the exact observations for the parent verifier. -/
theorem recorded_ntt_stage_trace_verdict {E F M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E))
    (native : F) (count : Std.Usize)
    (represents : F → List NativeGoldPbsNttLoop.Item → NativeGoldPbsNttLoop.Progress M → Prop)
    (result : NativeGoldPbsNttLoop.Result M) (log : List NativeTranscript.Observation) :
    let ntt := ctx.accumulator.radix.ntt
    let items := ConstructedGoldClassicalNttEntry.items ntt
    let before : NativeGoldPbsNttLoop.Progress M := ⟨prior.progress.parent, prior.progress.memory, []⟩
    NativeGoldPbsNttLoop.Trace ntt.runtime.tables shape ntt.runtime.fieldFuel ntt.batch
      ntt.runtime.workerFuel world 0 items before result log →
    items.length = count.val →
    represents native items before →
    NttChildCallbackAgreement call ntt.runtime.tables shape ntt.runtime.fieldFuel ntt.batch
      ntt.runtime.workerFuel world represents →
    (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt prior shape) world).run =
      (result, log) ∧
    (statement.classical_child_calls call native count = ok (.Ok ()) ↔
      (classicalPrefixStageStep ctx world (.shape prior shape) 2#usize).isSome = true) := by
  dsimp only
  intro trace length related agrees
  let ntt := ctx.accumulator.radix.ntt
  have replay : (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt prior shape) world).run =
      (result, log) := recorded_ntt_child_trace_exact trace
  refine ⟨replay, ?_⟩
  rw [classical_child_calls_exact, ← length]
  have accepted := classical_child_calls_ntt_trace_acceptance call ntt.runtime.tables shape
    ntt.runtime.fieldFuel ntt.batch ntt.runtime.workerFuel world represents agrees trace
    0#usize native rfl (by rw [length]; scalar_tac) related
  refine accepted.trans ?_
  change (∃ after, result = .done after) ↔
    (match (OracleProgram.run (ConstructedGoldClassicalNttEntry.tailProgram ntt prior shape) world).run.1 with
     | .done progress => some (ClassicalPrefixStage.ntt prior shape progress)
     | _ => none).isSome = true
  rw [replay]
  cases result <;> simp

open NativeGoldPbsRadixLoop in
/-- The verified radix halves determine the exact result and observations
of their loop, including rejection during preparation. -/
theorem recorded_radix_trace_exact {M : Type} {input : Input}
    {single : NativeGoldPcsProgram.Scheduler M} {batch : NativeGoldBatchPcsProgram.Scheduler M}
    {world : InputIndexedOracle.World} {half count : Nat} {before : Progress M}
    {result : NativeGoldPbsRadixLoop.Result M} {log : List NativeTranscript.Observation}
    (trace : Trace input single batch world half count before result log) :
    (OracleProgram.run (NativeGoldPbsRadixLoop.loop input single batch half count before) world).run = (result, log) := by
  induction trace with
  | done => rfl
  | unavailable half count before failed =>
    simp only [NativeGoldPbsRadixLoop.loop, failed, OracleProgram.run, CanonicalTranscriptSampler.run_pure]
  | stopped half count before call outcome log prepared executed failed =>
    simp only [NativeGoldPbsRadixLoop.loop, prepared, OracleProgram.run_bind, ObservationReplay.run_bind, executed,
      failed, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  | passed half count before after call outcome log later result prepared executed advanced tail ih =>
    simp only [NativeGoldPbsRadixLoop.loop, prepared, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advanced, ih]

/-- The two radix callbacks gate the accumulator stage and preserve the
ordered radix observations after the accepted NTT continuation. -/
theorem recorded_radix_stage_trace_verdict {E F M : Type} (target : System.Platform.numBits = 64)
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → NativeGoldPbsRadixLoop.Progress M → Prop)
    (result : NativeGoldPbsRadixLoop.Result M) (log : List NativeTranscript.Observation) :
    let radix := ctx.accumulator.radix
    let input := ConstructedGoldClassicalRadixEntry.loopInput radix
    let before : NativeGoldPbsRadixLoop.Progress M := ⟨ntt.parent, ntt.memory, []⟩
    NativeGoldPbsRadixLoop.Trace input radix.ntt.single radix.ntt.batch world 0 2 before result log →
    represents native before →
    RadixChildCallbackAgreement call input radix.ntt.single radix.ntt.batch world represents →
    (OracleProgram.run (calibratedRadixAfterNtt target radix (.verification prior shape (.done ntt))) world).run =
      (.verification prior shape ntt result, log) ∧
    (statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      (classicalPrefixStageStep ctx world (.ntt prior shape ntt) 3#usize).isSome = true) := by
  dsimp only
  intro trace related agrees
  let radix := ctx.accumulator.radix
  have replay : (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix ntt) world).run =
      (result, log) := recorded_radix_trace_exact trace
  constructor
  · simp only [calibrated_radix_after_ntt_exact, ConstructedGoldClassicalRadixEntry.afterNtt,
      OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
      CanonicalTranscriptSampler.run_pure, List.append_nil]
    rw [replay]
  · have accepted := classical_child_calls_radix_acceptance call
      (ConstructedGoldClassicalRadixEntry.loopInput radix) radix.ntt.single radix.ntt.batch
      world represents agrees native 2#usize ⟨ntt.parent, ntt.memory, []⟩ related
    have count : (2#usize : Std.Usize).val = 2 := rfl
    rw [count] at accepted
    change (_ ↔ ∃ after, (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix ntt)
      world).run.1 = .done after) at accepted
    rw [replay] at accepted
    refine accepted.trans ?_
    change (∃ after, result = .done after) ↔
      (match (OracleProgram.run (ConstructedGoldClassicalRadixEntry.tailProgram radix ntt) world).run.1 with
       | .done progress => some (ClassicalPrefixStage.radix prior shape ntt progress)
       | _ => none).isSome = true
    rw [replay]
    cases result <;> simp

open NativeGoldAccumulatorOpenings in
/-- A checked list of accumulator opening calls determines the loop
result and exact observations, including the first rejected call. -/
theorem recorded_accumulator_opening_trace_exact {M : Type}
    {tables : NativeGoldBlockCode.Tables} {fieldFuel workerFuel : Nat}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {world : InputIndexedOracle.World}
    {calls : List NativeGoldNttRelationOpenings.Call} {before : NativeGoldNttRelationOpenings.Progress M}
    {result : NativeGoldNttRelationOpenings.Result M} {log : List NativeTranscript.Observation}
    (trace : Trace tables fieldFuel choose workerFuel world calls before result log) :
    (OracleProgram.run (NativeGoldAccumulatorOpenings.loop tables fieldFuel choose workerFuel calls before) world).run =
      (result, log) := by
  induction trace with
  | done => rfl
  | stopped call rest before outcome log executed failed =>
    simp only [NativeGoldAccumulatorOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, failed,
      OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  | passed call rest before after outcome log later result executed advanced tail ih =>
    simp only [NativeGoldAccumulatorOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advanced, ih]

/-- The accumulator's checked opening trace preserves the binding and
compression observations before the seven ordered opening calls. -/
theorem recorded_accumulator_program_exact {M : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (world : InputIndexedOracle.World)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (work : NativeGoldAccumulatorProgram.Prepared)
    (result : NativeGoldNttRelationOpenings.Result M) (log : List NativeTranscript.Observation)
    (origin : NativeGoldAccumulatorProgram.Origin ctx choose memory world work result)
    (trace : NativeGoldAccumulatorOpenings.Trace ctx.tables ctx.fieldFuel choose ctx.workerFuel world
      (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent, memory, []⟩ result log) :
    (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run =
      (.verification work result,
        (OracleProgram.run (NativeGoldAccumulatorWire.binding ctx.parent ctx.shape ctx.initial ctx.final ctx.sources)
          world).run.2 ++
        ((OracleProgram.run (NativeGoldAccumulatorProgram.queryProgram ctx work.queries.bound) world).run.2 ++ log)) := by
  have verdict := accumulator_result_of_origin ctx choose memory world work result origin
  have observations := NativeGoldAccumulatorProgram.program_log ctx choose memory world work result verdict
  have opened := recorded_accumulator_opening_trace_exact trace
  simp only [NativeGoldAccumulatorProgram.openings, opened] at observations
  exact Prod.ext verdict observations

/-- After radix, the seven ordered accumulator callbacks decide the
guarded stage handoff while preserving the accumulator observations. -/
theorem recorded_accumulator_stage_trace_verdict {E F M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix M) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress M) (radix : NativeGoldPbsRadixLoop.Progress M)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (builtAt : ConstructedGoldClassicalAccumulatorEntry.build ctx.accumulator prior = some built)
    (work : NativeGoldAccumulatorProgram.Prepared) (result : NativeGoldNttRelationOpenings.Result M)
    (log : List NativeTranscript.Observation)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → Nat → List NativeGoldNttRelationOpenings.Call → NativeGoldNttRelationOpenings.Progress M → Prop) :
    let accumulator := ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx.accumulator built radix
    let batch := ctx.accumulator.radix.ntt.batch
    let calls := NativeGoldAccumulatorProgram.calls accumulator work.queries
    let before : NativeGoldNttRelationOpenings.Progress M := ⟨work.queries.compression.parent, radix.memory, []⟩
    NativeGoldAccumulatorProgram.Origin accumulator batch radix.memory world work result →
    NativeGoldAccumulatorOpenings.Trace accumulator.tables accumulator.fieldFuel batch accumulator.workerFuel
      world calls before result log →
    AccumulatorOpeningCallbackAgreement call accumulator batch world represents →
    represents native 0 calls before →
    (OracleProgram.run (ConstructedGoldClassicalAccumulatorEntry.afterRadix ctx.accumulator
      (.verification prior shape ntt (.done radix))) world).run =
      (.verification prior shape ntt radix built (.verification work result),
        (OracleProgram.run (NativeGoldAccumulatorWire.binding accumulator.parent accumulator.shape
          accumulator.initial accumulator.final accumulator.sources) world).run.2 ++
        ((OracleProgram.run (NativeGoldAccumulatorProgram.queryProgram accumulator work.queries.bound)
          world).run.2 ++ log)) ∧
    (statement.classical_child_calls call native 7#usize = ok (.Ok ()) ↔
      (classicalPrefixStageStep ctx world (.radix prior shape ntt radix) 4#usize).isSome = true) := by
  dsimp only
  intro origin trace agrees related
  let accumulator := ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx.accumulator built radix
  let batch := ctx.accumulator.radix.ntt.batch
  have verified := recorded_accumulator_program_exact accumulator world batch radix.memory work result log origin trace
  have length := accumulator_call_count_of_origin accumulator batch radix.memory world work result origin
  have calls := classical_accumulator_opening_calls_acceptance call accumulator work batch radix.memory
    world represents agrees native length related
  constructor
  · simp only [ConstructedGoldClassicalAccumulatorEntry.afterRadix, builtAt, OracleProgram.run_bind,
      ObservationReplay.run_bind, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    rw [verified]
  · have loop := recorded_accumulator_opening_trace_exact trace
    change (_ ↔ ∃ after, (OracleProgram.run
      (NativeGoldAccumulatorProgram.openings accumulator work batch radix.memory) world).run.1 = .done after) at calls
    rw [NativeGoldAccumulatorProgram.openings, loop] at calls
    refine calls.trans ?_
    change (∃ after, result = .done after) ↔
      (do
        let value ← ConstructedGoldClassicalAccumulatorEntry.build ctx.accumulator prior
        match (OracleProgram.run (NativeGoldAccumulatorProgram.program
          (ConstructedGoldClassicalAccumulatorEntry.nativeContext ctx.accumulator value radix)
          batch radix.memory) world).run.1 with
        | .verification work (.done progress) =>
          some (ClassicalPrefixStage.accumulator ⟨prior, shape, ntt, radix, value, work, progress⟩)
        | _ => none).isSome = true
    rw [builtAt]
    change _ ↔ (match (OracleProgram.run (NativeGoldAccumulatorProgram.program accumulator batch radix.memory)
      world).run.1 with
      | .verification work (.done progress) =>
        some (ClassicalPrefixStage.accumulator ⟨prior, shape, ntt, radix, built, work, progress⟩)
      | _ => none).isSome = true
    rw [verified]
    cases result <;> simp

/-- The monomial trace keeps preparation, NTT, and zerocheck observations
ahead of the ordered single-opening observations. -/
theorem recorded_monomial_program_exact {M : Type}
    (ctx : NativeGoldMonomialPreparation.Context) (world : InputIndexedOracle.World)
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (single : NativeGoldPcsProgram.Scheduler M)
    (memory : M) (work : NativeGoldMonomialProgram.Work M)
    (result : NativeGoldRelationOpenings.Result M) (log : List NativeTranscript.Observation)
    (origin : NativeGoldMonomialProgram.Origin ctx batch single memory world work result)
    (trace : NativeGoldRelationOpenings.Trace ctx.tables work.terminal.query ctx.fieldFuel single
      ctx.workerFuel world 0 (NativeGoldMonomialProgram.items ctx work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ result log) :
    let shape := NativeGoldMonomialWire.productShape ctx.evaluations
    (OracleProgram.run (NativeGoldMonomialProgram.program ctx batch single memory) world).run =
      (.verification work result,
        (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.2 ++
        ((OracleProgram.run (NativeGoldMonomialPreparation.nttProgram ctx work.start batch memory) world).run.2 ++
        ((NativeGoldSingleZeroVerifier.execute shape ctx.proof.product ctx.zeroFuel
          (NativeGoldSingleZeroVerifier.initial work.ntt.parent shape ctx.proof.product) world).2 ++ log))) := by
  dsimp only
  have verdict := (NativeGoldMonomialProgram.program_verification_iff ctx batch single memory
    world work result).mpr origin
  have observations := NativeGoldMonomialProgram.program_observations ctx batch single memory
    world work result verdict
  have openings := trace.exact
  simp only [NativeGoldMonomialProgram.openings, openings] at observations
  exact Prod.ext verdict observations

/-- The two monomial opening callbacks determine whether the guarded
pipeline hands the accepted transcript and memory to key switching. -/
theorem recorded_monomial_stage_trace_verdict {E F M : Type}
    (ctx : ConstructedGoldClassicalMonomialEntry.Context M) (world : InputIndexedOracle.World)
    (prior : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (context : NativeGoldMonomialPreparation.Context)
    (contextAt : ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior = some context)
    (work : NativeGoldMonomialProgram.Work M) (result : NativeGoldRelationOpenings.Result M)
    (log : List NativeTranscript.Observation)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop) :
    let ntt := ctx.accumulator.radix.ntt
    NativeGoldMonomialProgram.Origin context ntt.batch ntt.single prior.progress.memory world work result →
    NativeGoldRelationOpenings.Trace context.tables work.terminal.query context.fieldFuel ntt.single
      context.workerFuel world 0 (NativeGoldMonomialProgram.items context work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ result log →
    PcsOpeningCallbackAgreement call context.tables work.terminal.query context.fieldFuel ntt.single
      context.workerFuel world represents →
    represents native (NativeGoldMonomialProgram.items context work)
      ⟨work.machine.inner.state.transcript, work.ntt.memory, []⟩ →
    (statement.classical_child_calls call native 2#usize = ok (.Ok ()) ↔
      (classicalPrefixStageStep ctx world (.accumulator prior) 5#usize).isSome = true) := by
  dsimp only
  intro origin trace agrees related
  let ntt := ctx.accumulator.radix.ntt
  have computed := recorded_monomial_program_exact context world ntt.batch ntt.single
    prior.progress.memory work result log origin trace
  have calls := classical_monomial_opening_calls_acceptance call context work ntt.single world
    represents agrees native origin.prepared related
  have openings := trace.exact
  rw [NativeGoldMonomialProgram.openings, openings] at calls
  refine calls.trans ?_
  change (∃ after, result = .done after) ↔
    (do
      let found ← ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior
      match (OracleProgram.run (NativeGoldMonomialProgram.program found ntt.batch ntt.single
        prior.progress.memory) world).run.1 with
      | .verification reached (.done progress) =>
        some (ClassicalPrefixStage.monomial ⟨prior, found, reached, progress⟩)
      | _ => none).isSome = true
  rw [contextAt]
  change _ ↔ (match (OracleProgram.run (NativeGoldMonomialProgram.program context ntt.batch ntt.single
    prior.progress.memory) world).run.1 with
    | .verification reached (.done progress) =>
      some (ClassicalPrefixStage.monomial ⟨prior, context, reached, progress⟩)
    | _ => none).isSome = true
  rw [computed]
  cases result <;> simp

/-- The final key-switch opening keeps its exact trace and determines
the extracted terminal callback's verdict. -/
theorem recorded_key_switch_output_trace_verdict {E F M : Type}
    (ctx : NativeGoldKeySwitchExtraction.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldKeySwitchExtraction.Work)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M)
    (result : NativeGoldRelationOpenings.Result M) (log : List NativeTranscript.Observation)
    (finished : work.machine.inner.control = .finished [work.claim])
    (prepared : NativeGoldKeySwitchExtraction.prepare ctx work.tables work.claim = some work.terminal)
    (trace : NativeGoldRelationOpenings.Trace ctx.tables work.terminal.query ctx.fieldFuel single
      ctx.workerFuel world 0 (NativeGoldKeySwitchExtraction.items ctx work)
      ⟨work.machine.inner.state.transcript, memory, []⟩ result log)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (represents : F → List NativeGoldRelationOpenings.Item → NativeGoldRelationOpenings.Progress M → Prop)
    (agrees : PcsOpeningCallbackAgreement call ctx.tables work.terminal.query ctx.fieldFuel single
      ctx.workerFuel world represents)
    (related : represents native (NativeGoldKeySwitchExtraction.items ctx work)
      ⟨work.machine.inner.state.transcript, memory, []⟩) :
    (OracleProgram.run (calibratedKeySwitchAfterZero ctx work.tables work.machine single memory) world).run =
      (.verification work result, log) ∧
    ((do
      let (returned, _) ← call.call_mut native 0#usize
      ok returned) = ok (.Ok ()) ↔ ∃ after, result = .done after) := by
  have opened : (OracleProgram.run (NativeGoldKeySwitchExtraction.openings ctx work single memory)
      world).run = (result, log) := trace.exact
  have calls := (classical_key_switch_output_opening_acceptance call ctx work single memory world
    represents agrees native prepared related).2
  refine ⟨?_, by simpa only [opened] using calls⟩
  rw [calibrated_key_switch_after_zero_exact]
  rcases work with ⟨tables, machine, claim, terminal⟩
  change machine.inner.control = .finished [claim] at finished
  change NativeGoldKeySwitchExtraction.prepare ctx tables claim = some terminal at prepared
  simp only [NativeGoldKeySwitchExtraction.afterZero, finished, prepared, OracleProgram.run_bind,
    ObservationReplay.run_bind, opened, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A checked batch-opening trace determines the enclosing NTT child's
return and retains the sampling observations before both opening traces. -/
theorem recorded_ntt_relation_program_exact
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared) (memory : RecordedOpeningSchedules)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (result : NativeGoldNttRelationOpenings.Result RecordedOpeningSchedules)
    (log : List NativeTranscript.Observation)
    (trace : NativeGoldNttRelationOpenings.Trace ctx.tables work.obligations.queries ctx.fieldFuel
      recordedBatchOpeningScheduler ctx.workerFuel world 0 (NativeGoldNttRelationProgram.items ctx work)
      ⟨work.compression.parent, memory, []⟩ result log) :
    (OracleProgram.run (NativeGoldNttRelationProgram.program ctx recordedBatchOpeningScheduler memory) world).run =
      (.verification work result,
        (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++ log) := by
  have openings := recorded_ntt_opening_trace_exact trace
  simp only [NativeGoldNttRelationProgram.program, NativeGoldNttRelationProgram.openings,
    OracleProgram.run_bind, ObservationReplay.run_bind, sampled, openings, OracleProgram.run,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The single-opening execution replays the exact interleaved worker hashes
after its preparation observations. -/
theorem recorded_single_program_exact_with_fuel
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final) (extra : Nat) :
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        (List (Fin work.jobs.length)) work.jobs.length := ⟨final,[]⟩
    (OracleProgram.run (NativeGoldPcsProgram.program ctx recordedSingleScheduler (extra + slots.length) slots) world).run =
      (.completed work ⟨pool,NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩,
        (OracleProgram.run ctx.prefix world).run.2 ++ log) := by
  have schedule : recordedSingleScheduler work = recordedBatchSchedule := by
    funext workers pending
    cases pending <;> simp [recordedSingleScheduler, recordedBatchSchedule]
  have replay := recorded_batch_hash_trace_with_fuel world trace extra
  simp only [NativeGoldPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    prepared, schedule, replay, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]

theorem recorded_single_program_exact
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final) :
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        (List (Fin work.jobs.length)) work.jobs.length := ⟨final,[]⟩
    (OracleProgram.run (NativeGoldPcsProgram.program ctx recordedSingleScheduler slots.length slots) world).run =
      (.completed work ⟨pool,NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool⟩,
        (OracleProgram.run ctx.prefix world).run.2 ++ log) := by
  simpa only [Nat.zero_add] using recorded_single_program_exact_with_fuel ctx world work prepared trace 0

/-- Switching to transcript-keyed schedule memory preserves the opening
status and observations, so a single-opening verdict can be reused in a relation. -/
theorem recorded_opening_status_exact
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedOpeningScheduleKey work) = slots.map Fin.val) :
    let single := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler slots.length slots) world).run
    let keyed := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedOpeningScheduler (extra + slots.length) memory) world).run
    (match single.1 with
     | .completed _ completion => some completion.status
     | .prefix _ => none) =
      (match keyed.1 with
       | .completed _ completion => some completion.status
       | .prefix _ => none) ∧ single.2 = keyed.2 := by
  dsimp only
  rw [recorded_single_program_exact ctx world work prepared trace,
    recorded_opening_program_exact ctx world work prepared trace extra memory pending]
  exact ⟨rfl, rfl⟩

/-- The relation advances exactly when the single-opening replay accepts.
The relation may use additional fuel and keep schedules for other calls. -/
theorem recorded_relation_opening_advances
    (call : NativeGoldRelationOpenings.Call) (tables : NativeGoldBlockCode.Tables)
    (fieldFuel workerFuel : Nat) (world : InputIndexedOracle.World)
    (before : NativeGoldRelationOpenings.Progress RecordedOpeningSchedules)
    (work : NativeGoldPcsWorkers.Prepared)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (enough : slots.length ≤ workerFuel)
    (pending : before.memory (recordedOpeningScheduleKey work) = slots.map Fin.val) :
    let ctx := call.context tables fieldFuel before.parent
    (OracleProgram.run ctx.prefix world).run.1 = .prepared work →
    let keyed := (OracleProgram.run (NativeGoldPcsProgram.program ctx recordedOpeningScheduler
      workerFuel before.memory) world).run
    let single := (OracleProgram.run (NativeGoldPcsProgram.program ctx recordedSingleScheduler
      slots.length slots) world).run
    (NativeGoldRelationOpenings.advance before call keyed.1).isSome = true ↔
      (match single.1 with
       | .completed _ completion => completion.status = .accepted work.transcript
       | .prefix _ => False) := by
  dsimp only
  intro prepared
  let ctx := call.context tables fieldFuel before.parent
  have keyed := recorded_opening_program_exact ctx world work prepared trace
    (workerFuel - slots.length) before.memory pending
  rw [Nat.sub_add_cancel enough] at keyed
  rw [keyed, recorded_single_program_exact ctx world work prepared trace]
  let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
      RecordedOpeningSchedules work.jobs.length :=
    ⟨final, Function.update before.memory (recordedOpeningScheduleKey work) []⟩
  let status := NativeGoldPcsAcceptance.finish ctx.parameters ctx.query ctx.opening ctx.claimed work pool
  change (NativeGoldRelationOpenings.advance before call (.completed work ⟨pool, status⟩)).isSome = true ↔
    status = .accepted work.transcript
  cases returned : status with
  | accepted next =>
    have fixed := ((NativeGoldPcsAcceptance.accepted_iff ctx.parameters ctx.query ctx.opening
      ctx.claimed work pool next).mp returned).2.2
    subst next
    simp [NativeGoldRelationOpenings.advance]
  | columns | suspended | claim _ =>
    simp [NativeGoldRelationOpenings.advance]

/-- A nonempty schedule of distinct failed leaf hashes rejects at column
authentication and preserves the preparation and worker observations. -/
theorem recorded_single_rejected_leaf_verdict
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (slots : List (Fin work.jobs.length)) (distinct : slots.Nodup) (nonempty : slots ≠ [])
    (extra : Nat) (input digest : Fin work.jobs.length → InputIndexedOracle.Input)
    (failed : ∀ slot ∈ slots, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldPcsProgram.workers work slot)) world).run =
        (false, [.hash (input slot) (digest slot)])) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler (extra + slots.length) slots) world).run
    (match execution.1 with
     | .completed _ completion => completion.status = .columns
     | _ => False) ∧
      execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++
        slots.map (fun slot => .hash (input slot) (digest slot)) := by
  classical
  dsimp only
  let workers := NativeGoldPcsProgram.workers work
  let final := fun slot => if slot ∈ slots then pure false else workers slot
  have replay := recorded_rejected_leaf_schedule world workers slots distinct extra input digest failed
  have schedule : recordedSingleScheduler work = recordedBatchSchedule := by
    funext workers pending
    cases pending <;> simp [recordedSingleScheduler, recordedBatchSchedule]
  obtain ⟨slot, member⟩ := List.exists_mem_of_ne_nil slots nonempty
  have rejected : final slot = pure false := ite_eq_left member
  have notAccepted : HashWorkerPool.allAccepted final = false := by
    cases accepted : HashWorkerPool.allAccepted final with
    | false => rfl
    | true =>
      have yes := HashWorkerPool.allAccepted_sound final accepted slot
      rw [rejected] at yes
      cases yes
  have anyRejected : NativeGoldPcsAcceptance.anyRejected final = true := by
    apply List.any_eq_true.mpr
    exact ⟨NativeGoldPcsAcceptance.failed (final slot), List.mem_ofFn.mpr ⟨slot, rfl⟩,
      (NativeGoldPcsAcceptance.failed_iff _).mpr rejected⟩
  change (OracleProgram.run (CausalHashWorkerPool.program recordedBatchSchedule (extra + slots.length)
    (NativeGoldPcsProgram.workers work) slots) world).run = (⟨final, []⟩, _) at replay
  simp only [NativeGoldPcsProgram.program, OracleProgram.run_bind, ObservationReplay.run_bind,
    prepared, schedule, OracleProgram.run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  rw [replay]
  simp [NativeGoldPcsAcceptance.finish, notAccepted, anyRejected]

/-- Parsed column paths with mismatching leaf digests suffice to establish
the single-opening rejection and its exact recorded hash trace. -/
theorem recorded_single_leaf_mismatch
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (slots : List (Fin work.jobs.length)) (distinct : slots.Nodup) (nonempty : slots ≠ [])
    (extra : Nat) (mismatch : ∀ slot ∈ slots,
      let column := (work.jobs.get slot).column
      ∃ (leaf : NativeRootMessage.Digest) (siblings : List.Vector NativeRootMessage.Digest work.geometry.height),
        NativeGoldColumnAuthentication.decodePath work.geometry.height column.path.val = some (leaf, siblings) ∧
        InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.leafInput column.values) ≠ leaf) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler (extra + slots.length) slots) world).run
    (match execution.1 with
     | .completed _ completion => completion.status = .columns
     | _ => False) ∧
      execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++ slots.map (fun slot =>
        let input := NativeGoldColumnAuthentication.leafInput (work.jobs.get slot).column.values
        .hash input (List.ofFn (InputIndexedOracle.sha512 world input))) := by
  let input := fun slot : Fin work.jobs.length =>
    NativeGoldColumnAuthentication.leafInput (work.jobs.get slot).column.values
  refine recorded_single_rejected_leaf_verdict ctx world work prepared slots distinct nonempty extra
    input (fun slot => List.ofFn (InputIndexedOracle.sha512 world (input slot))) ?_
  intro slot member
  obtain ⟨leaf, siblings, parsed, differs⟩ := mismatch slot member
  exact NativeGoldColumnWorker.worker_leaf_mismatch work.geometry work.width work.random work.structured
    work.test work.evaluation work.root (work.jobs.get slot).index (work.jobs.get slot).column
    world leaf siblings parsed differs

/-- A leaf mismatch on the first relation opening keeps its hash trace and
terminates the relation before it can record an opening receipt. -/
theorem recorded_relation_first_leaf_mismatch
    (ctx : NativeGoldRelationVerification.Context) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (world : InputIndexedOracle.World)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query)
    (parent : NativeTranscript.Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : NativeGoldRelationVerification.items ctx = item :: rest)
    (work : NativeGoldPcsWorkers.Prepared)
    (slots : List (Fin work.jobs.length)) (distinct : slots.Nodup) (nonempty : slots ≠ [])
    (enough : slots.length ≤ ctx.workerFuel)
    (mismatch : ∀ slot ∈ slots,
      let column := (work.jobs.get slot).column
      ∃ (leaf : NativeRootMessage.Digest) (siblings : List.Vector NativeRootMessage.Digest work.geometry.height),
        NativeGoldColumnAuthentication.decodePath work.geometry.height column.path.val = some (leaf, siblings) ∧
        InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.leafInput column.values) ≠ leaf) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context ctx.tables ctx.fieldFuel parent
    (OracleProgram.run opening.prefix world).run.1 = .prepared work →
    ∃ (completedWork : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion
        (List (Fin work.jobs.length)) completedWork.jobs.length),
      completion.status = .columns ∧
      (OracleProgram.run (NativeGoldRelationVerification.afterZero ctx prepared machine
        recordedSingleScheduler slots) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, slots, []⟩ call (.completed completedWork completion)),
        (OracleProgram.run opening.prefix world).run.2 ++ slots.map (fun slot =>
          let input := NativeGoldColumnAuthentication.leafInput (work.jobs.get slot).column.values
          .hash input (List.ofFn (InputIndexedOracle.sha512 world input)))) := by
  dsimp only
  intro openingPrepared
  let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
  let opening := call.context ctx.tables ctx.fieldFuel parent
  have verdict := recorded_single_leaf_mismatch opening world work openingPrepared slots distinct nonempty
    (ctx.workerFuel - slots.length) mismatch
  dsimp only at verdict
  rw [Nat.sub_add_cancel enough] at verdict
  generalize execution : (OracleProgram.run
    (NativeGoldPcsProgram.program opening recordedSingleScheduler ctx.workerFuel slots) world).run =
      result at verdict
  obtain ⟨outcome, observations⟩ := result
  cases outcome with
  | «prefix» prior => exact False.elim verdict.1
  | completed completedWork completion =>
    refine ⟨completedWork, completion, verdict.1, ?_⟩
    rw [← verdict.2]
    exact NativeGoldRelationVerification.afterZero_first_opening_columns_rejected ctx prepared machine
      recordedSingleScheduler slots world claim query parent finished terminal converted item rest queued
      completedWork completion verdict.1 observations execution

/-- A rejected single-opening replay stops the relation with its exact
observations whenever the relation has enough fuel to replay the hash events. -/
theorem recorded_relation_first_opening_stop
    (ctx : NativeGoldRelationVerification.Context) (prepared : NativeGoldRelationPreflight.Prepared)
    (machine : NativeGoldSingleZeroVerifier.Machine) (world : InputIndexedOracle.World)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query)
    (parent : NativeTranscript.Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : NativeGoldRelationVerification.items ctx = item :: rest)
    (work : NativeGoldPcsWorkers.Prepared)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldPcsProgram.workers work) slots log final)
    (enough : slots.length ≤ ctx.workerFuel) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context ctx.tables ctx.fieldFuel parent
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program opening recordedSingleScheduler slots.length slots) world).run
    (OracleProgram.run opening.prefix world).run.1 = .prepared work →
    ¬ (match execution.1 with
      | .prefix _ => False
      | .completed _ completion => completion.status = .accepted work.transcript) →
    (OracleProgram.run (NativeGoldRelationVerification.afterZero ctx prepared machine
      recordedSingleScheduler slots) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, slots, []⟩ call execution.1),
        (OracleProgram.run opening.prefix world).run.2 ++ log) := by
  dsimp only
  intro ready rejected
  let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
  let opening := call.context ctx.tables ctx.fieldFuel parent
  have minimal := recorded_single_program_exact opening world work ready trace
  have full := recorded_single_program_exact_with_fuel opening world work ready trace (ctx.workerFuel - slots.length)
  rw [Nat.sub_add_cancel enough] at full
  let execution := (OracleProgram.run
    (NativeGoldPcsProgram.program opening recordedSingleScheduler slots.length slots) world).run
  have logEq := congrArg (fun result :
    NativeGoldPcsProgram.Outcome (List (Fin work.jobs.length)) × List NativeTranscript.Observation =>
      result.2) minimal
  have executed : (OracleProgram.run
      (NativeGoldPcsProgram.program opening recordedSingleScheduler ctx.workerFuel slots) world).run =
        (execution.1, (OracleProgram.run opening.prefix world).run.2 ++ log) := by
    rw [full.trans minimal.symm]
    change execution = (execution.1, _)
    exact Prod.ext rfl logEq
  apply NativeGoldRelationVerification.afterZero_first_opening_verdict_rejected ctx prepared machine
    recordedSingleScheduler slots world claim query parent finished terminal converted item rest queued
    work execution.1 _ ready executed
  rw [show execution = _ from minimal]
  rw [minimal] at rejected
  exact rejected

open OracleSpec OracleComp in
/-- The recorded batch and the Rayon drive agree on acceptance once the
observed callback results are identified with their completed workers. -/
theorem recorded_batch_rayon_verdict {E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    {final : HashWorkerPool.Workers InputIndexedOracle.Input NativeRootMessage.Digest work.jobs.length}
    {slots : List (Fin work.jobs.length)} {log : List NativeTranscript.Observation}
    (trace : RecordedBatchHashTrace world (NativeGoldBatchPcsProgram.workers work) slots log final)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (finished : drive.finished flag)
    (refines : ∀ slot flow, (slot,flow) ∈ drive.completed →
      (flow = .Continue () ↔ final slot = pure true))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run
      (NativeGoldBatchPcsProgram.program ctx recordedBatchScheduler slots.length slots) world).run
    (drive.reduction.run >>= fun
      | .Continue _ =>
        batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Break _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False) := by
  dsimp only
  rw [recorded_batch_program_exact ctx world work prepared trace]
  exact rayon_batch_suffix_verdict target ctx world work prepared ⟨final,[]⟩ drive flag run finished refines
    c width cols w right

open OracleSpec OracleComp in
/-- A checked batch returns the joined worker verdict and preserves the
interleaved hashes under the schedule memory used by the parent verifier. -/
theorem checked_batch_opening_interleaved_hashes {E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E) (flag : Bool)
    (minimum maximum len threads : Std.Usize)
    (bridge : List (List Bool × RayonBridgeEvent (Fin work.jobs.length) E))
    (checked : replayRayonBridgeEvents (List.finRange work.jobs.length) minimum maximum len threads
      bridge = some (flag, drive))
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (value : Fin work.jobs.length → Bool) (remaining : Fin work.jobs.length → List NativeTranscript.Observation)
    (observed : ∀ slot, (OracleProgram.run
      (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot)) world).run =
        (value slot, (events.filterMap (fun event => if event.1 = slot then some event.2 else none)) ++ remaining slot))
    (refines : ∀ slot flow, (slot, flow) ∈ drive.completed →
      remaining slot = [] ∧ (flow = .Continue () ↔ value slot = true))
    (extra : Nat) (memory : RecordedOpeningSchedules)
    (pending : memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val)) :
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) memory) world).run
    ((drive.reduction.returned >>= fun
      | .Ok _ => batchClaimLoop (preparedBatchComparison target ctx work c width cols)
          (List.finRange work.binding.queries.val.length)
      | .Err _ => ok false) = ok true ↔
      (match execution.1 with
       | .completed _ completion => completion.status = .accepted work.sample.transcript
       | .prior _ => False)) ∧
    execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
      events.map Prod.snd := by
  dsimp only
  obtain ⟨run, finished⟩ := replayRayonBridgeEvents_sound (List.finRange work.jobs.length)
    minimum maximum len threads bridge flag drive checked
  obtain ⟨final, trace, residual⟩ := recorded_interleaved_hash_prefixes world
    (NativeGoldBatchPcsProgram.workers work) events value remaining observed
  have callbacks : ∀ slot flow, (slot, flow) ∈ drive.completed →
      (flow = .Continue () ↔ final slot = pure true) := by
    intro slot flow member
    obtain ⟨exhausted, agrees⟩ := refines slot flow member
    have localResult := residual slot
    rw [exhausted] at localResult
    rw [recorded_worker_finished (final slot) world (value slot) localResult, agrees]
    cases determined : value slot
    · constructor <;> intro impossible <;> cases impossible
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  have queued : memory (recordedBatchOpeningScheduleKey work) = (events.map Prod.fst).map Fin.val := by
    simpa only [List.map_map, Function.comp_def] using pending
  have replay := recorded_batch_opening_program_exact ctx world work prepared trace extra memory queued
  dsimp only at replay
  simp only [List.length_map] at replay
  rw [replay, rayon_reduction_returned_gate]
  exact ⟨rayon_batch_suffix_verdict target ctx world work prepared
    ⟨final, Function.update memory (recordedBatchOpeningScheduleKey work) []⟩
    drive flag run finished callbacks c width cols w right, rfl⟩

open OracleSpec OracleComp in
/-- The native column and suffix checks for one accepted batch receipt. -/
def ReceiptBatchChecks {M : Type} (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (fieldFuel : Nat)
    (receipt : NativeGoldNttRelationOpenings.Receipt M)
    (history : List NativeTranscript.Observation)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) : Prop :=
    let ctx := receipt.call.context tables fieldFuel receipt.before
    let work := receipt.work
    (∀ slot : Fin work.jobs.length,
      let job := work.jobs.get slot
      let words := fun raw : List NativeFieldRepresentation.GoldWord =>
        raw.map (fun word => (⟨BitVec.ofFin word⟩ : Std.U64))
      let groups := work.groups.map (fun pair => (words pair.1,words pair.2))
      simulateQ (JointHashCache.project history).cache.toPartialImpl
        (NativeGoldColumnWorker.authentication work.geometry.height job.index work.root job.column) = some true ∧
      ((List.range work.width).allM (fun lane => (List.range work.geometry.blockWidth).allM
        (batchRawCoordinate work.geometry (words work.random) (words work.test)
          (words job.column.values.val) groups job.index lane))) = ok true) ∧
    batchClaimLoop (preparedBatchComparison target ctx work c width cols)
      (List.finRange work.binding.queries.val.length) = ok true

/-- Both accumulator and folded NTT receipts use the same checked batch
program. Replay that opening from any truthful history covering its log. -/
theorem checked_receipt_batch_checks {M : Type} (target : System.Platform.numBits = 64)
    (tables : NativeGoldBlockCode.Tables) (fieldFuel workerFuel : Nat)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (world : InputIndexedOracle.World)
    (receipt : NativeGoldNttRelationOpenings.Receipt M)
    (checked : NativeGoldNttRelationOpenings.Checked tables fieldFuel choose workerFuel world receipt)
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run
      (NativeGoldBatchPcsProgram.program (receipt.call.context tables fieldFuel receipt.before)
        choose workerFuel receipt.memory) world).run.2.Sublist history)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok receipt.call.source.parameters.code)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = receipt.call.source.parameters.width.val)
    (right : cols.val = 2^(receipt.call.source.parameters.numVariables.val-receipt.call.source.parameters.leftVariables.val)) :
    ReceiptBatchChecks target tables fieldFuel receipt history c width cols := by
  obtain ⟨executed,accepted⟩ := checked
  let ctx := receipt.call.context tables fieldFuel receipt.before
  have flags := NativeGoldBatchPcsProgram.accepted_flags ctx choose workerFuel receipt.memory world
    receipt.work receipt.completion executed receipt.after accepted
  exact accepted_batch_checks_and_suffix target ctx choose workerFuel receipt.memory world
    receipt.work receipt.completion executed (flags.2.2 ▸ accepted)
    constructorTables message block blowup constructed history truthful observed c width cols w right

/-- Use the complete accumulator execution to replay the checks of an
accepted opening in its enclosing oracle history. -/
theorem accumulator_receipt_batch_checks {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M)
    (computed : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.done progress))
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.2.Sublist history)
    (receipt : NativeGoldNttRelationOpenings.Receipt M) (member : receipt ∈ progress.receipts)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok receipt.call.source.parameters.code)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = receipt.call.source.parameters.width.val)
    (right : cols.val = 2^(receipt.call.source.parameters.numVariables.val-receipt.call.source.parameters.leftVariables.val)) :
    ReceiptBatchChecks target ctx.tables ctx.fieldFuel receipt history c width cols := by
  have facts := NativeGoldAccumulatorProgram.initialized ctx choose memory world work progress computed
  have seen := NativeGoldAccumulatorProgram.initialized_observed ctx choose memory world work progress computed receipt member
  exact checked_receipt_batch_checks target ctx.tables ctx.fieldFuel ctx.workerFuel choose world receipt
    (facts.receipts receipt member) history truthful (seen.trans observed)
    constructorTables message block blowup constructed c width cols w right

/-- Use the complete folded NTT execution to replay the checks of an
accepted opening in its enclosing oracle history. -/
theorem ntt_receipt_batch_checks {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M)
    (computed : (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 =
      .verification work (.done progress))
    (history : List NativeTranscript.Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2.Sublist history)
    (receipt : NativeGoldNttRelationOpenings.Receipt M) (member : receipt ∈ progress.receipts)
    (constructorTables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build constructorTables message block blowup = .ok receipt.call.source.parameters.code)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = receipt.call.source.parameters.width.val)
    (right : cols.val = 2^(receipt.call.source.parameters.numVariables.val-receipt.call.source.parameters.leftVariables.val)) :
    ReceiptBatchChecks target ctx.tables ctx.fieldFuel receipt history c width cols := by
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  have seen := facts.observed receipt member
  exact checked_receipt_batch_checks target ctx.tables ctx.fieldFuel ctx.workerFuel choose world receipt
    (facts.receipts receipt member) history truthful (seen.trans observed)
    constructorTables message block blowup constructed c width cols w right

open NativeGoldNttRelationOpenings in
/-- Each opening receives the transcript and worker memory returned by
the preceding opening. -/
def batchReceiptChain {M : Type} :
    List (Receipt M) → NativeTranscript.Transcript → M → NativeTranscript.Transcript → M → Prop
  | [], parent, memory, finalParent, finalMemory =>
      parent = finalParent ∧ memory = finalMemory
  | receipt::rest, parent, memory, finalParent, finalMemory =>
      receipt.before = parent ∧ receipt.memory = memory ∧
        batchReceiptChain rest receipt.after receipt.completion.pool.memory finalParent finalMemory

open NativeGoldNttRelationOpenings in
/-- A completed batch sequence preserves the transcript and memory handoff
and emits its individual opening observations in execution order. -/
theorem completed_batch_receipt_chain {M : Type}
    {tables : NativeGoldBlockCode.Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel workerFuel : Nat} {choose : NativeGoldBatchPcsProgram.Scheduler M}
    {world : InputIndexedOracle.World} {index : Nat} {items : List Item}
    {before : Progress M} {result : NativeGoldNttRelationOpenings.Result M}
    {observed : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result observed) :
    ∀ final : Progress M, result = .done final →
      ∃ added : List (Receipt M), final.receipts = before.receipts ++ added ∧
        batchReceiptChain added before.parent before.memory final.parent final.memory ∧
        observed = added.flatMap (fun receipt =>
          (OracleProgram.run (NativeGoldBatchPcsProgram.program
            (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2) := by
  induction trace with
  | done index before =>
      intro final same
      cases same
      exact ⟨[],by simp,⟨rfl,rfl⟩,rfl⟩
  | stopped =>
      intro final impossible
      cases impossible
  | passed index item rest before middle outcome observed result later executed advanced tail ih =>
      intro final same
      obtain ⟨added,finalRows,chain,logs⟩ := ih final same
      obtain ⟨work,completion,parent,_,_,middleAt⟩ := advance_spec before _ outcome middle advanced
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      let receipt : Receipt M := ⟨call,before.parent,before.memory,work,completion,parent⟩
      have headLog : (OracleProgram.run (NativeGoldBatchPcsProgram.program
          (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2 =
          observed := congrArg Prod.snd executed
      refine ⟨receipt::added,?_,?_,?_⟩
      · rw [finalRows,middleAt]
        simp [receipt,call,List.append_assoc]
      · rw [middleAt] at chain
        exact ⟨rfl,rfl,chain⟩
      · rw [List.flatMap_cons,headLog,logs]

open NativeGoldNttRelationOpenings in
/-- A rejected batch sequence keeps only the preceding accepted receipts.
Its final observation suffix comes from the failed opening. -/
theorem stopped_batch_receipt_chain {M : Type}
    {tables : NativeGoldBlockCode.Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel workerFuel : Nat} {choose : NativeGoldBatchPcsProgram.Scheduler M}
    {world : InputIndexedOracle.World} {index : Nat} {items : List Item}
    {before : Progress M} {result : NativeGoldNttRelationOpenings.Result M}
    {observed : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result observed) :
    ∀ (final : Progress M) (call : Call) (failed : NativeGoldBatchPcsProgram.Outcome M),
      result = .stopped final call failed →
      let last := (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (call.context tables fieldFuel final.parent) choose workerFuel final.memory) world).run
      ∃ added : List (Receipt M), final.receipts = before.receipts ++ added ∧
        batchReceiptChain added before.parent before.memory final.parent final.memory ∧
        (items[added.length]?).map (fun item =>
          (⟨index+added.length,item.1.1,query,item.1.2,item.2⟩ : Call)) = some call ∧
        last.1 = failed ∧ advance final call failed = none ∧
        observed = added.flatMap (fun receipt =>
          (OracleProgram.run (NativeGoldBatchPcsProgram.program
            (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2) ++ last.2 := by
  induction trace with
  | done =>
      intro final call failed impossible
      cases impossible
  | stopped index item rest before outcome log executed rejected =>
      intro final call failed same
      cases same
      refine ⟨[],by simp,⟨rfl,rfl⟩,rfl,congrArg Prod.fst executed,rejected,?_⟩
      simpa only [List.flatMap_nil,List.nil_append] using (congrArg Prod.snd executed).symm
  | passed index item rest before middle outcome observed result later executed advanced tail ih =>
      intro final stoppedAt failed same
      obtain ⟨added,finalRows,chain,callAt,lastAt,rejected,logs⟩ := ih final stoppedAt failed same
      obtain ⟨work,completion,parent,_,_,middleAt⟩ := advance_spec before _ outcome middle advanced
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      let receipt : Receipt M := ⟨call,before.parent,before.memory,work,completion,parent⟩
      have headLog : (OracleProgram.run (NativeGoldBatchPcsProgram.program
          (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2 =
          observed := congrArg Prod.snd executed
      refine ⟨receipt::added,?_,?_,?_,lastAt,rejected,?_⟩
      · rw [finalRows,middleAt]
        simp [receipt,call,List.append_assoc]
      · rw [middleAt] at chain
        exact ⟨rfl,rfl,chain⟩
      · simp only [List.length_cons,List.getElem?_cons_succ]
        simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using callAt
      · rw [List.flatMap_cons,headLog,logs,List.append_assoc]

open NativeGoldNttRelationOpenings in
/-- A failed accumulator opening starts with the transcript and scheduler
memory produced by the preceding successful calls, and ends their log. -/
theorem stopped_accumulator_batch_receipt_chain {M : Type}
    {tables : NativeGoldBlockCode.Tables} {fieldFuel workerFuel : Nat}
    {choose : NativeGoldBatchPcsProgram.Scheduler M} {world : InputIndexedOracle.World}
    {calls : List Call} {before : Progress M} {result : NativeGoldNttRelationOpenings.Result M}
    {observed : List NativeTranscript.Observation}
    (trace : NativeGoldAccumulatorOpenings.Trace tables fieldFuel choose workerFuel world calls before result observed) :
    ∀ (final : Progress M) (call : Call) (failed : NativeGoldBatchPcsProgram.Outcome M),
      result = .stopped final call failed →
      let last := (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (call.context tables fieldFuel final.parent) choose workerFuel final.memory) world).run
      ∃ added : List (Receipt M), final.receipts = before.receipts ++ added ∧
        batchReceiptChain added before.parent before.memory final.parent final.memory ∧
        calls[added.length]? = some call ∧
        last.1 = failed ∧ advance final call failed = none ∧
        observed = added.flatMap (fun receipt =>
          (OracleProgram.run (NativeGoldBatchPcsProgram.program
            (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2) ++ last.2 := by
  induction trace with
  | done =>
      intro final call failed impossible
      cases impossible
  | stopped call rest before outcome log executed rejected =>
      intro final selected failed same
      cases same
      refine ⟨[], by simp, ⟨rfl,rfl⟩, rfl, congrArg Prod.fst executed, rejected, ?_⟩
      simpa only [List.flatMap_nil, List.nil_append] using (congrArg Prod.snd executed).symm
  | passed call rest before middle outcome observed result later executed advanced tail ih =>
      intro final stoppedAt failed same
      obtain ⟨added, finalRows, chain, callAt, lastAt, rejected, logs⟩ := ih final stoppedAt failed same
      obtain ⟨work, completion, parent, _, _, middleAt⟩ := advance_spec before call outcome middle advanced
      let receipt : Receipt M := ⟨call,before.parent,before.memory,work,completion,parent⟩
      have headLog : (OracleProgram.run (NativeGoldBatchPcsProgram.program
          (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2 =
          observed := congrArg Prod.snd executed
      refine ⟨receipt :: added, ?_, ?_, ?_, lastAt, rejected, ?_⟩
      · rw [finalRows, middleAt]
        simp [receipt, List.append_assoc]
      · rw [middleAt] at chain
        exact ⟨rfl, rfl, chain⟩
      · simpa only [List.length_cons, List.getElem?_cons_succ] using callAt
      · rw [List.flatMap_cons, headLog, logs, List.append_assoc]

open NativeGoldNttRelationOpenings in
/-- The accumulator verifier passes the compression transcript into its
opening sequence and preserves the successful receipts through rejection. -/
theorem rejected_accumulator_batch_handoff {M : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : Progress M) (call : Call) (failed : NativeGoldBatchPcsProgram.Outcome M)
    (computed : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.stopped progress call failed)) :
    batchReceiptChain progress.receipts work.queries.compression.parent memory progress.parent progress.memory ∧
    (NativeGoldAccumulatorProgram.calls ctx work.queries)[progress.receipts.length]? = some call ∧
    (OracleProgram.run (NativeGoldBatchPcsProgram.program (call.context ctx.tables ctx.fieldFuel progress.parent)
      choose ctx.workerFuel progress.memory) world).run.1 = failed ∧ advance progress call failed = none := by
  have origin := NativeGoldAccumulatorProgram.program_origin ctx choose memory world work _ computed
  have trace := NativeGoldAccumulatorOpenings.loop_trace ctx.tables ctx.fieldFuel choose ctx.workerFuel
    (NativeGoldAccumulatorProgram.calls ctx work.queries) ⟨work.queries.compression.parent, memory, []⟩ world
  obtain ⟨added, rows, chain, callAt, lastAt, rejected, _⟩ :=
    stopped_accumulator_batch_receipt_chain trace progress call failed origin.opened
  have receipts : progress.receipts = added := by simpa only [List.nil_append] using rows
  rw [receipts]
  exact ⟨chain, callAt, lastAt, rejected⟩

open NativeGoldNttRelationOpenings in
/-- The rejected opening is the next native zip slot. Its four operands
come from that position in the source list and the original proof arrays. -/
theorem rejected_accumulator_batch_operands {M : Type}
    (ctx : NativeGoldAccumulatorProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldAccumulatorProgram.Prepared)
    (progress : Progress M) (call : Call) (failed : NativeGoldBatchPcsProgram.Outcome M)
    (computed : (OracleProgram.run (NativeGoldAccumulatorProgram.program ctx choose memory) world).run.1 =
      .verification work (.stopped progress call failed)) :
    call.index = progress.receipts.length ∧ call.index < 7 ∧
      ctx.sources.val[call.index]? = some call.source ∧
      work.queries.packed.val[call.index]? = some call.query ∧
      ctx.proof.values.val[call.index]? = some call.value ∧
      ctx.proof.openings.val[call.index]? = some call.opening := by
  have handoff := rejected_accumulator_batch_handoff ctx choose memory world work progress call failed computed
  obtain ⟨fit, selected⟩ := List.getElem?_eq_some_iff.mp handoff.2.1
  have operands := accumulator_opening_at ctx work.queries progress.receipts.length fit
  dsimp only at operands
  rw [selected] at operands
  obtain ⟨index, source, query, value, opening⟩ := operands
  have origin := NativeGoldAccumulatorProgram.program_origin ctx choose memory world work _ computed
  have counts := origin.counts
  simp only [NativeGoldAccumulatorProgram.proofCounts, Bool.and_eq_true, decide_eq_true_eq] at counts
  have listed := (List.getElem?_eq_some_iff.mp opening).1
  rw [counts.1.2] at listed
  refine ⟨index, ?_⟩
  rw [index]
  exact ⟨listed, source, query, value, opening⟩

open NativeGoldPbsRadixLoop in
/-- A rejected radix child is the next half after the accepted receipts.
The child runs with the current transcript and memory and ends the log. -/
theorem stopped_radix_receipt_prefix {M : Type} {input : Input}
    {single : NativeGoldPcsProgram.Scheduler M} {batch : NativeGoldBatchPcsProgram.Scheduler M}
    {world : InputIndexedOracle.World} {half count : Nat} {before : Progress M}
    {result : NativeGoldPbsRadixLoop.Result M} {observed : List NativeTranscript.Observation}
    (trace : Trace input single batch world half count before result observed) :
    ∀ (final : Progress M) (call : Call) (failed : NativeGoldRadixProgram.Outcome M),
      result = .stopped final call failed →
      ∃ added : List (Receipt M), ∃ lastLog,
        final.receipts = before.receipts ++ added ∧ added.length < count ∧
        prepare input (half + added.length) = some call ∧
        (OracleProgram.run (NativeGoldRadixProgram.program
          (call.context input.runtime final.parent) single batch final.memory) world).run = (failed, lastLog) ∧
        observed = added.flatMap (fun receipt =>
          (OracleProgram.run (NativeGoldRadixProgram.program
            (receipt.call.context input.runtime receipt.before) single batch receipt.memory) world).run.2) ++ lastLog := by
  induction trace with
  | done => intro final call failed impossible; cases impossible
  | unavailable => intro final call failed impossible; cases impossible
  | stopped half count before call outcome log prepared executed rejected =>
      intro final selected failed same
      cases same
      exact ⟨[], log, by simp, Nat.zero_lt_succ _, by simpa using prepared, executed, rfl⟩
  | passed half count before after call outcome log later result prepared executed advanced tail ih =>
      intro final selected failed same
      obtain ⟨added, lastLog, rows, fits, selectedAt, stoppedAt, logs⟩ := ih final selected failed same
      obtain ⟨reached, lookup, completion, _, _, afterAt⟩ := advance_spec before call outcome after advanced
      let receipt : Receipt M := ⟨call, before.parent, before.memory, reached, lookup, completion⟩
      refine ⟨receipt :: added, lastLog, ?_, by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using fits, ?_, stoppedAt, ?_⟩
      · rw [rows, afterAt]
        simp [receipt, List.append_assoc]
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 added.length] using selectedAt
      · rw [List.flatMap_cons, show (OracleProgram.run (NativeGoldRadixProgram.program
            (receipt.call.context input.runtime receipt.before) single batch receipt.memory) world).run.2 = log
            from congrArg Prod.snd executed, logs, List.append_assoc]

open NativeGoldPbsRadixLoop in
/-- The native two-half loop rejects at the half immediately following
the successful receipts. Its failed child receives the last transcript and memory. -/
theorem calibrated_radix_rejected_half {M : Type} (target : System.Platform.numBits = 64)
    (input : Input) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (world : InputIndexedOracle.World) (parent : NativeTranscript.Transcript) (memory : M)
    (progress : Progress M) (call : Call) (failed : NativeGoldRadixProgram.Outcome M)
    (computed : (OracleProgram.run (calibratedRadixLoop target input single batch 0 2 ⟨parent, memory, []⟩)
      world).run.1 = .stopped progress call failed) :
    call.half = progress.receipts.length ∧ call.half < 2 ∧
      calibratedRadixPrepare target input call.half = some call ∧
      (OracleProgram.run (NativeGoldRadixProgram.program
        (call.context input.runtime progress.parent) single batch progress.memory) world).run.1 = failed := by
  rw [calibrated_radix_loop_exact] at computed
  have trace := loop_trace input single batch 0 2 ⟨parent, memory, []⟩ world
  obtain ⟨added, log, rows, fits, selected, result, _⟩ :=
    stopped_radix_receipt_prefix trace progress call failed computed
  have chosen : prepare input added.length = some call := by simpa only [Nat.zero_add] using selected
  have atHalf := (prepare_spec input added.length call chosen).1
  have receipts : progress.receipts = added := by simpa only [List.nil_append] using rows
  refine ⟨atHalf.trans (congrArg List.length receipts).symm, atHalf.symm ▸ fits, ?_, congrArg Prod.fst result⟩
  rw [calibrated_radix_prepare_exact, atHalf]
  exact chosen

open NativeGoldNttRelationOpenings in
/-- A stopped NTT child rejects at the coefficient opening or at the
evaluation opening after exactly one accepted coefficient receipt. -/
theorem rejected_ntt_batch_handoff {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : Progress M) (call : Call) (failed : NativeGoldBatchPcsProgram.Outcome M)
    (computed : (OracleProgram.run (calibratedNttChild target ctx choose memory) world).run.1 =
      .verification work (.stopped progress call failed)) :
    (call = ⟨0,ctx.coefficients,work.obligations.queries,work.obligations.coefficients,ctx.proof.coefficientOpening⟩ ∧
      progress.receipts = [] ∧ progress.parent = work.compression.parent ∧ progress.memory = memory) ∨
    (call = ⟨1,ctx.evaluations,work.obligations.queries,work.obligations.evaluations,ctx.proof.evaluationOpening⟩ ∧
      ∃ first : Receipt M, progress.receipts = [first] ∧
        first.before = work.compression.parent ∧ first.memory = memory ∧
        progress.parent = first.after ∧ progress.memory = first.completion.pool.memory) := by
  rw [calibrated_ntt_child_exact] at computed
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work _ computed
  have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel
    choose ctx.workerFuel 0 (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  obtain ⟨added,rows,chain,callAt,_,_,_⟩ := stopped_batch_receipt_chain trace progress call failed origin.opened
  simp only [List.nil_append] at rows
  cases added with
  | nil =>
      refine Or.inl ⟨?_,rows,chain.1.symm,chain.2.symm⟩
      exact (Option.some.inj callAt).symm
  | cons first tail =>
      cases tail with
      | nil =>
          refine Or.inr ⟨?_,first,rows,chain.1,chain.2.1,chain.2.2.1.symm,chain.2.2.2.symm⟩
          exact (Option.some.inj callAt).symm
      | cons _ _ =>
          simp [NativeGoldNttRelationProgram.items] at callAt

open NativeGoldNttRelationOpenings in
/-- The accepted NTT child's evaluation batch starts from the coefficient
batch's returned transcript and worker memory. -/
theorem accepted_ntt_batch_handoff {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : Progress M)
    (computed : (OracleProgram.run (calibratedNttChild target ctx choose memory) world).run.1 =
      .verification work (.done progress)) :
    ∃ coefficients evaluations : Receipt M, progress.receipts = [coefficients,evaluations] ∧
      coefficients.call.index = 0 ∧ evaluations.call.index = 1 ∧
      coefficients.before = work.compression.parent ∧ coefficients.memory = memory ∧
      evaluations.before = coefficients.after ∧ evaluations.memory = coefficients.completion.pool.memory ∧
      progress.parent = evaluations.after ∧ progress.memory = evaluations.completion.pool.memory := by
  rw [calibrated_ntt_child_exact] at computed
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel
    choose ctx.workerFuel 0 (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  obtain ⟨added,rows,chain,_⟩ := completed_batch_receipt_chain trace progress facts.origin.opened
  have size := NativeGoldNttRelationProgram.initialized_two ctx choose memory world work progress computed
  simp only [List.nil_append] at rows
  rw [rows] at size
  obtain ⟨coefficients,evaluations,ordered⟩ : ∃ a b : Receipt M, added = [a,b] := by
    cases added with
    | nil => simp at size
    | cons a rest =>
        cases rest with
        | nil => simp at size
        | cons b rest =>
            cases rest with
            | nil => exact ⟨a,b,rfl⟩
            | cons _ _ => simp at size
  have calls := facts.calls
  rw [rows,ordered] at calls
  simp only [List.map_cons,List.map_nil,List.cons.injEq, and_true] at calls
  rw [ordered] at chain
  exact ⟨coefficients,evaluations,rows.trans ordered,congrArg Call.index calls.1,
    congrArg Call.index calls.2,chain.1,chain.2.1,chain.2.2.1,chain.2.2.2.1,
    chain.2.2.2.2.1.symm,chain.2.2.2.2.2.symm⟩

/-- In the accepted NTT child, the coefficient and evaluation receipts
use the same prepared query and the corresponding extracted response buffers. -/
theorem ntt_receipt_native_response_inputs {M : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M)
    (computed : (OracleProgram.run (calibratedNttChild target ctx choose memory) world).run.1 =
      .verification work (.done progress))
    (receipt : NativeGoldNttRelationOpenings.Receipt M) (member : receipt ∈ progress.receipts)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (widthValue : width.val = ctx.shape.width.val)
    (matrices : ∀ pair ∈ work.compression.pairs, NativeGoldMatrix.validate pair.zero width.val = true ∧
      NativeGoldMatrix.validate pair.one width.val = true)
    (co ev : List (Slice Std.U64))
    (coefficients : List.Forall₂ (fun input row => input.val.map wireWord = row.val) co ctx.proof.coefficients.val)
    (evaluations : List.Forall₂ (fun input row => input.val.map wireWord = row.val) ev ctx.proof.evaluations.val) :
    let exactResponse := fun (input : Slice Std.U64) (response : NativeLookupRequestWire.Row) => ∃ output,
      packedBufferSuffix copy width input (packedQueryWords work.compression.pairs) = ok output ∧
        output.val.map wireWord = response.val
    receipt.call.query = work.obligations.queries ∧
      ((receipt.call.index = 0 ∧ List.Forall₂ exactResponse co receipt.call.value.val) ∨
       (receipt.call.index = 1 ∧ List.Forall₂ exactResponse ev receipt.call.value.val)) := by
  rw [calibrated_ntt_child_exact] at computed
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  have prepared : calibratedNttPrepare target ctx.shape ctx.proof work.points work.compression.pairs =
      some work.obligations := by
    rw [calibrated_ntt_prepare_exact]
    exact facts.obligations
  obtain ⟨coValues,evValues⟩ := prepared_ntt_native_responses target ctx.shape ctx.proof work.points
    work.compression.pairs work.obligations prepared copy width widthValue matrices
    co ev coefficients evaluations
  have callMember : receipt.call ∈ progress.receipts.map NativeGoldNttRelationOpenings.Receipt.call :=
    List.mem_map.mpr ⟨receipt,member,rfl⟩
  rw [facts.calls] at callMember
  simp only [List.mem_cons,List.not_mem_nil,or_false] at callMember
  rcases callMember with first | second
  · rw [first]
    exact ⟨rfl,Or.inl ⟨rfl,coValues⟩⟩
  · rw [second]
    exact ⟨rfl,Or.inr ⟨rfl,evValues⟩⟩

/-- Chronological sibling completions preserve each worker's local order. -/
inductive CallbackMerge {J : Type} : List J → List J → List J → Prop where
  | empty : CallbackMerge [] [] []
  | left {a b log} (j : J) (rest : CallbackMerge a b log) :
      CallbackMerge (j :: a) b (j :: log)
  | right {a b log} (j : J) (rest : CallbackMerge a b log) :
      CallbackMerge a (j :: b) (j :: log)

private theorem CallbackMerge.perm {J : Type} {a b log : List J}
    (merge : CallbackMerge a b log) : log.Perm (a ++ b) := by
  induction merge with
  | empty => exact .nil
  | left j rest ih => exact ih.cons j
  | right j rest ih => exact (ih.cons j).trans List.perm_middle.symm

/-- Read completions in time order across independently scheduled folders. -/
inductive RayonDrive.CallbackOrder {J E : Type} : RayonDrive J E → List J → Prop where
  | folder (taken : List (J × Flow E)) (rest : List J) :
      CallbackOrder (.folder taken rest) (taken.map Prod.fst)
  | split {a b left right log} (l : CallbackOrder a left) (r : CallbackOrder b right)
      (merge : CallbackMerge left right log) : CallbackOrder (.split a b) log

theorem rayon_callback_order_completed {J E : Type} {d : RayonDrive J E} {log : List J}
    (order : d.CallbackOrder log) : log.Perm (d.completed.map Prod.fst) := by
  induction order with
  | folder => exact .refl _
  | split l r merge hl hr =>
    simpa only [RayonDrive.completed,List.map_append] using merge.perm.trans (hl.append hr)

/-- A finished successful drive accounts for every assigned job exactly once
in chronological order, including jobs with identical values. -/
theorem rayon_callback_order_perm {J E : Type} {jobs log : List J} {flag : Bool}
    {d : RayonDrive J E} (run : RayonRun jobs flag d) (done : d.finished flag)
    (success : d.reduction.run = ok (.Continue ())) (order : d.CallbackOrder log) :
    log.Perm jobs := by
  have perm := rayon_callback_order_completed order
  simpa [rayon_run_success jobs flag d run done success,List.map_map,Function.comp_def] using perm

/-- A failed Rayon reduction over enumerated jobs gives a nonempty schedule
with no repeated slots, including when cancellation leaves jobs outstanding. -/
theorem rayon_failed_callback_slots {E : Type} {count : Nat} {flag : Bool}
    (drive : RayonDrive (Fin count) E) (run : RayonRun (List.finRange count) flag drive)
    (err : E) (failure : drive.reduction.run = ok (.Break err))
    {slots : List (Fin count)} (order : drive.CallbackOrder slots) :
    slots.Nodup ∧ slots ≠ [] ∧ slots.length ≤ count := by
  obtain ⟨within, slot, reported⟩ := rayon_run_failure drive run err failure
  have perm := rayon_callback_order_completed order
  have distinct := (List.nodup_finRange count).sublist within
  have present : slot ∈ slots :=
    perm.mem_iff.mpr (List.mem_map.mpr ⟨(slot, Flow.Break err), reported, rfl⟩)
  refine ⟨perm.nodup_iff.mpr distinct, ?_, ?_⟩
  · intro empty
    rw [empty] at present
    exact List.not_mem_nil present
  · simpa only [perm.length_eq, List.length_finRange] using within.length_le

/-- When the completed Rayon callbacks each fail their first leaf hash,
the serial observation model rejects at the same opening with that order. -/
theorem recorded_rayon_single_leaf_mismatch {E : Type}
    (ctx : NativeGoldPcsExecution.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (OracleProgram.run ctx.prefix world).run.1 = .prepared work)
    (drive : RayonDrive (Fin work.jobs.length) E)
    (flag : Bool) (run : RayonRun (List.finRange work.jobs.length) flag drive)
    (err : E) (failure : drive.reduction.run = ok (.Break err))
    (slots : List (Fin work.jobs.length)) (order : drive.CallbackOrder slots)
    (fuel : Nat) (enough : work.jobs.length ≤ fuel)
    (mismatch : ∀ slot ∈ slots,
      let column := (work.jobs.get slot).column
      ∃ (leaf : NativeRootMessage.Digest) (siblings : List.Vector NativeRootMessage.Digest work.geometry.height),
        NativeGoldColumnAuthentication.decodePath work.geometry.height column.path.val = some (leaf, siblings) ∧
        InputIndexedOracle.sha512 world (NativeGoldColumnAuthentication.leafInput column.values) ≠ leaf) :
    let execution := (OracleProgram.run
      (NativeGoldPcsProgram.program ctx recordedSingleScheduler fuel slots) world).run
    (match execution.1 with
     | .completed _ completion => completion.status = .columns
     | _ => False) ∧
      execution.2 = (OracleProgram.run ctx.prefix world).run.2 ++ slots.map (fun slot =>
        let input := NativeGoldColumnAuthentication.leafInput (work.jobs.get slot).column.values
        .hash input (List.ofFn (InputIndexedOracle.sha512 world input))) := by
  obtain ⟨distinct, nonempty, size⟩ := rayon_failed_callback_slots drive run err failure order
  have verdict := recorded_single_leaf_mismatch ctx world work prepared slots distinct nonempty
    (fuel - slots.length) mismatch
  simpa only [Nat.sub_add_cancel (size.trans enough)] using verdict

theorem rayon_checked_zip_success {E : Type} (indices : List Nat) (columns : List NativeGoldColumnAuthentication.Column)
    (jobs : List NativeGoldColumnWorker.Job) (flag : Bool) (drive : RayonDrive NativeGoldColumnWorker.Job E)
    (attached : NativeGoldPcsWorkers.attach indices columns = some jobs) (run : RayonRun jobs flag drive)
    (done : drive.finished flag) (success : drive.reduction.run = ok (.Continue ())) :
    drive.completed.map (fun p => (p.1.index,p.1.column,p.2)) =
      (indices.zip columns).map (fun p => (p.1,p.2,Flow.Continue ())) := by
  obtain ⟨idx,col⟩ := NativeGoldPcsWorkers.attach_spec _ _ _ attached
  rw [rayon_run_success jobs flag drive run done success,← idx,← col]
  clear attached run done success idx col
  induction jobs with
  | nil => rfl
  | cons j js ih => exact congrArg ((j.index,j.column,Flow.Continue ()) :: ·) ih

/-- Connecting the prepared batch to the checked Rayon drive gives the
exact successful callbacks in the producer order of the pinned Rust zip. -/
theorem rayon_prepared_batch_success {E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (flag : Bool) (drive : RayonDrive NativeGoldColumnWorker.Job E)
    (run : RayonRun work.jobs flag drive) (finished : drive.finished flag)
    (success : drive.reduction.run = ok (.Continue ())) :
    drive.completed =
      (ctx.opening.columns.val.zip work.sample.indices).map
        (fun pair => ((⟨pair.2, pair.1⟩ : NativeGoldColumnWorker.Job), Flow.Continue ())) := by
  simp only [rayon_run_success work.jobs flag drive run finished success,
    (batch_prepared_column_dispatch target ctx world work prepared).2, List.map_map, Function.comp_def]

/-- A failed prepared batch can complete only jobs from the Rust zip,
and the reported error belongs to one of those column callbacks. -/
theorem rayon_prepared_batch_failure {E : Type} (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (flag : Bool) (drive : RayonDrive NativeGoldColumnWorker.Job E)
    (run : RayonRun work.jobs flag drive) (err : E)
    (failure : drive.reduction.run = ok (.Break err)) :
    (drive.completed.map Prod.fst).Sublist
      ((ctx.opening.columns.val.zip work.sample.indices).map
        (fun pair => (⟨pair.2, pair.1⟩ : NativeGoldColumnWorker.Job))) ∧
    ∃ column index, (column, index) ∈ ctx.opening.columns.val.zip work.sample.indices ∧
      ((⟨index, column⟩ : NativeGoldColumnWorker.Job), Flow.Break err) ∈ drive.completed := by
  obtain ⟨completed, job, reported⟩ := rayon_run_failure drive run err failure
  have dispatch := (batch_prepared_column_dispatch target ctx world work prepared).2
  have assigned : job ∈ work.jobs :=
    completed.subset (List.mem_map.mpr ⟨(job, Flow.Break err), reported, rfl⟩)
  rw [dispatch] at completed assigned
  obtain ⟨⟨column, index⟩, pair, rfl⟩ := List.mem_map.mp assigned
  exact ⟨completed, column, index, pair, reported⟩

/-- A producer split preserves the global enumeration interval and assigns
the right child the first row after the left child. -/
theorem encoder_enum_split_exact (offset index len : Std.Usize)
    (inside : index.val ≤ len.val) (fits : offset.val+len.val ≤ Usize.max) :
    ∃ middle stop, statement.encoder_enum_split offset index = ok middle ∧
      statement.encoder_enum_end offset len = ok stop ∧
      middle.val = offset.val+index.val ∧ stop.val = offset.val+len.val ∧
      middle.val+(len.val-index.val) = stop.val := by
  obtain ⟨middle,mid,valMid⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := offset) (y := index) (by omega))
  obtain ⟨stop,endRun,valStop⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := offset) (y := len) fits)
  exact ⟨middle,stop,mid,endRun,valMid,valStop,by omega⟩

/-- The locked Rayon producer splits at a row boundary and restores
length-preserving results in the original left-to-right order. -/
theorem split_encoder_rows_exact {T : Type} (buffer : Slice T) (index width : Std.Usize)
    (fits : index.val*width.val ≤ buffer.length) :
    ∃ (left right : Slice T) (back : Slice T × Slice T → Slice T),
      statement.split_encoder_rows buffer index width = ok ((left,right),back) ∧
      left.val = buffer.val.take (index.val*width.val) ∧
      right.val = buffer.val.drop (index.val*width.val) ∧
      ∀ a b : Slice T, a.length = index.val*width.val →
        b.length = buffer.length-index.val*width.val →
        (back (a,b)).val = a.val ++ b.val ∧ (back (a,b)).length = buffer.length := by
  have cap : buffer.length ≤ Usize.max := buffer.length_ineq
  obtain ⟨boundary,mul,value⟩ := WP.spec_imp_exists (Usize.mul_spec (x := index) (y := width) (by omega))
  obtain ⟨⟨⟨left,right⟩,back⟩,split,_,_,first,last,restore⟩ :=
    WP.spec_imp_exists (core.slice.Slice.split_at_mut.spec buffer boundary (value ▸ fits))
  refine ⟨left,right,back,by simp only [statement.split_encoder_rows,mul,split,bind_tc_ok],?_,?_,?_⟩
  · simpa only [value] using first
  · simpa only [value] using last
  · simpa only [value] using restore

/-- Slice-level interpretation of the iterator constructor's prefix and
remainder split. -/
def encoderChunkInit {T : Type} (buffer : Slice T) (width : Std.Usize) :
    Result ((Slice T × Slice T) × (Slice T × Slice T → Slice T)) := do
  let rem ← buffer.len % width
  let boundary ← buffer.len - rem
  core.slice.Slice.split_at_mut buffer boundary

theorem encoder_chunk_init_exact {T : Type} (buffer : Slice T) (width : Std.Usize)
    (positive : 0 < width.val) (count : Nat) (extent : buffer.length = count*width.val) :
    ∃ (front rest : Slice T) (back : Slice T × Slice T → Slice T),
      encoderChunkInit buffer width = ok ((front,rest),back) ∧
      front.val = buffer.val ∧ rest.val = [] ∧
      ∀ out : Slice T, out.length = buffer.length →
        (back (out,rest)).val = out.val ∧ (back (out,rest)).length = buffer.length := by
  obtain ⟨rem,runsRem,remVal⟩ := WP.spec_imp_exists
    (UScalar.rem_spec buffer.len (y := width) (Nat.ne_of_gt positive))
  have zero : rem.val = 0 := by rw [remVal,Slice.len_val,extent,Nat.mul_mod_left]
  obtain ⟨boundary,runsSub,prefixVal,_⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := buffer.len) (y := rem) (by rw [zero]; exact Nat.zero_le _))
  rw [zero,Nat.sub_zero,Slice.len_val] at prefixVal
  obtain ⟨⟨⟨front,rest⟩,back⟩,split,_,_,first,last,restore⟩ :=
    WP.spec_imp_exists (core.slice.Slice.split_at_mut.spec buffer boundary prefixVal.le)
  have restEmpty : rest.val = [] := by simpa [prefixVal,Slice.length] using last
  refine ⟨front,rest,back,by simp only [encoderChunkInit,runsRem,runsSub,split,bind_tc_ok],?_,restEmpty,?_⟩
  · simpa [prefixVal,Slice.length] using first
  · intro out length
    obtain ⟨words,size⟩ := restore out rest (length.trans prefixVal.symm)
      (by simp [prefixVal,Slice.length,restEmpty])
    exact ⟨by simpa [restEmpty] using words,size⟩

/-- Slice-level interpretation of the standard iterator's checked split.
The backward function restores both the yielded chunk and the iterator tail. -/
def encoderChunkNext {T : Type} (buffer : Slice T) (width : Std.Usize) :
    Result (Option ((Slice T × Slice T) × (Slice T × Slice T → Slice T))) :=
  if width.val ≤ buffer.length then do
    let split ← core.slice.Slice.split_at_mut buffer width
    ok (some split)
  else ok none

theorem encoder_chunk_next_short {T : Type} (buffer : Slice T) (width : Std.Usize)
    (short : buffer.length < width.val) :
    encoderChunkNext buffer width = ok none := by
  simp [encoderChunkNext,Nat.not_le_of_lt short]

theorem encoder_chunk_next_exact {T : Type} (buffer : Slice T) (width : Std.Usize)
    (fits : width.val ≤ buffer.length) :
    ∃ (head tail : Slice T) (back : Slice T × Slice T → Slice T),
      encoderChunkNext buffer width = ok (some ((head,tail),back)) ∧
      head.val = buffer.val.take width.val ∧ tail.val = buffer.val.drop width.val ∧
      ∀ a b : Slice T, a.length = width.val → b.length = buffer.length-width.val →
        (back (a,b)).val = a.val ++ b.val ∧ (back (a,b)).length = buffer.length := by
  obtain ⟨⟨⟨head,tail⟩,back⟩,split,_,_,first,last,restore⟩ :=
    WP.spec_imp_exists (core.slice.Slice.split_at_mut.spec buffer width fits)
  exact ⟨head,tail,back,by simp only [encoderChunkNext,ite_eq_left fits,split,bind_tc_ok],first,last,restore⟩

/-- Process a producer leaf one row at a time, returning each mutable
row borrow to the original slice after the callback. -/
def encodeRowSegment {T : Type} (width : Std.Usize)
    (encode : Nat → Slice T → Result (Slice T)) : Nat → Nat → Slice T → Result (Slice T)
  | _, 0, buffer => do
    let next ← encoderChunkNext buffer width
    match next with
    | none => ok buffer
    | some _ => fail .arrayOutOfBounds
  | base, count+1, buffer => do
    let next ← encoderChunkNext buffer width
    match next with
    | none => fail .arrayOutOfBounds
    | some ((head,tail),back) =>
      let first ← encode base head
      let rest ← encodeRowSegment width encode (base+1) count tail
      ok (back (first,rest))

/-- Success and exact output for each row callback suffice for a whole
leaf segment, including an empty segment. -/
theorem encode_row_segment_exact {T : Type} (width : Std.Usize) (positive : 0 < width.val)
    (encode : Nat → Slice T → Result (Slice T)) (output : Nat → List T)
    (base count : Nat) (buffer : Slice T) (extent : buffer.length = count*width.val)
    (each : ∀ i, base ≤ i → i < base+count → ∀ row : Slice T, row.length = width.val →
      ∃ out, encode i row = ok out ∧ out.length = row.length ∧ out.val = output i) :
    ∃ out, encodeRowSegment width encode base count buffer = ok out ∧ out.length = buffer.length ∧
      out.val = (List.range count).flatMap (fun i => output (base+i)) := by
  induction count generalizing base buffer with
  | zero =>
    have empty : buffer.length = 0 := by simpa using extent
    have stopped := encoder_chunk_next_short buffer width (empty.symm ▸ positive)
    refine ⟨buffer,by simp only [encodeRowSegment,stopped,bind_tc_ok],rfl,?_⟩
    exact List.length_eq_zero_iff.mp empty
  | succ count ih =>
    have room : width.val ≤ buffer.length := by rw [extent,Nat.succ_mul]; omega
    obtain ⟨head,tail,back,split,first,last,restore⟩ := encoder_chunk_next_exact buffer width room
    have lenH : head.length = width.val := by
      change head.val.length = _
      rw [first,List.length_take,Nat.min_eq_left room]
    have lenT : tail.length = count*width.val := by
      change tail.val.length = _
      rw [last,List.length_drop]
      change buffer.length - width.val = _
      rw [extent,Nat.succ_mul,Nat.add_sub_cancel]
    obtain ⟨outH,runH,sizeH,wordsH⟩ := each base (by omega) (by omega) head lenH
    obtain ⟨outT,runT,sizeT,wordsT⟩ := ih (base+1) tail lenT
      (fun i lo hi => each i (by omega) (by omega))
    obtain ⟨words,size⟩ := restore outH outT (sizeH.trans lenH)
      (by rw [sizeT,lenT,extent,Nat.succ_mul,Nat.add_sub_cancel])
    refine ⟨back (outH,outT),by simp only [encodeRowSegment,split,runH,runT,bind_tc_ok],size,?_⟩
    rw [words,wordsH,wordsT,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp [Nat.add_assoc,Nat.add_comm 1]

/-- Initialize the leaf iterator, traverse its whole prefix, and return its
mutable borrow to the producer. -/
def encodeRowLeaf {T : Type} (width : Std.Usize)
    (encode : Nat → Slice T → Result (Slice T))
    (base count : Nat) (buffer : Slice T) : Result (Slice T) := do
  let ((front,rest),back) ← encoderChunkInit buffer width
  let out ← encodeRowSegment width encode base count front
  ok (back (out,rest))

theorem encode_row_leaf_exact {T : Type} (width : Std.Usize) (positive : 0 < width.val)
    (encode : Nat → Slice T → Result (Slice T)) (output : Nat → List T)
    (base count : Nat) (buffer : Slice T) (extent : buffer.length = count*width.val)
    (each : ∀ i, base ≤ i → i < base+count → ∀ row : Slice T, row.length = width.val →
      ∃ out, encode i row = ok out ∧ out.length = row.length ∧ out.val = output i) :
    ∃ out, encodeRowLeaf width encode base count buffer = ok out ∧ out.length = buffer.length ∧
      out.val = (List.range count).flatMap (fun i => output (base+i)) := by
  obtain ⟨front,rest,back,init,first,_,restore⟩ := encoder_chunk_init_exact buffer width positive count extent
  have length : front.length = buffer.length := congrArg List.length first
  obtain ⟨out,run,size,words⟩ :=
    encode_row_segment_exact width positive encode output base count front (length.trans extent) each
  obtain ⟨restored,physical⟩ := restore out (size.trans length)
  exact ⟨back (out,rest),by simp only [encodeRowLeaf,init,run,bind_tc_ok],physical,restored.trans words⟩

/-- A producer tree divides its assigned row count at each native split. -/
inductive EncoderRowTree : Nat → Type where
  | leaf (count : Nat) : EncoderRowTree count
  | split {left right : Nat} (index : Std.Usize) (atLeft : index.val = left)
      (a : EncoderRowTree left) (b : EncoderRowTree right) : EncoderRowTree (left+right)

/-- The split decisions of an infallible indexed Rayon drive. The
scheduler chooses whether to split, while the bridge chooses the boundary. -/
inductive RayonEncoderSchedule where
  | leaf
  | split (left right : RayonEncoderSchedule)

/-- Compile the bridge decisions using the pinned helper's midpoint and
right-hand length. -/
def RayonEncoderSchedule.rowTree (schedule : RayonEncoderSchedule) (count : Nat)
    (fits : count ≤ Usize.max) : EncoderRowTree count :=
  match schedule with
  | .leaf => .leaf count
  | .split left right =>
    let mid := count / 2
    have midFits : mid ≤ count := Nat.div_le_self _ _
    have rightFits : count-mid ≤ count := Nat.sub_le _ _
    have machine : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
    let index := Usize.ofNatCore mid (machine ▸ Nat.lt_succ_of_le (midFits.trans fits))
    have length : mid+(count-mid) = count := Nat.add_sub_of_le midFits
    length ▸ .split index (Usize.ofNatCore_val_eq _)
      (left.rowTree mid (midFits.trans fits)) (right.rowTree (count-mid) (rightFits.trans fits))

def EncoderRowTree.run {T : Type} (width : Std.Usize)
    (encode : Nat → Nat → Slice T → Result (Slice T)) {count : Nat}
    (tree : EncoderRowTree count) (base : Std.Usize) (buffer : Slice T) : Result (Slice T) :=
  match tree with
  | .leaf count => encode base.val count buffer
  | .split index _ a b => do
    let ((left,right),back) ← statement.split_encoder_rows buffer index width
    let outL ← a.run width encode base left
    let middle ← statement.encoder_enum_split base index
    let outR ← b.run width encode middle right
    ok (back (outL,outR))

/-- Every producer split keeps its two encoder segments in their original
order when the completed leaf buffers are restored. -/
theorem encoder_row_tree_exact {T : Type} (width : Std.Usize)
    (encode : Nat → Nat → Slice T → Result (Slice T)) (output : Nat → List T)
    (first stop : Nat)
    (leaf : ∀ base count (buffer : Slice T), first ≤ base → base+count ≤ stop → buffer.length = count*width.val →
      ∃ out, encode base count buffer = ok out ∧ out.length = buffer.length ∧
        out.val = (List.range count).flatMap (fun i => output (base+i)))
    {count : Nat} (tree : EncoderRowTree count) (base : Std.Usize) (buffer : Slice T)
    (extent : buffer.length = count*width.val) (fits : base.val+count ≤ Usize.max)
    (lo : first ≤ base.val) (hi : base.val+count ≤ stop) :
    ∃ out, tree.run width encode base buffer = ok out ∧ out.length = buffer.length ∧
      out.val = (List.range count).flatMap (fun i => output (base.val+i)) := by
  induction tree generalizing base buffer with
  | leaf count => exact leaf base.val count buffer lo hi extent
  | @split n m index atLeft a b ihA ihB =>
    have room : index.val*width.val ≤ buffer.length := by rw [atLeft,extent,Nat.add_mul]; omega
    obtain ⟨left,right,back,split,first,last,restore⟩ := split_encoder_rows_exact buffer index width room
    have lenL : left.length = n*width.val := by
      change left.val.length = _
      rw [first,List.length_take,atLeft,Nat.min_eq_left (atLeft ▸ room)]
    have lenR : right.length = m*width.val := by
      change right.val.length = _
      rw [last,List.length_drop,atLeft]
      change buffer.length - _ = _
      rw [extent,Nat.add_mul,Nat.add_sub_cancel_left]
    obtain ⟨middle,offset,mid⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := base) (y := index) (by omega))
    have next : statement.encoder_enum_split base index = ok middle := offset
    obtain ⟨outL,runL,sizeL,wordsL⟩ := ihA base left lenL (by omega) lo (by omega)
    obtain ⟨outR,runR,sizeR,wordsR⟩ := ihB middle right lenR (by omega) (by omega) (by omega)
    obtain ⟨words,size⟩ := restore outL outR (by rw [sizeL,lenL,atLeft])
      (by rw [sizeR,lenR,extent,atLeft,Nat.add_mul,Nat.add_sub_cancel_left])
    refine ⟨back (outL,outR),by simp only [EncoderRowTree.run,split,runL,next,runR,bind_tc_ok],size,?_⟩
    rw [words,wordsL,wordsR,mid,atLeft,List.range_add,List.flatMap_append,List.flatMap_map]
    simp only [Nat.add_assoc]

/-- Composing native producer splits with the row-by-row leaf traversal
returns the encoder outputs in physical row order for every split tree. -/
theorem encoder_row_tree_callbacks_exact {T : Type} (width : Std.Usize) (positive : 0 < width.val)
    (encode : Nat → Slice T → Result (Slice T)) (output : Nat → List T)
    {count : Nat} (tree : EncoderRowTree count) (base : Std.Usize) (buffer : Slice T)
    (extent : buffer.length = count*width.val) (fits : base.val+count ≤ Usize.max)
    (each : ∀ i, base.val ≤ i → i < base.val+count → ∀ row : Slice T, row.length = width.val →
      ∃ out, encode i row = ok out ∧ out.length = row.length ∧ out.val = output i) :
    ∃ out, tree.run width (encodeRowLeaf width encode) base buffer = ok out ∧
      out.length = buffer.length ∧
      out.val = (List.range count).flatMap (fun i => output (base.val+i)) :=
  encoder_row_tree_exact width (encodeRowLeaf width encode) output base.val (base.val+count)
    (fun start len slice lo hi size => encode_row_leaf_exact width positive encode output start len slice size
      (fun i inStart inEnd => each i (by omega) (by omega))) tree base buffer extent fits (by omega) (by omega)

/-- Read the physical address of a row component from a flattened range of
fixed-length encoder outputs. -/
theorem encoded_range_flat_read {T : Type} (output : Nat → List T) (count stride : Nat)
    (uniform : ∀ r < count, (output r).length = stride)
    (r : Fin count) (offset : Nat) (inside : offset < stride) :
    ((List.range count).flatMap output)[r.val*stride+offset]? = (output r.val)[offset]? := by
  have uniformRows : ∀ row ∈ (List.range count).map output, row.length = stride := by
    intro row member
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
    exact uniform i (List.mem_range.mp hi)
  have hr : r.val < ((List.range count).map output).length := by simp
  have read := encoded_rows_flat_read _ stride uniformRows r.val hr offset inside
  simpa only [List.flatMap_def,List.getElem_map,List.getElem_range] using read

/-- The indexed row callback used by the calibrated encoder drive. -/
def calibratedEncoderCallback (domain : CalibratedNttSize) (eight : Bool)
    (n width bits block : Std.Usize) (rightCount : Nat)
    (values scratch : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (fits : 2^bits.val*width.val ≤ Usize.max) (limit : rightCount ≤ 2^UScalarTy.Usize.numBits)
    (i : Nat) (row : Slice Std.U64) : Result (Slice Std.U64) := do
  let count := 2^bits.val*width.val
    if hi : i < count then
      let index := Usize.ofNatCore i (hi.trans_le (by
        have maxSize : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
        exact maxSize ▸ fits.trans (Nat.le_succ _)))
      let (l,c) ← statement.encoder_coordinates index width
      let input ← (List.finRange rightCount).mapM (fun right =>
        statement.encoder_read copy values width l
          (Usize.ofNatCore right.val (right.isLt.trans_le limit)) bits c)
      if fit : input.length ≤ Usize.max then
        encodeFlatLanes (fun component => encodeFlatLane domain eight n component
          ⟨⟨input,fit⟩,block⟩ copy scratch) (encoderLanes block) row
      else fail .arrayOutOfBounds
    else fail .arrayOutOfBounds

/-- The calibrated encoder drive, with native row indexing and one
length-preserving callback for each mutable row. -/
def calibratedEncoderRun (domain : CalibratedNttSize) (eight : Bool)
    (n width bits block stride : Std.Usize) (rightCount : Nat)
    (values scratch buffer : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (schedule : RayonEncoderSchedule)
    (fits : 2^bits.val*width.val ≤ Usize.max)
    (limit : rightCount ≤ 2^UScalarTy.Usize.numBits) : Result (Slice Std.U64) :=
  let count := 2^bits.val*width.val
  let encode := calibratedEncoderCallback domain eight n width bits block rightCount values scratch copy fits limit
  (schedule.rowTree count fits).run stride (encodeRowLeaf stride encode) 0#usize buffer

open FormalProof4FHE.HasteBoots NativeFields NativeFieldRepresentation in
/-- Every split tree for the full encoder allocation writes the calibrated
raw evaluations in physical row order. -/
theorem calibrated_encoder_row_tree_exact (domain : CalibratedNttSize) (eight : Bool)
    (n rowCount width bits block stride : Std.Usize) (rightCount : Nat)
    (values scratch buffer : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (valid : bits.val < UScalarTy.Usize.numBits)
    (shape : rowCount.val = rightCount*2^bits.val) (tableExtent : values.length = rowCount.val*width.val)
    (table : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = table left right lane)
    (size : n.val = 2^domain.log) (room : rightCount ≤ 2^domain.log * block.val)
    (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (rowStride : stride.val = 2^domain.log * block.val) (positiveStride : 0 < stride.val)
    (schedule : RayonEncoderSchedule)
    (extent : buffer.length = (2^bits.val*width.val)*stride.val)
    (fits : 2^bits.val*width.val ≤ Usize.max) :
    let count := 2^bits.val*width.val
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    let output := fun i =>
      if hi : i < count then
        have positive : 0 < width.val := by
          by_contra zero
          have w : width.val = 0 := by omega
          simp [count,w] at hi
        let left : Fin (2^bits.val) := ⟨i/width.val,(Nat.div_lt_iff_lt_mul positive).mpr hi⟩
        let lane : Fin width.val := ⟨i%width.val,Nat.mod_lt _ positive⟩
        let input := List.ofFn (fun right => table left right lane)
        calibratedRowWords domain.log block.val input
      else []
    ∃ out, calibratedEncoderRun domain eight n width bits block stride rightCount values scratch buffer copy
        schedule fits limit = ok out ∧
      out.length = buffer.length ∧ out.val = (List.range count).flatMap output ∧
      ∀ (left : Fin (2^bits.val)) (lane : Fin width.val) (offset : Nat), offset < stride.val →
        out.val[(left.val*width.val+lane.val)*stride.val+offset]? =
          (calibratedRowWords domain.log block.val (List.ofFn (fun right => table left right lane)))[offset]? := by
  intro count limit output
  let encode := calibratedEncoderCallback domain eight n width bits block rightCount values scratch copy fits limit
  have capacity : (0#usize : Std.Usize).val+count ≤ Usize.max := by simpa using fits
  have each : ∀ i, (0#usize : Std.Usize).val ≤ i → i < (0#usize : Std.Usize).val+count →
      ∀ row : Slice Std.U64, row.length = stride.val →
        ∃ out, encode i row = ok out ∧ out.length = row.length ∧ out.val = output i := by
    intro i _ inside row rowSize
    have hi : i < count := by simpa using inside
    let index := Usize.ofNatCore i (hi.trans_le (by
          have maxSize : Usize.max+1 = 2^UScalarTy.Usize.numBits := by scalar_tac
          exact maxSize ▸ fits.trans (Nat.le_succ _)))
    have indexVal : index.val = i := Usize.ofNatCore_val_eq _
    obtain ⟨left,lane,out,address,run,length,words⟩ := encode_indexed_row_raw_words domain eight n
      index rowCount width bits block rightCount values scratch row copy valid (indexVal.symm ▸ hi)
      shape tableExtent table cells size room initial (rowSize.trans rowStride)
    have positive : 0 < width.val := Nat.zero_lt_of_lt lane.isLt
    have atRow : i = left.val*width.val+lane.val := indexVal.symm.trans address
    have lval : i/width.val = left.val := by
      rw [atRow,Nat.mul_comm left.val width.val,Nat.mul_add_div positive,Nat.div_eq_of_lt lane.isLt,Nat.add_zero]
    have cval : i%width.val = lane.val := by
      rw [atRow,Nat.mul_comm left.val width.val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lane.isLt]
    have lcoord : (⟨i/width.val,(Nat.div_lt_iff_lt_mul positive).mpr hi⟩ :
        Fin (2^bits.val)) = left := Fin.ext lval
    have ccoord : (⟨i%width.val,Nat.mod_lt _ positive⟩ : Fin width.val) = lane := Fin.ext cval
    refine ⟨out,?_,length,?_⟩
    · have callbackBound : i < 2^bits.val*width.val := hi
      simpa only [encode,calibratedEncoderCallback,dite_eq_left callbackBound] using run
    · simpa only [output,dite_eq_left hi,lcoord,ccoord,calibratedRowWords] using words
  obtain ⟨out,run,length,words⟩ :=
    encoder_row_tree_callbacks_exact stride positiveStride encode output (schedule.rowTree count fits) 0#usize buffer extent capacity each
  have flat : out.val = (List.range count).flatMap output := by simpa using words
  refine ⟨out,run,length,flat,?_⟩
  intro left lane offset inside
  have positive : 0 < width.val := Nat.zero_lt_of_lt lane.isLt
  have bound : left.val*width.val+lane.val < count := by
    have edge := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt left.isLt)
    rw [Nat.succ_mul] at edge
    change left.val*width.val+lane.val < 2^bits.val*width.val
    have := lane.isLt
    omega
  let r : Fin count := ⟨left.val*width.val+lane.val,bound⟩
  have lvalue : r.val/width.val = left.val := by
    change (left.val*width.val+lane.val)/width.val = left.val
    rw [Nat.mul_comm left.val width.val,Nat.mul_add_div positive,Nat.div_eq_of_lt lane.isLt,Nat.add_zero]
  have cvalue : r.val%width.val = lane.val := by
    change (left.val*width.val+lane.val)%width.val = lane.val
    rw [Nat.mul_comm left.val width.val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lane.isLt]
  have lcoord : (⟨r.val/width.val,(Nat.div_lt_iff_lt_mul positive).mpr bound⟩ :
      Fin (2^bits.val)) = left := Fin.ext lvalue
  have ccoord : (⟨r.val%width.val,Nat.mod_lt _ positive⟩ : Fin width.val) = lane := Fin.ext cvalue
  have uniform : ∀ i < count, (output i).length = stride.val := by
    intro i hi
    simp only [output,dite_eq_left hi,calibratedRowWords,List.length_ofFn,rowStride]
  have read := encoded_range_flat_read output count stride.val uniform r offset inside
  rw [flat]
  simpa only [r,output,dite_eq_left bound,lcoord,ccoord] using read

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  NativeFieldRepresentation ConstructedGoldPbsSetupExists in
/-- The scheduled native encoder's physical reads meet the commitment
contract for the retained code and table. -/
theorem calibrated_native_buffer_cells (p : Parameters Stored) (domain : CalibratedNttSize)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (encoded : Slice Std.U64) (width bits block stride : Std.Usize) (rightCount : Nat)
    (height : logSize p.code = domain.log)
    (leftSize : 2^p.leftVariables.val = 2^bits.val)
    (laneSize : p.width.val = width.val) (messageSize : p.code.messageLength.val = rightCount)
    (blockSize : p.code.blockWidth.val = block.val) (strideSize : stride.val = 2^domain.log*block.val)
    (native : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (stored : ∀ l i lane, goldValue (wireWord (native (Fin.cast leftSize l)
        (Fin.cast messageSize i) (Fin.cast laneSize lane))) = table l i lane)
    (fits : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (primitive : IsPrimitiveRoot (goldValue p.code.domainRoot) (2^(logSize p.code+1)))
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot domain.log)
    (read : ∀ (l : Fin (2^bits.val)) (lane : Fin width.val) (offset : Nat), offset < stride.val →
      encoded.val[(l.val*width.val+lane.val)*stride.val+offset]? =
        (calibratedRowWords domain.log block.val (List.ofFn (fun i => native l i lane)))[offset]?) :
    ∀ (pos : Fin (2^logSize p.code)) (r : Fin (2^p.leftVariables.val*p.width.val))
      (c : Fin p.code.blockWidth.val)
      (src : r.val*stride.val+pos.val*p.code.blockWidth.val+c.val < encoded.length),
      wireWord (encoded.val[r.val*stride.val+pos.val*p.code.blockWidth.val+c.val]'src) =
        word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val) := by
  let raw := fun (l : Fin (2^p.leftVariables.val)) (lane : Fin p.width.val) =>
    List.ofFn (fun i : Fin p.code.messageLength.val =>
      native (Fin.cast leftSize l) (Fin.cast messageSize i) (Fin.cast laneSize lane))
  let output := fun l lane => calibratedRowWords (logSize p.code) p.code.blockWidth.val (raw l lane)
  have rawStored : ∀ l lane, ((raw l lane).map wireWord).map goldValue =
      List.ofFn (fun i => table l i lane) := by
    intro l lane
    simp only [raw,List.map_ofFn,Function.comp_def,stored]
  have strideEq : stride.val = 2^logSize p.code*p.code.blockWidth.val := by
    rw [height,blockSize,strideSize]
  have rootEq : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot (logSize p.code) := by
    rw [height,root]
  apply calibrated_encoded_buffer_cells p table encoded stride.val strideEq raw output rawStored
    fits enough primitive rootEq (fun _ _ => rfl)
  intro l lane offset inside
  have selected := read (Fin.cast leftSize l) (Fin.cast laneSize lane) offset inside
  have row : (List.ofFn fun i => native (Fin.cast leftSize l) i (Fin.cast laneSize lane)) =
      raw l lane := by
    cases messageSize
    rfl
  simpa only [output,height,blockSize,laneSize,row,Fin.val_cast] using selected

open FormalProof4FHE.HasteBoots NativeBrakedownContext NativeGoldBlockCode NativeFields
  NativeFieldRepresentation ConstructedGoldPbsSetupExists in
/-- Running the calibrated encoder on the stored table produces the exact
flat commitment buffer for the retained parameters. -/
theorem calibrated_native_encoder_run (p : Parameters Stored) (domain : CalibratedNttSize)
    (eight : Bool) (n rowCount width bits block stride : Std.Usize) (rightCount : Nat)
    (values scratch buffer : Slice Std.U64) (copy : core.marker.Copy Std.U64)
    (table : Fin (2^p.leftVariables.val) → Fin p.code.messageLength.val → Fin p.width.val → Goldilocks)
    (height : logSize p.code = domain.log) (leftSize : 2^p.leftVariables.val = 2^bits.val)
    (laneSize : p.width.val = width.val) (messageSize : p.code.messageLength.val = rightCount)
    (blockSize : p.code.blockWidth.val = block.val)
    (native : Fin (2^bits.val) → Fin rightCount → Fin width.val → Std.U64)
    (stored : ∀ l i lane, goldValue (wireWord (native (Fin.cast leftSize l)
        (Fin.cast messageSize i) (Fin.cast laneSize lane))) = table l i lane)
    (fitsCode : p.code.messageLength.val ≤ p.code.messageBlocks.val*p.code.blockWidth.val)
    (enough : p.code.messageBlocks.val ≤ 2^logSize p.code)
    (root : goldValue p.code.domainRoot = NativeNTTRoots.goldilocksRoot domain.log)
    (valid : bits.val < UScalarTy.Usize.numBits)
    (shape : rowCount.val = rightCount*2^bits.val) (tableExtent : values.length = rowCount.val*width.val)
    (cells : ∀ (left : Fin (2^bits.val)) (right : Fin rightCount) (lane : Fin width.val)
      (h : (left.val+right.val*2^bits.val)*width.val+lane.val < values.val.length),
      values.val[(left.val+right.val*2^bits.val)*width.val+lane.val]'h = native left right lane)
    (size : n.val = 2^domain.log) (initial : scratch.val = List.replicate (2^domain.log) (0#u64))
    (rowStride : stride.val = 2^domain.log*block.val) (positiveStride : 0 < stride.val)
    (schedule : RayonEncoderSchedule)
    (extent : buffer.length = (2^bits.val*width.val)*stride.val)
    (fits : 2^bits.val*width.val ≤ Usize.max) :
    let limit := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos bits.val)).trans (shape.symm ▸ rowCount.hmax.le)
    ∃ out, calibratedEncoderRun domain eight n width bits block stride rightCount values scratch buffer copy
        schedule fits limit = ok out ∧
      out.length = (2^p.leftVariables.val*p.width.val)*stride.val ∧
      ∀ (pos : Fin (2^logSize p.code)) (r : Fin (2^p.leftVariables.val*p.width.val))
        (c : Fin p.code.blockWidth.val)
        (src : r.val*stride.val+pos.val*p.code.blockWidth.val+c.val < out.length),
        wireWord (out.val[r.val*stride.val+pos.val*p.code.blockWidth.val+c.val]'src) =
          word (encodedCell p table pos (r.val/p.width.val) (r.val%p.width.val) c.val) := by
  have room : rightCount ≤ 2^domain.log*block.val := by
    rw [← messageSize,← height,← blockSize]
    exact fitsCode.trans (Nat.mul_le_mul_right _ enough)
  have primitive : IsPrimitiveRoot (goldValue p.code.domainRoot) (2^(logSize p.code+1)) := by
    rw [height,root,← domain.root_value]
    exact domain.root_primitive
  obtain ⟨out,run,length,_,read⟩ := calibrated_encoder_row_tree_exact domain eight n rowCount width
    bits block stride rightCount values scratch buffer copy valid shape tableExtent native cells
    size room initial rowStride positiveStride schedule extent fits
  refine ⟨out,run,?_,calibrated_native_buffer_cells p domain table out width bits block stride rightCount
    height leftSize laneSize messageSize blockSize rowStride native stored fitsCode enough primitive root read⟩
  rw [leftSize,laneSize,length,extent]

open FormalProof4FHE.HasteBoots NativeFieldRepresentation NativeFields in
/-- Both commitment branches read the exact scheduled row components.
This includes the shared all-zero column shortcut. -/
theorem encoded_row_reads_column_hash_words (encoded : Slice Std.U64)
    (rows stride column block : Std.Usize) (symbols : Nat)
    (columnIn : column.val < symbols) (positive : 0 < block.val)
    (strideSize : stride.val = symbols*block.val) (extent : encoded.length = rows.val*stride.val)
    (output : Fin rows.val → List Std.U64)
    (read : ∀ (r : Fin rows.val) (offset : Nat), offset < stride.val →
      encoded.val[r.val*stride.val+offset]? = (output r)[offset]?)
    (tableZero : Bool) :
    let raw := encoded.val.map wireWord
    let guarded := raw.all fun w => decide (w.val < goldilocksModulus ∧ goldValue w = goldValue 0)
    (if tableZero && guarded then ok (List.replicate (rows.val*block.val) (wireWord (0#u64))) else do
      let words ← directColumnReads encoded rows stride column block (List.range rows.val).attach
      ok (words.map wireWord)) =
      ok ((List.finRange rows.val).flatMap (fun r =>
        ((output r).drop (column.val*block.val)).take block.val |>.map wireWord)) := by
  refine (calibrated_column_hash_words encoded rows stride column block symbols columnIn positive
    strideSize extent tableZero).trans ?_
  congr 1
  have order : (List.finRange rows.val).map Fin.val = List.range rows.val := by
    apply List.ext_getElem
    · simp
    · intros
      simp
  rw [← order,List.flatMap_map]
  congr 1
  funext r
  have within : column.val*block.val + block.val ≤ stride.val := by
    rw [strideSize,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ columnIn
  apply List.ext_getElem?
  intro i
  by_cases hi : i < block.val
  · simp only [List.getElem?_map,List.getElem?_take,ite_eq_left hi,List.getElem?_drop]
    have inside : column.val*block.val+i < stride.val := by omega
    rw [Nat.add_assoc,read r _ inside]
  · simp [hi]

/-- A finished, infallible Rayon row drive supplies every allocated
encoder row, so its chronological writes produce the complete flat buffer. -/
theorem rayon_encoded_rows {T : Type} {count : Nat} {jobs : List (Fin count)} {flag : Bool}
    {drive : RayonDrive (Fin count) Empty}
    (run : RayonRun (List.finRange count) flag drive) (done : drive.finished flag)
    (order : drive.CallbackOrder jobs) (output initial : Fin count → List T) :
    (List.ofFn (jobs.foldl (fun rows i j => if j = i then output i else rows j) initial)).flatten =
      (List.ofFn output).flatten := by
  have success : drive.reduction.run = ok (.Continue ()) := by
    apply (rayon_reduction_success drive.reduction).mpr
    intro item _
    cases item with
    | Continue => rfl
    | Break err => exact err.elim
  rw [scheduled_encoded_rows jobs (rayon_callback_order_perm run done success order)]

/-- The column gather reads the specified cells of the completed Rayon
row drive, independently of the order in which its callbacks completed. -/
theorem rayon_gather_encoded_column {T : Type} {count : Nat} {jobs : List (Fin count)}
    {flag : Bool} {drive : RayonDrive (Fin count) Empty}
    (run : RayonRun (List.finRange count) flag drive) (done : drive.finished flag)
    (order : drive.CallbackOrder jobs) {stride : Nat} (offset block : Nat)
    (within : offset+block ≤ stride) (output : Fin count → Fin stride → T)
    (initial : Fin count → List T) (payload : Fin (count*block) → T)
    (cell : ∀ (r : Fin count) (c : Fin block) (src : offset+c.val < stride)
      (dst : r.val*block+c.val < count*block),
      output r ⟨offset+c.val,src⟩ = payload ⟨r.val*block+c.val,dst⟩) :
    let rows := jobs.foldl (fun rows i j => if j = i then List.ofFn (output i) else rows j) initial
    let raw := (List.ofFn rows).flatten
    (List.range count).flatMap (fun r => (raw.drop (r*stride+offset)).take block) = List.ofFn payload := by
  let ordered := List.ofFn (fun r => List.ofFn (output r))
  have uniform : ∀ row ∈ ordered, row.length = stride := by
    intro row member
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp member
    simp
  dsimp only
  rw [rayon_encoded_rows run done order (fun r => List.ofFn (output r)) initial]
  change (List.range count).flatMap (fun r => (ordered.flatten.drop (r*stride+offset)).take block) = _
  apply gathered_column_payload _ count stride offset block
  · rw [uniform_flat_length _ _ uniform]
    simp [ordered]
  · exact within
  · intro r c src dst
    have hr : r.val < ordered.length := by simp [ordered]
    have hc : offset+c.val < stride := by have := c.isLt; omega
    have read := encoded_rows_flat_read ordered stride uniform r.val hr (offset+c.val) hc
    rw [← Nat.add_assoc,List.getElem?_eq_getElem src] at read
    simp only [ordered,List.getElem_ofFn,List.getElem?_ofFn,dite_eq_left hc] at read
    exact (Option.some.inj read).trans (cell r c hc dst)

/-- The completed modeled drive and the extracted row copies agree on
every word in the allocated flat encoder buffer. -/
theorem rayon_packed_row_copies {T : Type} {count : Nat} {jobs : List (Fin count)}
    {flag : Bool} {drive : RayonDrive (Fin count) Empty}
    (run : RayonRun (List.finRange count) flag drive) (done : drive.finished flag)
    (order : drive.CallbackOrder jobs) (copy : core.marker.Copy T)
    (width : Std.Usize) (positive : 0 < width.val) (output : Fin count → Slice T)
    (rowSize : ∀ i, (output i).length = width.val)
    (capacity : count ≤ 2^UScalarTy.Usize.numBits)
    (initial : Slice T) (extent : initial.length = count*width.val) :
    ∃ out, jobs.foldlM (fun buf i => statement.packed_copy_row copy buf
      (Usize.ofNatCore i.val (i.isLt.trans_le capacity)) width (output i)) initial = ok out ∧
      ∀ (r : Fin count) (offset : Nat), offset < width.val →
        out.val[r.val*width.val+offset]? = (output r).val[offset]? := by
  have success : drive.reduction.run = ok (.Continue ()) := by
    apply (rayon_reduction_success drive.reduction).mpr
    intro item _
    cases item with
    | Continue => rfl
    | Break err => exact err.elim
  have coverage := rayon_callback_order_perm run done success order
  refine ⟨_,packed_row_copies_exact copy jobs width positive output rowSize capacity initial extent,?_⟩
  intro r offset inside
  have endRow := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul,← extent] at endRow
  have bound : r.val*width.val+offset < initial.length := by omega
  rw [scheduled_flat_row_read jobs (fun i => (output i).val) width.val rowSize initial r offset inside bound,
    ite_eq_left (coverage.mem_iff.mpr (List.mem_finRange r))]

end HasteBootsExtractedStatement
