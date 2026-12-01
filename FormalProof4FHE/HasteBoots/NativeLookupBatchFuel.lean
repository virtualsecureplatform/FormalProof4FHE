module

public import FormalProof4FHE.HasteBoots.NativeLookupEqualityFuel

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeLookupBatchFuel

open NativeFields (babyBearModulus)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open InputIndexedOracle (World Input)
open NativeFieldVector (State driveExecute stateOf)

private theorem one_candidate (field : State) (world : World) (pending : field.remaining ≠ 0) :
    (stateOf (driveExecute babyBearModulus 1 field world).1).phase.consumed.length =
      field.phase.consumed.length + 4 := by
  change (stateOf (NativeFieldVector.finishExecute world
    (NativeFieldVector.execute babyBearModulus 1 field world).1).1).phase.consumed.length = _
  rw [NativeFieldVector.finish_state]
  simp only [NativeFieldVector.execute, ite_eq_right pending]
  exact NativeFieldConsumedPrefix.advance_length babyBearModulus field world

/-- Sum the bytes of completed compression and reciprocal trials and the
current incomplete trial. Rejected reciprocal draws stay in this sum. -/
def selectionBytes (selection : NativeLookupChallenge.Machine BabyBear6) : ℕ :=
  (selection.draws.map (fun draw => draw.coefficients.phase.consumed.length)).sum +
    match selection.control with
    | .compression field | .reciprocal _ _ _ field => field.phase.consumed.length
    | .finished _ _ _ _ _ => 0

private theorem selectionBytes_initial (parent : NativeTranscript.Transcript) :
    selectionBytes (NativeLookupChallenge.initialExecute (K := BabyBear6) babyBearModulus 6 31 parent).1 = 0 := rfl

/-- Every active lookup tick consumes exactly one four-byte candidate.
Absorbing a receipt and starting a reciprocal retry takes no extra tick. -/
theorem selectionBytes_tick (selection : NativeLookupChallenge.Machine BabyBear6)
    (width : ℕ) (rows : List (List NativeFields.BabyBear)) (world : World)
    (pending : NativeLookupChallenge.Pending selection)
    (running : ¬ NativeLookupBatch.Terminal selection) :
    selectionBytes (NativeLookupChallenge.tickExecute babyBearBasis 31 width rows selection world).1 =
      selectionBytes selection + 4 := by
  rcases selection with ⟨control, draws, rejected⟩
  cases control with
  | finished =>
    exact (running True.intro).elim
  | compression field =>
    have bytes := one_candidate field world pending
    cases sampled : (driveExecute babyBearModulus 1 field world).1 with
    | suspended next =>
      rw [sampled] at bytes
      simp only [NativeLookupChallenge.tickExecute, sampled, selectionBytes, stateOf] at bytes ⊢
      omega
    | finished next transcript =>
      rw [sampled] at bytes
      simp only [NativeLookupChallenge.tickExecute, sampled, selectionBytes, stateOf,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at bytes ⊢
      have empty : (TypedFieldRequest.beginExecute babyBearModulus 6 31 transcript
          NativeLookupChallenge.reciprocalLabel).1.phase.consumed.length = 0 := rfl
      rw [empty]
      omega
  | reciprocal y weights table field =>
    have bytes := one_candidate field world pending
    cases sampled : (driveExecute babyBearModulus 1 field world).1 with
    | suspended next =>
      rw [sampled] at bytes
      simp only [NativeLookupChallenge.tickExecute, sampled, selectionBytes, stateOf] at bytes ⊢
      omega
    | finished next transcript =>
      rw [sampled] at bytes
      simp only [NativeLookupChallenge.tickExecute, sampled, stateOf] at bytes ⊢
      split
      · simp only [selectionBytes, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      · simp only [selectionBytes, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        have empty : (TypedFieldRequest.beginExecute babyBearModulus 6 31 transcript
            NativeLookupChallenge.reciprocalLabel).1.phase.consumed.length = 0 := rfl
        rw [empty]
        omega

open NativeLookupBatch (Machine Control) in
/-- Count deterministic dispatch ticks at four bytes each, plus the
candidate bytes of the completed and active jobs. -/
def batchCharge (machine : Machine babyBearModulus BabyBear6) : ℕ :=
  4 * machine.done.length +
    (machine.completed.map (fun job => selectionBytes job.selection)).sum +
    match machine.control with
    | .sampling _ _ selection => 4 + selectionBytes selection
    | _ => 0

open NativeLookupBatch (Machine) in
def ActivePending (machine : Machine babyBearModulus BabyBear6) : Prop :=
  match machine.control with
  | .sampling _ _ selection => NativeLookupChallenge.Pending selection ∧
      ¬ NativeLookupBatch.Terminal selection
  | _ => True

open NativeLookupBatch (Machine tickExecute afterSample) in
private theorem pending_tick (machine : Machine babyBearModulus BabyBear6) (world : World) :
    ActivePending (tickExecute babyBearBasis 31 machine world).1 := by
  rcases machine with ⟨control, done, completed⟩
  cases control with
  | finished => exact True.intro
  | ready todo transcript =>
    cases todo with
    | nil => exact True.intro
    | cons action rest =>
      cases action with
      | request => exact True.intro
      | sample job =>
        constructor
        · change 6 ≠ 0
          decide
        · exact id
  | sampling job todo selection =>
    have ready := NativeLookupChallenge.tick_pending babyBearBasis 31 job.request.width job.request.rows selection world (by decide)
    let next := (NativeLookupChallenge.tickExecute babyBearBasis 31 job.request.width job.request.rows selection world).1
    change NativeLookupChallenge.Pending next at ready
    change ActivePending (afterSample ⟨.sampling job todo selection, done, completed⟩ job todo next)
    cases state : next.control <;> simp only [afterSample, state, ActivePending]
    · exact ⟨ready, by simp [NativeLookupBatch.Terminal, state]⟩
    · exact ⟨ready, by simp [NativeLookupBatch.Terminal, state]⟩

open NativeLookupBatch (Machine tickExecute afterSample) in
private theorem batchCharge_tick (machine : Machine babyBearModulus BabyBear6) (world : World)
    (pending : ActivePending machine)
    (running : ∀ next, (tickExecute babyBearBasis 31 machine world).1.control ≠ .finished next) :
    batchCharge (tickExecute babyBearBasis 31 machine world).1 = batchCharge machine + 4 := by
  rcases machine with ⟨control, done, completed⟩
  cases control with
  | finished next => exact (running next rfl).elim
  | ready todo transcript =>
    cases todo with
    | nil => exact (running transcript rfl).elim
    | cons action rest =>
      cases action with
      | request ordinal =>
        simp only [tickExecute, batchCharge, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
          Nat.add_zero]
        omega
      | sample job =>
        simp only [tickExecute, batchCharge, selectionBytes_initial, Nat.add_zero]
  | sampling job todo selection =>
    have changed := selectionBytes_tick selection job.request.width job.request.rows world pending.1 pending.2
    let next := (NativeLookupChallenge.tickExecute babyBearBasis 31 job.request.width job.request.rows selection world).1
    change selectionBytes next = _ at changed
    change batchCharge (afterSample ⟨.sampling job todo selection, done, completed⟩ job todo next) =
      batchCharge ⟨.sampling job todo selection, done, completed⟩ + 4
    cases state : next.control <;>
      simp only [afterSample, state, batchCharge, List.length_append, List.length_singleton,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.mul_add, Nat.mul_one, Nat.add_zero] <;> omega

open NativeLookupBatch (Machine execute) in
/-- If the batch has still not finished, all its ticks were spent on
dispatch or on the logged compression and reciprocal candidates. -/
theorem batchCharge_of_cutoff (machine : Machine babyBearModulus BabyBear6) (world : World)
    (fuel : ℕ) (pending : ActivePending machine)
    (cutoff : ∀ next, (execute babyBearBasis 31 fuel machine world).1.control ≠ .finished next) :
    batchCharge (execute babyBearBasis 31 fuel machine world).1 = batchCharge machine + 4 * fuel := by
  induction fuel generalizing machine with
  | zero => simp only [execute, Nat.mul_zero, Nat.add_zero]
  | succ fuel ih =>
    let tick := (NativeLookupBatch.tickExecute babyBearBasis 31 machine world).1
    have remaining : ∀ next, tick.control ≠ .finished next := by
      intro next finished
      exact cutoff next (by
        change (execute babyBearBasis 31 fuel tick world).1.control = _
        rw [NativeLookupBatch.execute_finished babyBearBasis 31 fuel tick world next finished]
        exact finished)
    have charged := batchCharge_tick machine world pending remaining
    have still := pending_tick machine world
    change batchCharge (execute babyBearBasis 31 fuel tick world).1 = _
    rw [ih tick still (fun next => cutoff next)]
    change batchCharge tick = batchCharge machine + 4 at charged
    rw [charged, Nat.mul_succ]
    omega

open NativeLookupBatch (Action initial execute) in
/-- The accounting identity starts at zero for the actual lookup batch. -/
theorem initialized_cutoff (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World) (fuel : ℕ)
    (cutoff : ∀ next,
      (execute babyBearBasis 31 fuel (initial actions parent) world).1.control ≠ .finished next) :
    batchCharge (execute babyBearBasis 31 fuel (initial actions parent) world).1 = 4 * fuel := by
  rw [batchCharge_of_cutoff (initial actions parent) world fuel True.intro cutoff]
  change 0 + 4 * fuel = _
  exact Nat.zero_add _

open NativeLookupBatch (Action initial execute jobs) in
/-- If the allowance exceeds the dispatch costs and a per-job byte bound,
an incomplete batch contains a completed or active selection exceeding that bound. -/
theorem cutoff_excess_selection (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World) (fuel maxBytes : ℕ)
    (cutoff : ∀ next,
      (execute babyBearBasis 31 fuel (initial actions parent) world).1.control ≠ .finished next)
    (budget : 4 * actions.length + 4 + maxBytes * ((jobs actions).length + 1) < 4 * fuel) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∃ job ∈ machine.completed, maxBytes < selectionBytes job.selection) ∨
      ∃ job todo selection, machine.control = .sampling job todo selection ∧
        maxBytes < selectionBytes selection := by
  classical
  intro machine
  by_contra safe
  have charged := initialized_cutoff actions parent world fuel cutoff
  change batchCharge machine = 4 * fuel at charged
  have progress := NativeLookupBatch.execute_progress babyBearBasis 31 fuel actions (initial actions parent)
    world rfl
  change machine.done ++ NativeLookupBatch.pending machine.control = actions at progress
  have ordered := NativeLookupBatch.execute_ordered babyBearBasis 31 fuel (initial actions parent) world rfl
  change machine.completed.map (fun item => item.job) = jobs machine.done at ordered
  have dispatch : machine.done.length ≤ actions.length := by
    rw [← progress, List.length_append]
    exact Nat.le_add_right _ _
  have completed : machine.completed.length ≤ (jobs actions).length := by
    rw [← List.length_map (f := fun item => item.job), ordered, ← progress]
    unfold jobs
    rw [List.filterMap_append, List.length_append]
    exact Nat.le_add_right _ _
  have each : ∀ item ∈ machine.completed, selectionBytes item.selection ≤ maxBytes := by
    intro item member
    exact Nat.le_of_not_gt (fun large => safe (Or.inl ⟨item, member, large⟩))
  have cost {items : List (NativeLookupBatch.Completed babyBearModulus BabyBear6)}
      (limits : ∀ item ∈ items, selectionBytes item.selection ≤ maxBytes) :
      (items.map (fun item => selectionBytes item.selection)).sum ≤ maxBytes * items.length := by
    induction items with
    | nil => simp
    | cons item rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      rw [Nat.add_comm (maxBytes * rest.length)]
      exact Nat.add_le_add (limits item List.mem_cons_self)
        (ih (fun next member => limits next (List.mem_cons_of_mem _ member)))
  have completedCost := (cost each).trans (Nat.mul_le_mul_left _ completed)
  have activeCost : (match machine.control with
      | .sampling _ _ selection => 4 + selectionBytes selection
      | _ => 0) ≤ 4 + maxBytes := by
    cases state : machine.control with
    | ready => exact Nat.zero_le _
    | finished => exact Nat.zero_le _
    | sampling job todo selection =>
      have ceiling : selectionBytes selection ≤ maxBytes :=
        Nat.le_of_not_gt (fun large => safe (Or.inr ⟨job, todo, selection, state, large⟩))
      exact Nat.add_le_add_left ceiling 4
  have used := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 dispatch) completedCost) activeCost
  change batchCharge machine ≤ _ at used
  rw [charged] at used
  rw [Nat.mul_add, Nat.mul_one] at budget
  omega

/-- Completed draws and any current pending collector, in execution order. -/
def selectionFields (selection : NativeLookupChallenge.Machine BabyBear6) : List State :=
  selection.draws.map (fun draw => draw.coefficients) ++
    match selection.control with
    | .compression field | .reciprocal _ _ _ field => [field]
    | .finished _ _ _ _ _ => []

theorem selectionFields_bytes (selection : NativeLookupChallenge.Machine BabyBear6) :
    ((selectionFields selection).map (fun field => field.phase.consumed.length)).sum =
      selectionBytes selection := by
  unfold selectionFields selectionBytes
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  cases selection.control <;> simp

theorem selectionFields_length_le (selection : NativeLookupChallenge.Machine BabyBear6)
    (valid : NativeLookupChallenge.CountsValid selection) :
    (selectionFields selection).length ≤ selection.rejected + 2 := by
  unfold selectionFields
  cases state : selection.control <;>
    simp only [NativeLookupChallenge.CountsValid, state, List.length_append, List.length_map,
      List.length_singleton, List.length_nil] at valid ⊢
  · rw [valid.1, valid.2]
    decide
  · rw [valid]
    omega
  · rw [valid]
    omega

/-- A selection that exceeds its allowance either rejected too many
reciprocals or overran the allowance for an individual field request. -/
theorem selection_overrun (selection : NativeLookupChallenge.Machine BabyBear6)
    (valid : NativeLookupChallenge.CountsValid selection) (retryCap byteCap : ℕ)
    (excess : byteCap * (retryCap + 2) < selectionBytes selection) :
    retryCap < selection.rejected ∨
      ∃ field ∈ selectionFields selection, byteCap < field.phase.consumed.length := by
  classical
  by_contra absent
  have retries : selection.rejected ≤ retryCap := Nat.le_of_not_gt (fun tooMany => absent (Or.inl tooMany))
  have limited : ∀ field ∈ selectionFields selection, field.phase.consumed.length ≤ byteCap := by
    intro field member
    exact Nat.le_of_not_gt (fun tooLong => absent (Or.inr ⟨field, member, tooLong⟩))
  have listBound (fields : List State) (bound : ∀ field ∈ fields, field.phase.consumed.length ≤ byteCap) :
      (fields.map (fun field => field.phase.consumed.length)).sum ≤ byteCap * fields.length := by
    induction fields with
    | nil => simp
    | cons field rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      rw [Nat.add_comm (byteCap * rest.length)]
      exact Nat.add_le_add (bound field List.mem_cons_self)
        (ih (fun next member => bound next (List.mem_cons_of_mem _ member)))
  have count := (selectionFields_length_le selection valid).trans (Nat.add_le_add_right retries 2)
  have bytes := (listBound (selectionFields selection) limited).trans (Nat.mul_le_mul_left byteCap count)
  rw [selectionFields_bytes] at bytes
  exact (not_lt_of_ge bytes) excess

open NativeLookupBatch (Action initial execute jobs) in
/-- A batch cutoff can be charged to a reached selection with excessive
reciprocal retries or a reached field request over its byte allowance. -/
theorem cutoff_overrun (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World) (fuel retryCap byteCap : ℕ)
    (cutoff : ∀ next,
      (execute babyBearBasis 31 fuel (initial actions parent) world).1.control ≠ .finished next)
    (budget : 4 * actions.length + 4 + (byteCap * (retryCap + 2)) * ((jobs actions).length + 1) < 4 * fuel) :
    let machine := (execute babyBearBasis 31 fuel (initial actions parent) world).1
    ∃ selection : NativeLookupChallenge.Machine BabyBear6,
      ((∃ job ∈ machine.completed, job.selection = selection) ∨
        ∃ job todo, machine.control = .sampling job todo selection) ∧
      (retryCap < selection.rejected ∨
        ∃ field ∈ selectionFields selection, byteCap < field.phase.consumed.length) := by
  intro machine
  have valid := NativeLookupBatch.execute_valid babyBearBasis 31 fuel (initial actions parent) world
    (NativeLookupBatch.initial_valid babyBearBasis actions parent)
  change NativeLookupBatch.Valid babyBearBasis machine at valid
  rcases cutoff_excess_selection actions parent world fuel (byteCap * (retryCap + 2)) cutoff budget with
    ⟨job, member, excess⟩ | ⟨job, todo, selection, active, excess⟩
  · exact ⟨job.selection, Or.inl ⟨job, member, rfl⟩,
      selection_overrun job.selection (valid.2 job member).1.2.2 retryCap byteCap excess⟩
  · have activeValid := valid.1
    rw [active] at activeValid
    exact ⟨selection, Or.inr ⟨job, todo, active⟩,
      selection_overrun selection activeValid.2.2 retryCap byteCap excess⟩

open NativeLookupBatch (Action initial execute jobs) in
/-- With seven jobs and at most fourteen actions, a cutoff at 2²¹ ticks
exposes a reciprocal rejection or more than 65536 candidates at one key. -/
theorem seven_job_cutoff (actions : List (Action babyBearModulus))
    (parent : NativeTranscript.Transcript) (world : World)
    (actionsBound : actions.length ≤ 14) (jobsBound : (jobs actions).length ≤ 7)
    (cutoff : ∀ next,
      (execute babyBearBasis 31 (2 ^ 21) (initial actions parent) world).1.control ≠ .finished next) :
    let machine := (execute babyBearBasis 31 (2 ^ 21) (initial actions parent) world).1
    ∃ selection : NativeLookupChallenge.Machine BabyBear6,
      ((∃ job ∈ machine.completed, job.selection = selection) ∨
        ∃ job todo, machine.control = .sampling job todo selection) ∧
      (0 < selection.rejected ∨
        ∃ field ∈ selectionFields selection, 4 * 2 ^ 16 < field.phase.consumed.length) := by
  apply cutoff_overrun actions parent world (2 ^ 21) 0 (4 * 2 ^ 16) cutoff
  have byActions := Nat.mul_le_mul_left 4 actionsBound
  have byJobs := Nat.mul_le_mul_left ((4 * 2 ^ 16) * (0 + 2)) (Nat.add_le_add_right jobsBound 1)
  omega

section CollectorTrace

open NativeTranscript (Observation FieldPhase Transcript)
open NativeLookupChallenge (Machine)

/-- Each reached collector is replayable from its original SHAKE phase. -/
def start (field : NativeFieldVector.State) : FieldPhase := ⟨field.phase.pending,field.phase.label,[]⟩

def Source (field : NativeFieldVector.State) (world : World) (history : List Observation) : Prop :=
  ∃ fuel, (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial (start field) 6) world).1 = field ∧
    (NativeFieldVector.execute babyBearModulus fuel (NativeFieldVector.initial (start field) 6) world).2.Sublist history

theorem mono {field : NativeFieldVector.State} {world : World} {before after : List Observation}
    (source : Source field world before) (included : before.Sublist after) : Source field world after := by
  obtain ⟨fuel,state,logs⟩ := source
  exact ⟨fuel,state,logs.trans included⟩

def Traced (machine : Machine BabyBear6) (world : World) (history : List Observation) : Prop :=
  (match machine.control with
    | .compression field | .reciprocal _ _ _ field => Source field world history
    | .finished _ _ _ _ _ => True) ∧
  ∀ draw ∈ machine.draws, Source draw.coefficients world history ∧ draw.coefficients.remaining = 0

theorem traced_mono (machine : Machine BabyBear6) (world : World) (before after : List Observation)
    (traced : Traced machine world before) (included : before.Sublist after) : Traced machine world after := by
  constructor
  · cases control : machine.control with
    | finished y r weights table transcript => exact True.intro
    | compression field =>
      exact mono (by simpa only [control] using traced.1) included
    | reciprocal y weights table field =>
      exact mono (by simpa only [control] using traced.1) included
  · exact fun draw member => ⟨mono (traced.2 draw member).1 included,(traced.2 draw member).2⟩

theorem begin_source (transcript : Transcript) (label : Input) (world : World) (history : List Observation) :
    Source (TypedFieldRequest.beginExecute babyBearModulus 6 31 transcript label).1 world history :=
  ⟨0,rfl,List.nil_sublist _⟩

theorem collect_source (fuel : ℕ) (field : NativeFieldVector.State) (world : World) (history : List Observation)
    (source : Source field world history) :
    Source (NativeFieldVector.execute babyBearModulus fuel field world).1 world
      (history++(NativeFieldVector.execute babyBearModulus fuel field world).2) := by
  obtain ⟨prior,old,logged⟩ := source
  have header := NativeFieldVector.header_preserved babyBearModulus fuel field world
  have startEq : start (NativeFieldVector.execute babyBearModulus fuel field world).1 = start field := by
    unfold start
    rw [header.1,header.2]
  refine ⟨prior+fuel,?_,?_⟩
  · rw [startEq,NativeFieldVector.execute_add]
    dsimp only
    rw [old]
  · rw [startEq,NativeFieldVector.execute_add]
    dsimp only
    rw [old]
    exact List.Sublist.append logged (List.Sublist.refl _)

theorem drive_source (fuel : ℕ) (field : NativeFieldVector.State) (world : World) (history : List Observation)
    (source : Source field world history) :
    Source (NativeFieldVector.stateOf (NativeFieldVector.driveExecute babyBearModulus fuel field world).1) world
      (history++(NativeFieldVector.driveExecute babyBearModulus fuel field world).2) := by
  simp only [NativeFieldVector.driveExecute,NativeFieldVector.finish_state]
  exact mono (collect_source fuel field world history source) (by
    rw [← List.append_assoc]
    exact List.sublist_append_left _ _)

theorem tick (width : ℕ) (rows : List (List NativeFields.BabyBear)) (machine : Machine BabyBear6)
    (world : World) (history : List Observation) (traced : Traced machine world history) :
    Traced (NativeLookupChallenge.tickExecute babyBearBasis 31 width rows machine world).1 world
      (history++(NativeLookupChallenge.tickExecute babyBearBasis 31 width rows machine world).2) := by
  have old (later : List Observation) : ∀ draw ∈ machine.draws,
      Source draw.coefficients world (history++later) ∧ draw.coefficients.remaining = 0 := by
    intro draw member
    exact ⟨mono (traced.2 draw member).1 (List.sublist_append_left _ _),(traced.2 draw member).2⟩
  cases control : machine.control with
  | finished y r weights table transcript =>
    simpa only [NativeLookupChallenge.tickExecute,control,List.append_nil] using traced
  | compression field =>
    have source : Source field world history := by simpa only [Traced,control] using traced.1
    have collected := drive_source 1 field world history source
    have status := NativeFieldVector.finish_status world (NativeFieldVector.execute babyBearModulus 1 field world).1
    change NativeFieldVector.StatusValid (NativeFieldVector.driveExecute babyBearModulus 1 field world).1 at status
    cases result : (NativeFieldVector.driveExecute babyBearModulus 1 field world).1 with
    | suspended next =>
      rw [result] at collected
      simpa only [Traced,NativeLookupChallenge.tickExecute,control,result,NativeFieldVector.stateOf] using And.intro collected (old _)
    | finished coefficients transcript =>
      rw [result] at collected status
      simp only [Traced,NativeLookupChallenge.tickExecute,control,result]
      refine ⟨begin_source _ _ world _,?_⟩
      intro draw member
      rcases List.mem_append.mp member with earlier | added
      · exact old _ draw earlier
      · cases List.mem_singleton.mp added
        exact ⟨mono collected (by rw [← List.append_assoc]; exact List.sublist_append_left _ _),status⟩
  | reciprocal y weights table field =>
    have source : Source field world history := by simpa only [Traced,control] using traced.1
    have collected := drive_source 1 field world history source
    have status := NativeFieldVector.finish_status world (NativeFieldVector.execute babyBearModulus 1 field world).1
    change NativeFieldVector.StatusValid (NativeFieldVector.driveExecute babyBearModulus 1 field world).1 at status
    cases result : (NativeFieldVector.driveExecute babyBearModulus 1 field world).1 with
    | suspended next =>
      rw [result] at collected
      simpa only [Traced,NativeLookupChallenge.tickExecute,control,result,NativeFieldVector.stateOf] using And.intro collected (old _)
    | finished coefficients transcript =>
      rw [result] at collected status
      cases allowed : NativeLookupChallenge.allowed table (TypedFieldRequest.scalarValue babyBearBasis coefficients.values) with
      | true =>
        simp only [Traced,NativeLookupChallenge.tickExecute,control,result,allowed,ite_true]
        refine ⟨True.intro,?_⟩
        intro draw member
        rcases List.mem_append.mp member with earlier | added
        · exact old _ draw earlier
        · cases List.mem_singleton.mp added
          exact ⟨collected,status⟩
      | false =>
        simp only [Traced,NativeLookupChallenge.tickExecute,control,result,allowed,Bool.false_eq_true,ite_false]
        refine ⟨begin_source _ _ world _,?_⟩
        intro draw member
        rcases List.mem_append.mp member with earlier | added
        · exact old _ draw earlier
        · cases List.mem_singleton.mp added
          exact ⟨mono collected (by rw [← List.append_assoc]; exact List.sublist_append_left _ _),status⟩

def Batch (world : World) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6) (history : List Observation) : Prop :=
  (match machine.control with
  | .sampling _ _ selection => Traced selection world history
  | _ => True) ∧ ∀ entry ∈ machine.completed, Traced entry.selection world history

theorem after_sample (world : World) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6)
    (job : NativeLookupBatch.Job babyBearModulus) (todo : List (NativeLookupBatch.Action babyBearModulus))
    (selection : NativeLookupChallenge.Machine BabyBear6) (history : List Observation)
    (selected : Traced selection world history)
    (completed : ∀ entry ∈ machine.completed, Traced entry.selection world history) :
    Batch world (NativeLookupBatch.afterSample machine job todo selection) history := by
  cases control : selection.control <;> simp only [NativeLookupBatch.afterSample,control,Batch]
  · exact ⟨selected,completed⟩
  · exact ⟨selected,completed⟩
  · refine ⟨True.intro,?_⟩
    intro entry member
    rcases List.mem_append.mp member with earlier | added
    · exact completed entry earlier
    · cases List.mem_singleton.mp added
      exact selected

theorem batch_tick (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6) (world : World)
    (history : List Observation) (valid : Batch world machine history) :
    Batch world (NativeLookupBatch.tickExecute babyBearBasis 31 machine world).1
      (history++(NativeLookupBatch.tickExecute babyBearBasis 31 machine world).2) := by
  cases control : machine.control with
  | finished transcript => simpa only [NativeLookupBatch.tickExecute,control,List.append_nil] using valid
  | ready todo transcript =>
    cases todo with
    | nil => simpa only [NativeLookupBatch.tickExecute,control,Batch,List.append_nil] using And.intro True.intro valid.2
    | cons action todo =>
      cases action with
      | request ordinal => simpa only [NativeLookupBatch.tickExecute,control,Batch,List.append_nil] using And.intro True.intro valid.2
      | sample job =>
        simp only [NativeLookupBatch.tickExecute,control,Batch]
        exact ⟨⟨begin_source _ _ world _,by simp [NativeLookupChallenge.initialExecute]⟩,
          fun entry member => traced_mono _ world history _ (valid.2 entry member) (List.sublist_append_left _ _)⟩
  | sampling job todo selection =>
    have active : Traced selection world history := by simpa only [control] using valid.1
    have selected := tick job.request.width job.request.rows selection world history active
    simpa only [NativeLookupBatch.tickExecute,control] using after_sample world machine job todo _ _ selected
      (fun entry member => traced_mono _ world history _ (valid.2 entry member) (List.sublist_append_left _ _))

theorem batch_execute (fuel : ℕ) (machine : NativeLookupBatch.Machine babyBearModulus BabyBear6) (world : World)
    (history : List Observation) (valid : Batch world machine history) :
    Batch world (NativeLookupBatch.execute babyBearBasis 31 fuel machine world).1
      (history++(NativeLookupBatch.execute babyBearBasis 31 fuel machine world).2) := by
  induction fuel generalizing machine history with
  | zero => simpa only [NativeLookupBatch.execute,List.append_nil] using valid
  | succ fuel ih =>
    simpa only [NativeLookupBatch.execute,List.append_assoc] using ih _ _ (batch_tick machine world history valid)

theorem batch_initialized (fuel : ℕ) (actions : List (NativeLookupBatch.Action babyBearModulus))
    (transcript : Transcript) (world : World) :
    Batch world (NativeLookupBatch.execute babyBearBasis 31 fuel (NativeLookupBatch.initial actions transcript) world).1
      (NativeLookupBatch.execute babyBearBasis 31 fuel (NativeLookupBatch.initial actions transcript) world).2 := by
  simpa only [List.nil_append] using batch_execute fuel (NativeLookupBatch.initial actions transcript) world []
    (show Batch world (NativeLookupBatch.initial actions transcript) [] from ⟨True.intro,by simp [NativeLookupBatch.initial]⟩)

private theorem consumed_upper (fuel : ℕ) (field : State) (world : World) :
    (NativeFieldVector.execute babyBearModulus fuel field world).1.phase.consumed.length ≤
      field.phase.consumed.length + 4 * fuel := by
  induction fuel generalizing field with
  | zero => simp [NativeFieldVector.execute]
  | succ fuel ih =>
    by_cases done : field.remaining = 0
    · simp [NativeFieldVector.execute, done]
    · simp only [NativeFieldVector.execute, ite_eq_right done]
      have consumed := NativeFieldConsumedPrefix.advance_length babyBearModulus field world
      change _ = field.phase.consumed.length + 4 at consumed
      apply (ih _).trans
      rw [consumed, Nat.mul_succ]
      omega

open NativeFieldFuelLimit (FirstReadSuspension acceptedTrials) in
/-- An overrun in an actual collector gives a suspension event at the first
read of its key in the enclosing execution, even if the collector later finishes. -/
theorem source_overrun_firstRead {A : Type} (program : OracleProgram.Program A) (world : World)
    (field : State) (cap : ℕ) (source : Source field world (OracleProgram.run program world).run.2)
    (excess : 4 * cap < field.phase.consumed.length) :
    world ∈ ⋃ position, FirstReadSuspension program babyBearModulus cap 6 position := by
  obtain ⟨fuel, state, logs⟩ := source
  let initial := NativeFieldVector.initial (start field) 6
  have charge := consumed_upper fuel initial world
  change (NativeFieldVector.execute babyBearModulus fuel initial world).1.phase.consumed.length ≤ 0 + 4 * fuel at charge
  change (NativeFieldVector.execute babyBearModulus fuel initial world).1 = field at state
  rw [state] at charge
  have before : cap < fuel := by omega
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le before.le
  let prefixState := (NativeFieldVector.execute babyBearModulus cap initial world).1
  have pending : prefixState.remaining ≠ 0 := by
    intro done
    have same := state
    rw [eq, NativeFieldVector.execute_add] at same
    change (NativeFieldVector.execute babyBearModulus extra prefixState world).1 = field at same
    rw [NativeFieldVector.execute_complete babyBearModulus extra prefixState world done] at same
    have bounded := consumed_upper cap initial world
    change prefixState.phase.consumed.length ≤ 0 + 4 * cap at bounded
    rw [show prefixState = field from same] at bounded
    omega
  have shortage : acceptedTrials babyBearModulus world field.phase.pending.input 0 cap < 6 := by
    have remaining := NativeFieldFuelLimit.execute_remaining_eq babyBearModulus cap initial world
    change prefixState.remaining = 6 - acceptedTrials babyBearModulus world field.phase.pending.input 0 cap at remaining
    omega
  obtain ⟨rest, rfl⟩ : ∃ rest, fuel = rest + 1 := ⟨fuel - 1, by omega⟩
  have member : Observation.output field.phase.pending.input 0
      (InputIndexedOracle.bytes world field.phase.pending.input 0 4) ∈
      (NativeFieldVector.execute babyBearModulus (rest + 1) initial world).2 := by
    simp only [NativeFieldVector.execute, initial, NativeFieldVector.initial, OfNat.ofNat_ne_zero, ite_false]
    apply List.mem_append_left
    simp only [CanonicalTranscriptSampler.executePrefix, apply_ite Prod.snd, List.append_nil, ite_self]
    exact List.mem_cons_self
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world field.phase.pending.input 0 _
    (by rw [← List.length_pos_iff, InputIndexedOracle.bytes_length]; decide) (logs.subset member)
  exact Set.mem_iUnion.mpr ⟨first.position, field.phase.pending.input, first.selected, shortage⟩

private theorem field_source (selection : Machine BabyBear6) (world : World) (history : List Observation)
    (traced : Traced selection world history) (field : State) (member : field ∈ selectionFields selection) :
    Source field world history := by
  unfold selectionFields at member
  rcases List.mem_append.mp member with completed | active
  · obtain ⟨draw, present, rfl⟩ := List.mem_map.mp completed
    exact (traced.2 draw present).1
  · cases state : selection.control <;> simp only [state, List.mem_singleton, List.not_mem_nil] at active
    · subst field
      simpa only [state] using traced.1
    · subst field
      simpa only [state] using traced.1

open NativeLookupBatch (Action initial jobs) in
open NativeFieldFuelLimit (FirstReadSuspension) in
/-- The coefficient branch of a batch cutoff is covered by the adaptive
first-read tail. The reciprocal branch retains the reached selection. -/
theorem cutoff_firstRead {A : Type} (ambient : OracleProgram.Program A)
    (actions : List (Action babyBearModulus)) (parent : Transcript) (world : World)
    (fuel cap : ℕ) (budget : 4 * actions.length + 4 + (4 * cap * (0 + 2)) * ((jobs actions).length + 1) < 4 * fuel)
    (included : (NativeLookupBatch.execute babyBearBasis 31 fuel (initial actions parent) world).2.Sublist
      (OracleProgram.run ambient world).run.2)
    (cutoff : ∀ next,
      (NativeLookupBatch.execute babyBearBasis 31 fuel (initial actions parent) world).1.control ≠ .finished next) :
    let machine := (NativeLookupBatch.execute babyBearBasis 31 fuel (initial actions parent) world).1
    (∃ selection : Machine BabyBear6,
      ((∃ job ∈ machine.completed, job.selection = selection) ∨
        ∃ job todo, machine.control = .sampling job todo selection) ∧ 0 < selection.rejected) ∨
      world ∈ ⋃ position, FirstReadSuspension ambient babyBearModulus cap 6 position := by
  intro machine
  obtain ⟨selection, reached, overrun⟩ := cutoff_overrun actions parent world fuel 0 (4 * cap) cutoff budget
  rcases overrun with retries | ⟨field, member, excess⟩
  · exact Or.inl ⟨selection, reached, retries⟩
  · right
    have traced := batch_initialized fuel actions parent world
    have selectionTrace : Traced selection world
        (NativeLookupBatch.execute babyBearBasis 31 fuel (initial actions parent) world).2 := by
      rcases reached with ⟨job, present, rfl⟩ | ⟨job, todo, active⟩
      · exact traced.2 job present
      · have activeTrace := traced.1
        change machine.control = .sampling job todo selection at active
        change (match machine.control with
          | .sampling _ _ selection => Traced selection world
              (NativeLookupBatch.execute babyBearBasis 31 fuel (initial actions parent) world).2
          | _ => True) at activeTrace
        rw [active] at activeTrace
        exact activeTrace
    exact source_overrun_firstRead ambient world field cap
      (mono (field_source selection world _ selectionTrace field member) included) excess

end CollectorTrace

end FormalProof4FHE.HasteBoots.NativeLookupBatchFuel
