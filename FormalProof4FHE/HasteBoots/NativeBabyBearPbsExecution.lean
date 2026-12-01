module

public import FormalProof4FHE.HasteBoots.NativeBabyBearRadixProgram
public import FormalProof4FHE.HasteBoots.NativeFieldSuspensionRate

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearPbsExecution

open NativeBabyBearRadixProgram (BabyBearBoundCiphertexts babyBearDecodeBoundCiphertexts
  babyBearBoundScheduleProgram babyBearBoundScheduleProgram_origin babyBearTranscriptOutput)
open NativeBabyBearLookupRegistry (ComparisonSchedule runVerifierStages)
open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

/-- Acceptance of the bound verifier after the attacker supplies the decoded
ciphertexts, the constructed schedule, and its observation log in the ambient run. -/
theorem accepted_schedule {State : Type} (attacker : Program State) (dimension : ℕ)
    (binding : State → NativeBabyBearKeySwitchBinding.Binding) (start : State → Transcript)
    (construct : (state : State) → BabyBearBoundCiphertexts dimension (binding state) → Option ComparisonSchedule)
    (world : World) (returned : Transcript) :
    let verify := fun state => babyBearBoundScheduleProgram dimension (binding state) (start state) (construct state)
    let ambient := bind attacker verify
    let state := (run attacker world).run.1
    (run ambient world).run.1 = some returned →
    ∃ (decoded : BabyBearBoundCiphertexts dimension (binding state)) (schedule : ComparisonSchedule),
      babyBearDecodeBoundCiphertexts dimension (binding state) = some decoded ∧
      construct state decoded = some schedule ∧
      (run (runVerifierStages schedule.stages (start state)) world).run.1 = some returned ∧
      (run ambient world).run.2 =
        (run attacker world).run.2 ++ (run (runVerifierStages schedule.stages (start state)) world).run.2 := by
  intro verify ambient state accepted
  have execution : (run ambient world).run =
      ((run (verify state) world).run.1,
        (run attacker world).run.2 ++ (run (verify state) world).run.2) := by
    unfold ambient
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
  rw [execution] at accepted
  obtain ⟨decoded, schedule, read, made, reached, trace⟩ :=
    babyBearBoundScheduleProgram_origin dimension (binding state) (start state) returned
      (construct state) world accepted
  exact ⟨decoded, schedule, read, made, reached, by rw [execution, trace]⟩

/-- A pointwise classification of the constructed schedules transfers to
wrong-output acceptance of the attacker followed by the bound verifier. -/
theorem wrongOutput_subset {State : Type} (attacker : Program State) (dimension : ℕ)
    (binding : State → NativeBabyBearKeySwitchBinding.Binding) (start : State → Transcript)
    (construct : (state : State) → BabyBearBoundCiphertexts dimension (binding state) → Option ComparisonSchedule)
    (expected : NativePublic.Ciphertext NativeFields.babyBearModulus dimension) (failure : Set World) :
    let verify := fun state => babyBearBoundScheduleProgram dimension (binding state) (start state) (construct state)
    let ambient := bind attacker verify
    (∀ world returned,
      let state := (run attacker world).run.1
      ∀ (decoded : BabyBearBoundCiphertexts dimension (binding state)) (schedule : ComparisonSchedule),
        construct state decoded = some schedule →
        (run (runVerifierStages schedule.stages (start state)) world).run.1 = some returned →
        (run (runVerifierStages schedule.stages (start state)) world).run.2.Sublist (run ambient world).run.2 →
        babyBearTranscriptOutput dimension returned ≠ some expected → world ∈ failure) →
    {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput dimension returned ≠ some expected} ⊆ failure := by
  intro verify ambient classify world member
  obtain ⟨returned, accepted, wrong⟩ := member
  obtain ⟨decoded, schedule, _, made, reached, trace⟩ :=
    accepted_schedule attacker dimension binding start construct world returned accepted
  exact classify world returned decoded schedule made reached (by
    rw [trace]
    exact List.sublist_append_right _ _) wrong

open NativeBabyBearLookupRegistry (Invocation)
open NativeBabyBearLookupLogBudget (Entries SurroundingEntries ComparisonCompressionCoverage
  registeredEntriesQuota preflightEntries algebraEntries packetEntries comparisonSchedule_entries_quota)

/-- An oversized source packet list is rejected before any representative
opening is dispatched. -/
theorem sourceRegistry_rejects_oversized
    (state : NativeDeferredOpeningBatch.State)
    (parameters : Fin state.sources.val.length → NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (openings : List NativeBabyBearBatchTranscript.SourceOpening)
    (oversized : state.sources.val.length < openings.length) :
    NativeBabyBearBatchTranscript.verifySourceRegistry state parameters fuel openings = .pure none := by
  have groups : (NativeDeferredOpeningBatch.usedGroups state).length ≤
      NativeSourceRegistry.groupCount state.sources := by
    unfold NativeDeferredOpeningBatch.usedGroups
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have fewer := groups.trans (NativeDeferredOpeningBatch.groupCount_le state.sources)
  have wrong : openings.length ≠ (NativeDeferredOpeningBatch.usedGroups state).length := by omega
  unfold NativeBabyBearBatchTranscript.verifySourceRegistry
  rw [NativeDeferredOpeningBatch.packetCount_rejected state openings.length wrong]

/-- More proof columns than draws cannot trigger any Merkle authentication. -/
theorem verifyDraws_rejects_oversized
    (geometry : NativeBrakedownParameters.Geometry) (width : ℕ)
    (responses : NativeBabyBearColumnChecks.Responses) (root : Digest)
    {count : ℕ} (draw : Fin count → Fin (2 ^ geometry.height))
    (columns : List NativeBabyBearColumnAuthentication.Column) (oversized : count < columns.length) :
    NativeBabyBearColumnChecks.verifyDraws geometry width responses root draw columns = .pure false := by
  have bound : (NativeColumnLayout.distinctIndices draw).length ≤ count := by
    unfold NativeColumnLayout.distinctIndices
    exact (List.dedup_sublist _).length_le.trans_eq
      (by simpa only [List.length_ofFn] using (List.mergeSort_perm (List.ofFn draw) _).length_eq)
  have wrong : ¬(columns ≠ [] ∧ (NativeColumnLayout.distinctIndices draw).length = columns.length) := by
    intro fit
    omega
  exact ite_eq_right wrong

private theorem packetEntries_le {fuel columns fuelCap columnCap : ℕ}
    (fuelBound : fuel ≤ fuelCap) (columnBound : columns ≤ columnCap) :
    packetEntries fuel columns ≤ packetEntries fuelCap columnCap := by
  have scaled := Nat.mul_le_mul_right 65 columnBound
  unfold packetEntries
  omega

private theorem bindingEntries_le (requests : List NativeBabyBearLookupPrelude.Request)
    (encoded : List NativeLookupRequestWire.Request)
    (slots : ∀ request ∈ requests, request.sourceSlots.length ≤ 2 ^ 16)
    (read : requests.mapM NativeBabyBearLookupChild.wireRequest = some encoded) :
    NativeBabyBearLookupLogBudget.bindingEntries encoded ≤ (2 ^ 16 + 1) * requests.length := by
  induction requests generalizing encoded with
  | nil =>
    simp at read
    subst encoded
    simp [NativeBabyBearLookupLogBudget.bindingEntries]
  | cons request rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at read
    obtain ⟨first, head, computed⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨later, tail, built⟩ := Option.bind_eq_some_iff.mp computed
    change some (first :: later) = some encoded at built
    cases Option.some.inj built
    have firstSlots : first.sourceSlots.val.length = request.sourceSlots.length := by
      unfold NativeBabyBearLookupChild.wireRequest at head
      split at head
      · cases Option.some.inj head
        rfl
      · contradiction
    have firstCap := slots request List.mem_cons_self
    have laterCap := ih later (fun other member => slots other (List.mem_cons_of_mem _ member)) tail
    simp only [NativeBabyBearLookupLogBudget.bindingEntries, List.map_cons, List.sum_cons,
      List.length_cons, Nat.mul_succ, firstSlots]
    unfold NativeBabyBearLookupLogBudget.bindingEntries at laterCap
    omega

private theorem preflightEntries_le (call : Invocation)
    (requests : call.data.requests.val.length ≤ 2 ^ 16)
    (slots : ∀ request ∈ call.data.requests.val, request.sourceSlots.length ≤ 2 ^ 16) :
    preflightEntries call.registry call.data ≤ (2 ^ 16 + 1) * 2 ^ 16 + call.registry.val.length := by
  unfold preflightEntries NativeBabyBearLookupChild.wireRequests
  cases read : call.data.requests.val.mapM NativeBabyBearLookupChild.wireRequest with
  | none => simp
  | some encoded =>
    have bound := (bindingEntries_le call.data.requests.val encoded slots read).trans
      (Nat.mul_le_mul_left _ requests)
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · exact Nat.add_le_add_right bound _
    · simp

/-- Limits used to bound observations even when a lookup rejects partway through
its verifier. The preflight and source-opening caps include malformed packets. -/
structure LookupObservationLimits (call : Invocation) : Prop where
  requestCount : call.data.requests.val.length ≤ 2 ^ 16
  requestSlots : ∀ request ∈ call.data.requests.val, request.sourceSlots.length ≤ 2 ^ 16
  sourceFuel : call.sourceFuel ≤ 2 ^ 16
  sourceQueries : ∀ source ∈ call.registry.val, source.parameters.queries.val ≤ 2 ^ 16
  registry : call.registry.val.length ≤ 2 ^ 32
  dimension : call.params.dimension.val ≤ 63
  lookupFuel : call.params.lookupFuel ≤ 2 ^ 16
  equalityFuel : call.params.equalityFuel ≤ 2 ^ 20
  scalarFuel : call.params.scalarFuel ≤ 2 ^ 16
  helperFuel : call.helperFuel ≤ 2 ^ 16
  helperQueries : call.helper.queries.val ≤ 2 ^ 16

open NativeBabyBearRadixProgram (comparisonRequests scheduledComparison
  canonicalRadixDigitCount_five canonicalRadixDigitCount_eight) in
open NativeBabyBearLinearRisk (canonicalRadixDigitCount) in
/-- Canonical radix scheduling supplies the request, slot, and registry bounds
independently of the multiplicity values and opening packets. -/
theorem LookupObservationLimits.of_scheduledRadix
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (digits borrows : List Digest)
    (registryFits : (digits ++ borrows).length < 2 ^ 64)
    (bits : ℕ) (calibrated : bits = 5 ∨ bits = 8) (positive : 0 < bits)
    (length : NativeUsizeMessage.Usize)
    (counts : Fin (canonicalRadixDigitCount bits positive) → NativeBabyBearColumnAuthentication.Row)
    (comparison : Invocation)
    (flatFits : (NativeBabyBearLookupChild.multiplicities
      (comparisonRequests bits calibrated positive length 1 counts)).length < 2 ^ 64)
    (digitCount : digits.length = canonicalRadixDigitCount bits positive)
    (borrowCount : borrows.length = canonicalRadixDigitCount bits positive + 1)
    (sourceFuel : comparison.sourceFuel ≤ 2 ^ 16)
    (sourceQueries : parameters.queries.val ≤ 2 ^ 16)
    (dimension : comparison.params.dimension.val ≤ 63)
    (lookupFuel : comparison.params.lookupFuel ≤ 2 ^ 16)
    (equalityFuel : comparison.params.equalityFuel ≤ 2 ^ 20)
    (scalarFuel : comparison.params.scalarFuel ≤ 2 ^ 16)
    (helperFuel : comparison.helperFuel ≤ 2 ^ 16)
    (helperQueries : comparison.helper.queries.val ≤ 2 ^ 16) :
    LookupObservationLimits (scheduledComparison parameters digits borrows registryFits
      (comparisonRequests bits calibrated positive length 1 counts) comparison flatFits) := by
  have small : canonicalRadixDigitCount bits positive ≤ 7 := by
    rcases calibrated with rfl | rfl
    · rw [canonicalRadixDigitCount_five]
    · rw [canonicalRadixDigitCount_eight]
      decide
  refine ⟨?_, ?_, sourceFuel, ?_, ?_, dimension,
    lookupFuel, equalityFuel, scalarFuel, helperFuel, helperQueries⟩
  · change (comparisonRequests bits calibrated positive length 1 counts).val.length ≤ _
    simp only [comparisonRequests, NativeBabyBearLookupLogBudget.babyBearComparisonRequests, List.length_ofFn]
    omega
  · intro request member
    change request ∈ (comparisonRequests bits calibrated positive length 1 counts).val at member
    simp only [comparisonRequests, NativeBabyBearLookupLogBudget.babyBearComparisonRequests, List.mem_ofFn] at member
    obtain ⟨limb, rfl⟩ := member
    simp only [NativeBabyBearLookupLogBudget.babyBearComparisonRequest, List.length_ofFn]
    decide
  · intro source member
    change source ∈ (digits ++ borrows).map (fun root => ⟨parameters, root⟩) at member
    obtain ⟨root, _, rfl⟩ := List.mem_map.mp member
    exact sourceQueries
  · change ((digits ++ borrows).map _).length ≤ _
    rw [List.length_map, List.length_append, digitCount, borrowCount]
    omega

theorem LookupObservationLimits.registered_le {call : Invocation} (limits : LookupObservationLimits call)
    (jobs : (call.data.requests.val.map NativeBabyBearLookupPrelude.Request.repetitions).sum ≤ 7) :
    registeredEntriesQuota call (2 ^ 16) ≤ 2 ^ 56 := by
  have scalar := Nat.mul_le_mul limits.dimension (Nat.add_le_add_right limits.scalarFuel 3)
  have helper := packetEntries_le limits.helperFuel limits.helperQueries
  have openings := Nat.mul_le_mul jobs helper
  have hpre := preflightEntries_le call limits.requestCount limits.requestSlots
  have fuel := limits.sourceFuel
  have sourcePacket := packetEntries_le fuel (le_refl (2 ^ 16))
  have sourceCost := Nat.mul_le_mul sourcePacket limits.registry
  change _ ≤ (1 + ((2 ^ 16 + 3) + (2 + 2 ^ 16 * 65))) * 2 ^ 32 at sourceCost
  have hreg := limits.registry
  have hlookup := limits.lookupFuel
  have heq := limits.equalityFuel
  unfold registeredEntriesQuota algebraEntries
  -- Keep the actual opening cost as an atom, reducing only the numeric endpoint.
  change _ ≤ 7 * (1 + ((2 ^ 16 + 3) + (2 + 2 ^ 16 * 65))) at openings
  omega

/-- The three registered comparison calls and their surrounding stages fit the
global observation allowance used in the wrong-output bound. -/
theorem schedule_observations_le (schedule : ComparisonSchedule) (start : Transcript) (world : World)
    (surrounding : SurroundingEntries) (extra : ℕ)
    (covered : ComparisonCompressionCoverage schedule start world surrounding extra)
    (surroundingCap : extra ≤ 2 ^ 60)
    (left : LookupObservationLimits schedule.leftHalf) (right : LookupObservationLimits schedule.rightHalf)
    (final : LookupObservationLimits schedule.finalLookup) :
    Entries (runVerifierStages schedule.stages start) world (2 ^ 64) := by
  have leftCap := left.registered_le (covered.leftCap.trans (by decide : 4 ≤ 7))
  have rightCap := right.registered_le (covered.rightCap.trans (by decide : 4 ≤ 7))
  have finalCap := final.registered_le covered.finalCap
  have surroundingBound := covered.cap.trans surroundingCap
  have bounds : ∀ call ∈ [schedule.leftHalf, schedule.rightHalf, schedule.finalLookup],
      (∀ source ∈ call.registry.val, source.parameters.queries.val ≤ 2 ^ 16) ∧ call.helper.queries.val ≤ 2 ^ 16 := by
    intro call member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨left.sourceQueries, left.helperQueries⟩
    · exact ⟨right.sourceQueries, right.helperQueries⟩
    · exact ⟨final.sourceQueries, final.helperQueries⟩
  exact (comparisonSchedule_entries_quota schedule start world surrounding (2 ^ 16)
    covered.before covered.between covered.beforeFinal covered.afterFinal bounds).trans (by omega)

/-- The verifier log cap transfers through optional decoding and schedule
construction, including both zero-observation rejection branches. -/
theorem boundSchedule_observations_le {A : Type} (attacker : Program A) (dimension cap : ℕ)
    (binding : A → NativeBabyBearKeySwitchBinding.Binding) (start : A → Transcript)
    (construct : (state : A) → BabyBearBoundCiphertexts dimension (binding state) → Option ComparisonSchedule)
    (scheduleCap : ∀ world (decoded : BabyBearBoundCiphertexts dimension (binding (run attacker world).run.1))
        schedule,
      construct (run attacker world).run.1 decoded = some schedule →
      (run (runVerifierStages schedule.stages (start (run attacker world).run.1)) world).run.2.length ≤ cap)
    (world : World) :
    let state := (run attacker world).run.1
    (run (babyBearBoundScheduleProgram dimension (binding state) (start state) (construct state)) world).run.2.length ≤ cap := by
  intro state
  unfold babyBearBoundScheduleProgram
  cases read : babyBearDecodeBoundCiphertexts dimension (binding state) with
  | none => exact Nat.zero_le _
  | some decoded =>
    cases made : construct state decoded with
    | none =>
      rw [Option.bind_some, made]
      exact Nat.zero_le _
    | some schedule =>
      rw [Option.bind_some, made]
      exact scheduleCap world decoded schedule made

/-- A capped collector suspends on the actual execution, with its log
contained in the ambient log. -/
def ObservedFieldSuspension {A : Type} (ambient : Program A) (p : ℕ) : Set World :=
  {world | ∃ count ≤ 36864, ∃ parent label pending,
    let request := NativeFieldVector.request p (2 ^ 16) parent label count
    (run request world).run.1 = .suspended pending ∧
    (run request world).run.2.Sublist (run ambient world).run.2}

theorem ObservedFieldSuspension.of_sublist {A B : Type} {first : Program A} {ambient : Program B}
    {p : ℕ} {world : World} (observed : world ∈ ObservedFieldSuspension first p)
    (included : (run first world).run.2.Sublist (run ambient world).run.2) :
    world ∈ ObservedFieldSuspension ambient p := by
  obtain ⟨count, bound, parent, label, pending, suspended, logged⟩ := observed
  exact ⟨count, bound, parent, label, pending, suspended, logged.trans included⟩

open NativeBabyBearLookupRegistry (VerifierStage) in
/-- A larger stage's acceptance is reproduced by the capped stage unless
the capped stage logs a suspended coefficient request. -/
def StageFuelSimulation (p : ℕ) (world : World) (capped larger : VerifierStage) : Prop :=
  ∀ parent returned, (run (larger.runFrom parent) world).run.1 = some returned →
    (run (capped.runFrom parent) world).run.1 = some returned ∨
      world ∈ ObservedFieldSuspension (capped.runFrom parent) p

open NativeBabyBearLookupRegistry (VerifierStage) in
/-- Stage-by-stage simulation carries the first cutoff through the capped
schedule's actual log. If there is no cutoff, it reproduces the final transcript. -/
theorem stages_fuel_simulation (p : ℕ) (world : World) (capped larger : List VerifierStage)
    (simulation : List.Forall₂ (StageFuelSimulation p world) capped larger)
    (parent returned : Transcript)
    (accepted : (run (runVerifierStages larger parent) world).run.1 = some returned) :
    (run (runVerifierStages capped parent) world).run.1 = some returned ∨
      world ∈ ObservedFieldSuspension (runVerifierStages capped parent) p := by
  induction simulation generalizing parent with
  | nil => exact Or.inl accepted
  | @cons bounded big restB restL simulate tail ih =>
    simp only [runVerifierStages, OracleProgram.run_bind, ObservationReplay.run_bind] at accepted ⊢
    cases reached : (run (big.runFrom parent) world).run.1 with
    | none =>
      rw [reached] at accepted
      contradiction
    | some middle =>
      rw [reached] at accepted
      rcases simulate parent middle reached with reachedCap | suspended
      · rw [reachedCap]
        rcases ih middle accepted with finished | later
        · exact Or.inl finished
        · exact Or.inr (ObservedFieldSuspension.of_sublist later (by
            simp only [OracleProgram.run_bind, ObservationReplay.run_bind, reachedCap,
              Option.elim_some]
            exact List.sublist_append_right _ _))
      · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (by
          simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
          exact List.sublist_append_left _ _))

/-- A successful larger schedule uses the same decoded endpoints. Its
wrong-output event transfers through the stage simulation to the capped run. -/
theorem boundSchedule_wrongOutput_fuel_transfer {A : Type} (attacker : Program A)
    (dimension p : ℕ) (binding : A → NativeBabyBearKeySwitchBinding.Binding) (start : A → Transcript)
    (capped larger : (state : A) → BabyBearBoundCiphertexts dimension (binding state) → Option ComparisonSchedule)
    (expected : NativePublic.Ciphertext NativeFields.babyBearModulus dimension)
    (simulation : ∀ world,
      let state := (run attacker world).run.1
      ∀ (decoded : BabyBearBoundCiphertexts dimension (binding state)) big,
        larger state decoded = some big →
        ∃ small, capped state decoded = some small ∧
          List.Forall₂ (StageFuelSimulation p world) small.stages big.stages) :
    let program := fun make => bind attacker
      (fun state => babyBearBoundScheduleProgram dimension (binding state) (start state) (make state))
    let bad := fun execution => {world | ∃ returned, (run execution world).run.1 = some returned ∧
      babyBearTranscriptOutput dimension returned ≠ some expected}
    bad (program larger) ⊆ bad (program capped) ∪ ObservedFieldSuspension (program capped) p := by
  intro program bad world member
  obtain ⟨returned, accepted, wrong⟩ := member
  obtain ⟨decoded, big, read, made, reached, _⟩ :=
    accepted_schedule attacker dimension binding start larger world returned accepted
  obtain ⟨small, built, simulates⟩ := simulation world decoded big made
  let state := (run attacker world).run.1
  let schedule := runVerifierStages small.stages (start state)
  have runCap : (run (program capped) world).run =
      ((run schedule world).run.1, (run attacker world).run.2 ++ (run schedule world).run.2) := by
    unfold program
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
    change ((run (babyBearBoundScheduleProgram dimension (binding state) (start state) (capped state)) world).run.1,
      (run attacker world).run.2 ++
        (run (babyBearBoundScheduleProgram dimension (binding state) (start state) (capped state)) world).run.2) = _
    rw [babyBearBoundScheduleProgram, read, Option.bind_some, built, Option.elim_some]
  rcases stages_fuel_simulation p world small.stages big.stages simulates (start state) returned reached with reachedCap | suspended
  · exact Or.inl ⟨returned, (congrArg Prod.fst runCap).trans reachedCap, wrong⟩
  · exact Or.inr (ObservedFieldSuspension.of_sublist suspended (by
      rw [runCap]
      exact List.sublist_append_right _ _))

open MeasureTheory in
open InputIndexedOracle (Input law) in
open ClosedByteMachine (Instruction State Tape take initialise) in
/-- Charge all observed suspended prime or extension coefficient collectors
of the selected field in a capped attacker–verifier execution. -/
theorem observed_field_suspension_le_work {A : Type}
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (verify : State → Program A) (p : ℕ)
    (field : p = NativeFields.babyBearModulus ∨ p = NativeFields.goldilocksModulus) :
    let attacker := take code publicData fuel (initialise code privateData)
    let ambient := bind attacker verify
    (∀ world, (run (verify (run attacker world).run.1) world).run.2.length ≤ 2 ^ 64) →
    law (ObservedFieldSuspension ambient p) ≤
      (1 / (2 : ENNReal)^191) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  intro attacker ambient capped
  let work := ClosedByteMachineWork.expectedWork code publicData privateData
  have valid : 1 < p := by rcases field with rfl | rfl <;> decide +kernel
  have covered : ObservedFieldSuspension ambient p ⊆
        ⋃ position, NativeFieldFuelLimit.FirstReadSuspension ambient p (2 ^ 16) 36864 position := by
    intro world member
    obtain ⟨count, bound, parent, label, pending, suspended, observed⟩ := member
    exact NativeFieldFuelLimit.request_suspended_covered ambient p (2 ^ 16) count 36864 parent label world
      pending bound (by decide) valid suspended observed
  have tail := NativeFieldSuspensionRate.calibrated_firstRead_le ambient p 36864 field le_rfl
  have charge := NativeBabyBearRadixProgram.babyBear_observationCharge_le_work
    code publicData privateData fuel verify (2 ^ 64) (1 / (2 : ENNReal)^256) capped
  rw [Nat.cast_pow, Nat.cast_ofNat] at charge
  have one : 1 ≤ work := (by norm_num : (1 : ENNReal) ≤ 4).trans
    (ClosedByteMachineWork.four_le_expectedWork code publicData privateData)
  have budget : work + (2 : ENNReal)^64 ≤ (2 : ENNReal)^65 * work := calc
    _ ≤ work + (2 : ENNReal)^64 * work := add_le_add le_rfl (le_mul_of_one_le_right' one)
    _ = (1 + (2 : ENNReal)^64) * work := by rw [add_mul, one_mul]
    _ ≤ _ := mul_le_mul' (by norm_num) le_rfl
  have rate : (1 / (2 : ENNReal)^256) * 2^65 = 1 / 2^191 := by
    rw [show 256 = 65 + 191 by decide, pow_add, one_div,
      ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
    calc
      _ = ((2 : ENNReal)^65 * (2^65)⁻¹) * (2^191)⁻¹ := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul, one_div]
  calc
    _ ≤ _ := (measure_mono covered).trans (tail.trans charge)
    _ ≤ (1 / (2 : ENNReal)^256) * (2^65 * work) := mul_le_mul' le_rfl budget
    _ = _ := by rw [← mul_assoc, rate]

open MeasureTheory in
open InputIndexedOracle (Input law) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open NativeBabyBearRadixProgram (babyBearBlindRotationEndpointFailure babyBearBlindRotationEndpointFailure_le_work
  babyBearNttArithmeticFailure babyBearNttArithmeticFailure_le_work babyBearNttRootsAt babyBearKeySwitchNttTransform
  BabyBearProductArithmeticFailure babyBearProductArithmeticFailure_le_work babyBearPublicBlindRotations
  BabyBearExtractionArithmeticFailure babyBearExtractionArithmeticFailure_le_observations
  babyBearExtraction_observationCharge_le_work babyBearExtraction_observationAllowance) in
/-- The four closed-byte-machine arithmetic charges also apply when the
verifier can reject during ciphertext decoding or schedule construction. -/
theorem wrongOutput_arithmetic_le_work_with_extra
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (binding : State → NativeBabyBearKeySwitchBinding.Binding) (start : State → Transcript)
    (construct : (state : State) → BabyBearBoundCiphertexts 728 (binding state) → Option ComparisonSchedule)
    (stride : ℕ)
    (key : NativePBS.PublicKey NativeFields.babyBearModulus 1024 728 4
      (NativeBabyBearLinearRisk.canonicalRadixDigitCount 5 (by decide)))
    (input : NativePBS.Inputs NativeFields.babyBearModulus 728) (profile dummy : NativeRootMessage.Digest) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun state => babyBearBoundScheduleProgram 728 (binding state) (start state) (construct state)
    let ambient := bind attacker verify
    let expected := CanonicalPBS.evaluate 8 5 stride (by decide) key input
    let rotations := babyBearPublicBlindRotations stride input
    let endpoint := babyBearBlindRotationEndpointFailure ambient profile dummy rotations
    let ntt := babyBearNttArithmeticFailure ambient profile dummy (babyBearNttRootsAt dummy 3)
      (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val)) babyBearKeySwitchNttTransform
    let product := BabyBearProductArithmeticFailure ambient dummy
    let extraction := BabyBearExtractionArithmeticFailure ambient dummy 728
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    ∀ (remaining additional : Set World),
    (∀ world (decoded : BabyBearBoundCiphertexts 728 (binding (run attacker world).run.1)) schedule,
      construct (run attacker world).run.1 decoded = some schedule →
      (run (runVerifierStages schedule.stages (start (run attacker world).run.1)) world).run.2.length ≤ 2 ^ 64) →
    (∀ world returned, (run ambient world).run.1 = some returned →
      let state := (run attacker world).run.1
      ∀ (decoded : BabyBearBoundCiphertexts 728 (binding state)) (schedule : ComparisonSchedule),
        construct state decoded = some schedule →
        (run (runVerifierStages schedule.stages (start state)) world).run.1 = some returned →
        (run (runVerifierStages schedule.stages (start state)) world).run.2.Sublist (run ambient world).run.2 →
        babyBearTranscriptOutput 728 returned ≠ some expected →
        world ∉ endpoint → world ∉ ntt → world ∉ product → world ∉ extraction → world ∈ remaining) →
    additional ⊆ remaining →
    law ({world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some expected} ∪ additional) ≤
      law remaining + (3 / (2 : ENNReal)^134) * work := by
  intro attacker verify ambient expected rotations endpoint ntt product extraction work remaining additional scheduleCap classify additionalCovered
  have capped := boundSchedule_observations_le attacker 728 (2 ^ 64) binding start construct scheduleCap
  have includes : {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some expected} ⊆
      remaining ∪ (((endpoint ∪ ntt) ∪ product) ∪ extraction) := by
    rintro world ⟨returned, accepted, wrong⟩
    by_cases atEndpoint : world ∈ endpoint
    · exact Or.inr (Or.inl (Or.inl (Or.inl atEndpoint)))
    by_cases atNtt : world ∈ ntt
    · exact Or.inr (Or.inl (Or.inl (Or.inr atNtt)))
    by_cases atProduct : world ∈ product
    · exact Or.inr (Or.inl (Or.inr atProduct))
    by_cases atExtraction : world ∈ extraction
    · exact Or.inr (Or.inr atExtraction)
    obtain ⟨decoded, schedule, _, made, reached, log⟩ :=
      accepted_schedule attacker 728 binding start construct world returned accepted
    have included : (run (runVerifierStages schedule.stages (start (run attacker world).run.1)) world).run.2.Sublist
        (run ambient world).run.2 := by
      rw [log]
      exact List.sublist_append_right _ _
    exact Or.inl (classify world returned accepted decoded schedule made reached included wrong
      atEndpoint atNtt atProduct atExtraction)
  have endpointBound : law endpoint ≤ (1 / (2 : ENNReal)^133) * work :=
    babyBearBlindRotationEndpointFailure_le_work code publicData privateData fuel verify profile dummy rotations capped
  have nttBound : law ntt ≤ (1 / (2 : ENNReal)^137) * work :=
    babyBearNttArithmeticFailure_le_work code publicData privateData fuel verify profile dummy
      babyBearKeySwitchNttTransform capped
  have productBound : law product ≤ (1 / (2 : ENNReal)^136) * work :=
    babyBearProductArithmeticFailure_le_work code publicData privateData fuel verify dummy capped
  have extractionBound : law extraction ≤ (1 / (2 : ENNReal)^136) * work := by
    have charged := babyBearExtraction_observationCharge_le_work code publicData privateData fuel verify (2^64) capped
    have allowed := babyBearExtraction_observationAllowance work (2^64)
      (ClosedByteMachineWork.four_le_expectedWork code publicData privateData) le_rfl
    exact (babyBearExtractionArithmeticFailure_le_observations ambient dummy 728).trans
      ((add_le_add charged charged).trans allowed)
  have first := (measure_union_le endpoint ntt).trans (add_le_add endpointBound nttBound)
  have prefixBound := (measure_union_le _ _).trans (add_le_add first productBound)
  have arithmetic : law (((endpoint ∪ ntt) ∪ product) ∪ extraction) ≤ (3 / (2 : ENNReal)^134) * work := by
    refine ((measure_union_le _ _).trans (add_le_add prefixBound extractionBound)).trans ?_
    rw [← add_mul, ← add_mul, ← add_mul]
    have rate : (1 / (2 : NNReal)^133) + 1 / 2^137 + 1 / 2^136 + 1 / 2^136 ≤ 3 / 2^134 := by
      apply NNReal.coe_le_coe.mp
      push_cast
      norm_num
    have rateENN : (1 / (2 : ENNReal)^133) + 1 / 2^137 + 1 / 2^136 + 1 / 2^136 ≤ 3 / 2^134 := by
      simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
        ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^137 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^136 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0)] using ENNReal.coe_le_coe.mpr rate
    exact mul_le_mul' rateENN le_rfl
  apply (measure_mono (Set.union_subset includes (additionalCovered.trans Set.subset_union_left))).trans
  exact (measure_union_le _ _).trans (add_le_add le_rfl arithmetic)

open MeasureTheory in
open InputIndexedOracle (Input law) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open NativeBabyBearRadixProgram (babyBearBlindRotationEndpointFailure babyBearBlindRotationEndpointFailure_le_work
  babyBearNttArithmeticFailure babyBearNttArithmeticFailure_le_work babyBearNttRootsAt babyBearKeySwitchNttTransform
  BabyBearProductArithmeticFailure babyBearProductArithmeticFailure_le_work babyBearPublicBlindRotations
  BabyBearExtractionArithmeticFailure babyBearExtractionArithmeticFailure_le_observations
  babyBearExtraction_observationCharge_le_work babyBearExtraction_observationAllowance) in
/-- Bound the capped verifier’s wrong-output event by the residual and arithmetic charges. -/
theorem wrongOutput_arithmetic_le_work
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (binding : State → NativeBabyBearKeySwitchBinding.Binding) (start : State → Transcript)
    (construct : (state : State) → BabyBearBoundCiphertexts 728 (binding state) → Option ComparisonSchedule)
    (stride : ℕ)
    (key : NativePBS.PublicKey NativeFields.babyBearModulus 1024 728 4
      (NativeBabyBearLinearRisk.canonicalRadixDigitCount 5 (by decide)))
    (input : NativePBS.Inputs NativeFields.babyBearModulus 728) (profile dummy : NativeRootMessage.Digest) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun state => babyBearBoundScheduleProgram 728 (binding state) (start state) (construct state)
    let ambient := bind attacker verify
    let expected := CanonicalPBS.evaluate 8 5 stride (by decide) key input
    let rotations := babyBearPublicBlindRotations stride input
    let endpoint := babyBearBlindRotationEndpointFailure ambient profile dummy rotations
    let ntt := babyBearNttArithmeticFailure ambient profile dummy (babyBearNttRootsAt dummy 3)
      (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val)) babyBearKeySwitchNttTransform
    let product := BabyBearProductArithmeticFailure ambient dummy
    let extraction := BabyBearExtractionArithmeticFailure ambient dummy 728
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    ∀ remaining : Set World,
    (∀ world (decoded : BabyBearBoundCiphertexts 728 (binding (run attacker world).run.1)) schedule,
      construct (run attacker world).run.1 decoded = some schedule →
      (run (runVerifierStages schedule.stages (start (run attacker world).run.1)) world).run.2.length ≤ 2 ^ 64) →
    (∀ world returned,
      let state := (run attacker world).run.1
      ∀ (decoded : BabyBearBoundCiphertexts 728 (binding state)) (schedule : ComparisonSchedule),
        construct state decoded = some schedule →
        (run (runVerifierStages schedule.stages (start state)) world).run.1 = some returned →
        (run (runVerifierStages schedule.stages (start state)) world).run.2.Sublist (run ambient world).run.2 →
        babyBearTranscriptOutput 728 returned ≠ some expected →
        world ∉ endpoint → world ∉ ntt → world ∉ product → world ∉ extraction → world ∈ remaining) →
    law {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some expected} ≤
      law remaining + (3 / (2 : ENNReal)^134) * work := by
  intro attacker verify ambient expected rotations endpoint ntt product extraction work remaining scheduleCap classify
  have bounded := wrongOutput_arithmetic_le_work_with_extra code publicData privateData fuel binding start construct
    stride key input profile dummy remaining ∅ scheduleCap (fun world returned _ => classify world returned)
    (Set.empty_subset remaining)
  simpa only [Set.union_empty] using bounded

open MeasureTheory in
open InputIndexedOracle (Input law) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open NativeBabyBearRadixProgram (babyBearBlindRotationEndpointFailure babyBearBlindRotationEndpointFailure_le_work
  babyBearNttArithmeticFailure babyBearNttArithmeticFailure_le_work babyBearNttRootsAt babyBearKeySwitchNttTransform
  BabyBearProductArithmeticFailure babyBearProductArithmeticFailure_le_work babyBearPublicBlindRotations
  BabyBearExtractionArithmeticFailure babyBearExtractionArithmeticFailure_le_observations
  babyBearExtraction_observationCharge_le_work babyBearExtraction_observationAllowance) in
/-- Transfer the capped verifier's 128-bit bound to a wrong-output event
covered by capped acceptance or an observed coefficient suspension. -/
theorem wrongOutput_work_128
    (code : List Instruction) (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (binding : State → NativeBabyBearKeySwitchBinding.Binding) (start : State → Transcript)
    (construct : (state : State) → BabyBearBoundCiphertexts 728 (binding state) → Option ComparisonSchedule)
    (stride : ℕ)
    (key : NativePBS.PublicKey NativeFields.babyBearModulus 1024 728 4
      (NativeBabyBearLinearRisk.canonicalRadixDigitCount 5 (by decide)))
    (input : NativePBS.Inputs NativeFields.babyBearModulus 728) (profile dummy : NativeRootMessage.Digest) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun state => babyBearBoundScheduleProgram 728 (binding state) (start state) (construct state)
    let ambient := bind attacker verify
    let expected := CanonicalPBS.evaluate 8 5 stride (by decide) key input
    let rotations := babyBearPublicBlindRotations stride input
    let endpoint := babyBearBlindRotationEndpointFailure ambient profile dummy rotations
    let ntt := babyBearNttArithmeticFailure ambient profile dummy (babyBearNttRootsAt dummy 3)
      (fun index => babyBearNttRootsAt dummy (8 + 4 * index.val)) babyBearKeySwitchNttTransform
    let product := BabyBearProductArithmeticFailure ambient dummy
    let extraction := BabyBearExtractionArithmeticFailure ambient dummy 728
    let work := ClosedByteMachineWork.expectedWork code publicData privateData
    let finiteWrongOutput : Set World := {world | ∃ returned, (run ambient world).run.1 = some returned ∧
      babyBearTranscriptOutput 728 returned ≠ some expected}
    ∀ (wrongOutput remaining : Set World) (surrounding : State → SurroundingEntries) (extra : ℕ),
    extra ≤ 2 ^ 60 →
    (∀ world (decoded : BabyBearBoundCiphertexts 728 (binding (run attacker world).run.1)) schedule,
      construct (run attacker world).run.1 decoded = some schedule →
      ComparisonCompressionCoverage schedule (start (run attacker world).run.1) world
        (surrounding (run attacker world).run.1) extra ∧
        LookupObservationLimits schedule.leftHalf ∧ LookupObservationLimits schedule.rightHalf ∧
        LookupObservationLimits schedule.finalLookup) →
    (∀ world returned,
      let state := (run attacker world).run.1
      ∀ (decoded : BabyBearBoundCiphertexts 728 (binding state)) (schedule : ComparisonSchedule),
        construct state decoded = some schedule →
        (run (runVerifierStages schedule.stages (start state)) world).run.1 = some returned →
        (run (runVerifierStages schedule.stages (start state)) world).run.2.Sublist (run ambient world).run.2 →
        babyBearTranscriptOutput 728 returned ≠ some expected →
        world ∉ endpoint → world ∉ ntt → world ∉ product → world ∉ extraction → world ∈ remaining) →
    law remaining ≤ (15 / (2 : ENNReal)^132) * work →
    wrongOutput ⊆ finiteWrongOutput ∪ ObservedFieldSuspension ambient NativeFields.babyBearModulus →
    (2 : ENNReal)^128 * law wrongOutput ≤ work := by
  intro attacker verify ambient expected rotations endpoint ntt product extraction work
    finiteWrongOutput wrongOutput remaining surrounding extra surroundingCap coverage classify residual transfer
  have scheduleCap world decoded schedule made := by
    obtain ⟨covered, left, right, final⟩ := coverage world decoded schedule made
    exact schedule_observations_le schedule _ world _ extra covered surroundingCap left right final
  have capped := boundSchedule_observations_le attacker 728 (2 ^ 64) binding start construct scheduleCap
  have suspended := observed_field_suspension_le_work code publicData privateData fuel verify
    NativeFields.babyBearModulus (Or.inl rfl) capped
  have suspensionAllowance : law (ObservedFieldSuspension ambient NativeFields.babyBearModulus) ≤
      (1 / (2 : ENNReal)^134) * work := suspended.trans
    (mul_le_mul' (by norm_num : 1 / (2 : ENNReal)^191 ≤ 1 / 2^134) le_rfl)
  have charged := wrongOutput_arithmetic_le_work code publicData privateData fuel binding start construct
    stride key input profile dummy remaining scheduleCap classify
  have rateNN : (15 / (2 : NNReal)^132) + 3 / 2^134 + 1 / 2^134 = 1 / 2^128 := by
    apply NNReal.coe_injective
    push_cast
    norm_num
  have rate : (15 / (2 : ENNReal)^132) + 3 / 2^134 + 1 / 2^134 = 1 / 2^128 := by
    simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.coe_div (by positivity : (2 : NNReal)^132 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0)] using
      congrArg (fun value : NNReal => (value : ENNReal)) rateNN
  have bounded : law wrongOutput ≤ (1 / (2 : ENNReal)^128) * work := by
    apply (measure_mono transfer).trans ((measure_union_le _ _).trans _)
    refine (add_le_add (charged.trans (add_le_add residual le_rfl)) suspensionAllowance).trans ?_
    rw [← add_mul, ← add_mul, rate]
  apply (mul_le_mul' (le_refl ((2 : ENNReal)^128)) bounded).trans
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]


end FormalProof4FHE.HasteBoots.NativeBabyBearPbsExecution
