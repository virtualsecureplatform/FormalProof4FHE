module

public import FormalProof4FHE.HasteBoots.NativePrimeRequest
public import FormalProof4FHE.HasteBoots.NativeFieldConsumedPrefix
public import Mathlib.MeasureTheory.Measure.Continuity
public import FormalProof4FHE.HasteBoots.ProgramFirstStreamRead
public import FormalProof4FHE.HasteBoots.OracleFiberOuterBound
public import FormalProof4FHE.HasteBoots.FactorPosteriorMismatch
public import FormalProof4FHE.HasteBoots.ProgramObservationClock

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFieldFuelLimit

open InputIndexedOracle (Input World law)
open NativeFieldVector (State Status request primeRequest)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open OracleProgram (Program run)

/-- Count the canonical candidates below the modulus in a contiguous window of
the phase's byte stream, including positions past an early completion. -/
def acceptedTrials (p : ℕ) (world : World) (key : Input) (offset fuel : ℕ) : ℕ :=
  ((List.ofFn fun i : Fin fuel => InputIndexedOracle.bytes world key
    (offset + i.val * CanonicalByteSampler.byteCount p) (CanonicalByteSampler.byteCount p)).filter
    (fun raw => decide (CanonicalTranscriptSampler.candidate p raw < p))).length

private def candidateCoordinates (p : ℕ) (key : Input) (offset fuel : ℕ) :
    Fin fuel × Fin (CanonicalByteSampler.byteCount p) → InputIndexedOracle.Coordinate :=
  fun index => .inl (key, offset + index.1.val * CanonicalByteSampler.byteCount p + index.2.val)

private theorem candidateCoordinates_injective (p : ℕ) (key : Input) (offset fuel : ℕ) :
    Function.Injective (candidateCoordinates p key offset fuel) := by
  intro left right same
  have positions := congrArg (fun coordinate : InputIndexedOracle.Coordinate =>
    coordinate.elim Prod.snd (fun _ => 0)) same
  change offset + left.1.val * CanonicalByteSampler.byteCount p + left.2.val =
    offset + right.1.val * CanonicalByteSampler.byteCount p + right.2.val at positions
  apply finProdFinEquiv.injective
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm left.1.val, Nat.mul_comm right.1.val] at positions
  omega

open MeasureTheory in
/-- The entire candidate window at a fixed oracle key has the product byte
law. Distinct coordinates follow from the nonoverlapping candidate offsets. -/
theorem candidateWindow_law (p : ℕ) (key : Input) (offset fuel : ℕ) :
    law.map (fun world (index : Fin fuel × Fin (CanonicalByteSampler.byteCount p)) =>
      world (.inl (key, offset + index.1.val * CanonicalByteSampler.byteCount p + index.2.val))) =
      Measure.pi (fun _ : Fin fuel × Fin (CanonicalByteSampler.byteCount p) => InputIndexedOracle.byteLaw) :=
  InputIndexedOracle.finite_coordinates _ (candidateCoordinates_injective p key offset fuel)

open MeasureTheory ProbabilityTheory in
noncomputable def suspensionRisk (p fuel count : ℕ) : ENNReal :=
  uniformOn Set.univ {raw : Fin fuel × Fin (CanonicalByteSampler.byteCount p) → InputIndexedOracle.Byte |
    ((List.ofFn fun candidate : Fin fuel => List.ofFn fun byte => raw (candidate, byte)).filter
      (fun bytes => decide (CanonicalTranscriptSampler.candidate p bytes < p))).length < count}

open MeasureTheory ProbabilityTheory in
/-- A transcript prefix that has not read a SHAKE key leaves its candidate
window distributed exactly as at a fixed fresh key. -/
theorem suspension_given_unseen {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World) (key : Input) (p offset fuel count : ℕ)
    (unseen : CausalStreamExposure.seen (past world).run.2 key = false) :
    (law[|{other | (past other).run = (past world).run}])
      {other | acceptedTrials p other key offset fuel < count} = suspensionRisk p fuel count := by
  let coordinates := candidateCoordinates p key offset fuel
  let sample := CachedOracleResponse.observe coordinates
  have distribution : (law[|{other | (past other).run = (past world).run}]).map sample =
      uniformOn Set.univ := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact CachedOracleResponse.fresh_response _ _ coordinates (candidateCoordinates_injective p key offset fuel)
      (fun index => CausalStreamExposure.unseen_coordinates _ _ unseen _)
  let bad : Set (Fin fuel × Fin (CanonicalByteSampler.byteCount p) → InputIndexedOracle.Byte) :=
    {raw | ((List.ofFn fun candidate : Fin fuel => List.ofFn fun byte => raw (candidate, byte)).filter
      (fun bytes => decide (CanonicalTranscriptSampler.candidate p bytes < p))).length < count}
  have measurableBad : MeasurableSet bad := bad.to_countable.measurableSet
  change (law[|{other | (past other).run = (past world).run}]) (sample ⁻¹' bad) = _
  rw [← Measure.map_apply (CachedOracleResponse.observe_measurable coordinates) measurableBad, distribution]
  rfl

/-- The byte window fails at the actual earliest positive read of its key,
which can belong to the adversary and can start at a nonzero offset. -/
def FirstReadSuspension {A : Type} (program : Program A) (p fuel count position : ℕ) : Set World :=
  {world | ∃ key,
    CausalStreamExposure.firstRead OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some key ∧
    acceptedTrials p world key 0 fuel < count}

open MeasureTheory ProbabilityTheory in
/-- The mass of all first-read suspension events is bounded by the
fixed-window tail times the expected number of observations. -/
theorem firstReadSuspension_le {A : Type} (program : Program A) (p fuel count : ℕ) :
    law (⋃ position, FirstReadSuspension program p fuel count position) ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * suspensionRisk p fuel count ∂law := by
  let rate := suspensionRisk p fuel count
  let score (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
    if (CausalStreamExposure.firstRead OracleProgramMachine.step packet).isSome then rate else 0
  have perPosition (position : ℕ) : law (FirstReadSuspension program p fuel count position) ≤
      ∫⁻ world, score (OracleProgram.runPrefix position program world).run ∂law := by
    let past := OracleProgram.runPrefix position program
    have replay := OracleProgram.prefix_replay position program
    apply OracleFiberOuterBound.score_bound replay
    intro world
    cases chosen : CausalStreamExposure.firstRead OracleProgramMachine.step (past world).run with
    | none =>
      apply (FactorPosteriorMismatch.conditional_mono replay world
        (fun other => other ∈ FirstReadSuspension program p fuel count position) (fun _ => False) ?_).trans
      · simp
      · intro other same hit
        obtain ⟨key, selected, _⟩ := hit
        change CausalStreamExposure.firstRead OracleProgramMachine.step (past other).run = some key at selected
        rw [same, chosen] at selected
        contradiction
    | some key =>
      have unseen : CausalStreamExposure.seen (past world).run.2 key = false := by
        unfold CausalStreamExposure.firstRead at chosen
        split at chosen <;> simp at chosen
        obtain ⟨eligible, rfl⟩ := chosen
        exact eligible.2
      have localBound := suspension_given_unseen replay world key p 0 fuel count unseen
      have comparison := FactorPosteriorMismatch.conditional_mono replay world
        (fun other => other ∈ FirstReadSuspension program p fuel count position)
        (fun other => acceptedTrials p other key 0 fuel < count) (by
          intro other same hit
          obtain ⟨selectedKey, selected, shortage⟩ := hit
          change CausalStreamExposure.firstRead OracleProgramMachine.step (past other).run = some selectedKey at selected
          rw [same, chosen] at selected
          exact Option.some.inj selected ▸ shortage)
      have normalize : {other | other ∈ FirstReadSuspension program p fuel count position} =
          FirstReadSuspension program p fuel count position := by
        ext other
        rfl
      rw [normalize] at comparison
      change _ ≤ score (past world).run
      simpa only [score, chosen, Option.isSome_some, ite_true, rate] using comparison.trans_eq localBound
  calc
    _ ≤ ∑' position, ∫⁻ world, score (OracleProgram.runPrefix position program world).run ∂law :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum perPosition)
    _ = ∫⁻ world, ∑' position, score (OracleProgram.runPrefix position program world).run ∂law := by
      rw [lintegral_tsum]
      intro position
      exact (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable
    _ ≤ _ := by
      apply lintegral_mono
      intro world
      apply ProgramObservationClock.score_sum program world score rate
      · intro packet
        unfold score
        split <;> simp
      · intro packet absent
        simp [score, CausalStreamExposure.firstRead, absent]


private theorem acceptedTrials_succ (p : ℕ) (world : World) (key : Input) (offset fuel : ℕ) :
    acceptedTrials p world key offset (fuel + 1) =
      (if CanonicalTranscriptSampler.candidate p
        (InputIndexedOracle.bytes world key offset (CanonicalByteSampler.byteCount p)) < p then 1 else 0) +
      acceptedTrials p world key (offset + CanonicalByteSampler.byteCount p) fuel := by
  unfold acceptedTrials
  rw [List.ofFn_succ]
  have tail :
      (fun i : Fin fuel => InputIndexedOracle.bytes world key
        (offset + i.succ.val * CanonicalByteSampler.byteCount p) (CanonicalByteSampler.byteCount p)) =
      (fun i : Fin fuel => InputIndexedOracle.bytes world key
        (offset + CanonicalByteSampler.byteCount p + i.val * CanonicalByteSampler.byteCount p)
        (CanonicalByteSampler.byteCount p)) := by
    funext i
    congr 1
    rw [Fin.val_succ, Nat.add_mul, Nat.one_mul]
    omega
  rw [tail]
  by_cases accepted : CanonicalTranscriptSampler.candidate p
      (InputIndexedOracle.bytes world key offset (CanonicalByteSampler.byteCount p)) < p
  · simp [accepted, Nat.add_comm 1]
  · simp [accepted]

/-- Suspension is governed by the accepted candidates in the original SHAKE
window, even when analysis starts with a partially collected field vector. -/
theorem execute_remaining_eq (p fuel : ℕ) (state : State) (world : World) :
    (NativeFieldVector.execute p fuel state world).1.remaining =
      state.remaining -
        acceptedTrials p world state.phase.pending.input state.phase.consumed.length fuel := by
  induction fuel generalizing state with
  | zero => simp [NativeFieldVector.execute, acceptedTrials]
  | succ fuel ih =>
    by_cases done : state.remaining = 0
    · simp [NativeFieldVector.execute, done]
    rw [NativeFieldVector.execute, ite_eq_right done, acceptedTrials_succ, ih]
    let trial := (CanonicalTranscriptSampler.executePrefix p 1 state.phase world).1
    let advanced := NativeFieldVector.advance p state trial
    have key : advanced.phase.pending.input = state.phase.pending.input :=
      congrArg NativeTranscript.Transcript.input (NativeFieldVector.advance_header p state world).1
    have offset : advanced.phase.consumed.length =
        state.phase.consumed.length + CanonicalByteSampler.byteCount p :=
      NativeFieldConsumedPrefix.advance_length p state world
    change advanced.remaining - acceptedTrials p world advanced.phase.pending.input
      advanced.phase.consumed.length fuel = _
    rw [key, offset]
    let raw := InputIndexedOracle.bytes world state.phase.pending.input state.phase.consumed.length
      (CanonicalByteSampler.byteCount p)
    by_cases accepted : CanonicalTranscriptSampler.candidate p raw < p
    · have hit : trial.accepted = some raw := by
        simp [trial, CanonicalTranscriptSampler.executePrefix, NativeTranscript.drawField, raw,
          CanonicalTranscriptSampler.completed, accepted]
      have step : advanced.remaining = state.remaining - 1 := by
        simp [advanced, NativeFieldVector.advance, hit]
      change _ = state.remaining - ((if CanonicalTranscriptSampler.candidate p raw < p then 1 else 0) + _)
      simp only [step, accepted, ite_true, Nat.sub_sub]
    · have miss : trial.accepted = none := by
        simp [trial, CanonicalTranscriptSampler.executePrefix, NativeTranscript.drawField, raw,
          CanonicalTranscriptSampler.paused, CanonicalTranscriptSampler.prepend, accepted]
      have step : advanced.remaining = state.remaining := by
        simp [advanced, NativeFieldVector.advance, miss]
      change _ = state.remaining - ((if CanonicalTranscriptSampler.candidate p raw < p then 1 else 0) + _)
      simp only [step, accepted, ite_false, Nat.zero_add]

theorem request_suspended_iff (p fuel : ℕ) (parent : Transcript) (label : Input)
    (count : ℕ) (world : World) :
    (∃ state, (run (request p fuel parent label count) world).run.1 = .suspended state) ↔
      acceptedTrials p world (NativeTranscript.beginField parent label p count).run.1.pending.input 0 fuel < count := by
  rw [NativeFieldVector.run_request]
  let phase := (NativeTranscript.beginField parent label p count).run.1
  let final := (NativeFieldVector.execute p fuel (NativeFieldVector.initial phase count) world).1
  have remaining : final.remaining = count - acceptedTrials p world phase.pending.input 0 fuel :=
    execute_remaining_eq p fuel (NativeFieldVector.initial phase count) world
  change (∃ state, (NativeFieldVector.finishExecute world final).1 = .suspended state) ↔
    acceptedTrials p world phase.pending.input 0 fuel < count
  by_cases complete : final.remaining = 0
  · simp [NativeFieldVector.finishExecute, complete]
    omega
  · simp [NativeFieldVector.finishExecute, complete]
    omega

/-- The initial candidate read is present in the actual log of a suspended
request as soon as the candidate allowance is positive. -/
theorem request_suspended_initial_read (p fuel count : ℕ) (parent : Transcript) (label : Input)
    (world : World) (state : State) (positive : 0 < fuel)
    (suspended : (run (request p fuel parent label count) world).run.1 = .suspended state) :
    let key := (NativeTranscript.beginField parent label p count).run.1.pending.input
    Observation.output key 0 (InputIndexedOracle.bytes world key 0 (CanonicalByteSampler.byteCount p)) ∈
      (run (request p fuel parent label count) world).run.2 := by
  have required : 0 < count := by
    have shortage := (request_suspended_iff p fuel parent label count world).mp ⟨state, suspended⟩
    omega
  obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra + 1 := ⟨fuel - 1, by omega⟩
  intro key
  rw [NativeFieldVector.run_request]
  unfold NativeFieldVector.driveExecute
  simp only [NativeFieldVector.execute, NativeFieldVector.initial, required.ne', ite_false]
  simp only [List.mem_append]
  refine Or.inr (Or.inl (Or.inl ?_))
  simp only [CanonicalTranscriptSampler.executePrefix, apply_ite Prod.snd, List.append_nil, ite_self]
  exact List.mem_cons_self

/-- Each suspended phase in an ambient observation log is covered by the
same earliest-read union, even when another reader opened the key first. -/
theorem request_suspended_covered {A : Type} (program : Program A) (p fuel count countCap : ℕ)
    (parent : Transcript) (label : Input) (world : World) (state : State)
    (countBound : count ≤ countCap) (positive : 0 < fuel) (valid : 1 < p)
    (suspended : (run (request p fuel parent label count) world).run.1 = .suspended state)
    (included : (run (request p fuel parent label count) world).run.2.Sublist (run program world).run.2) :
    world ∈ ⋃ position, FirstReadSuspension program p fuel countCap position := by
  let key := (NativeTranscript.beginField parent label p count).run.1.pending.input
  let raw := InputIndexedOracle.bytes world key 0 (CanonicalByteSampler.byteCount p)
  have observed := included.subset (request_suspended_initial_read p fuel count parent label world state positive suspended)
  have rawPositive : 0 < raw.length := by
    unfold raw
    rw [InputIndexedOracle.bytes_length]
    exact CanonicalByteSampler.byteCount_positive p valid
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world key 0 raw
    (List.length_pos_iff.mp rawPositive) observed
  exact Set.mem_iUnion.mpr ⟨first.position, key, first.selected,
    ((request_suspended_iff p fuel parent label count world).mp ⟨state, suspended⟩).trans_le countBound⟩

/-- A suspended request whose key was read on the ambient execution enters
the first-read charge, including when the ambient first read preceded the request. -/
theorem request_suspended_mem_firstRead {A : Type} (program : Program A) (p fuel count countCap : ℕ)
    (parent : Transcript) (label : Input) (world : World) (state : State)
    (countBound : count ≤ countCap)
    (suspended : (run (request p fuel parent label count) world).run.1 = .suspended state)
    (seen : CausalStreamExposure.seen (run program world).run.2
      (NativeTranscript.beginField parent label p count).run.1.pending.input = true) :
    world ∈ ⋃ position, FirstReadSuspension program p fuel countCap position := by
  obtain ⟨first⟩ := ProgramFirstStreamRead.recover program world _ seen
  exact Set.mem_iUnion.mpr ⟨first.position, _, first.selected,
    ((request_suspended_iff p fuel parent label count world).mp ⟨state, suspended⟩).trans_le countBound⟩

private theorem request_finished_stable (p lower upper : ℕ) (parent : Transcript) (label : Input)
    (count : ℕ) (world : World) (state : State) (next : Transcript) (log : List Observation)
    (larger : lower ≤ upper)
    (finished : (run (request p lower parent label count) world).run = (.finished state next, log)) :
    (run (request p upper parent label count) world).run = (.finished state next, log) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le larger
  simp only [NativeFieldVector.request_add, finished, NativeFieldVector.finished_resume, List.append_nil]

/-- A completed field request fixes both its returned value and its complete
observation log at every larger candidate allowance. -/
def StableCompletion (program : ℕ → Program Status) : Prop :=
  ∀ lower upper world state next log, lower ≤ upper →
    (run (program lower) world).run = (.finished state next, log) →
    (run (program upper) world).run = (.finished state next, log)

theorem primeRequest_stable (p : ℕ) (parent : Transcript) (label : Input) (count : ℕ) :
    StableCompletion (fun fuel => primeRequest p fuel parent label count) := by
  intro lower upper world state next log larger finished
  exact request_finished_stable p lower upper _ label count world state next log larger finished

theorem typedPrime_stable (p : ℕ) (parent : Transcript) (kind : TypedFieldRequest.Kind)
    (label : Input) (count : Usize) :
    StableCompletion (fun fuel => NativePrimeRequest.request p fuel parent kind label count) := by
  intro lower upper world state next log larger finished
  simp only [NativePrimeRequest.request_eq_collector] at finished ⊢
  exact request_finished_stable p lower upper _ label count.val world state next log larger finished

theorem typedExtension_stable (p degree width : ℕ) (parent : Transcript) (kind : TypedFieldRequest.Kind)
    (label : Input) (count : ℕ) :
    StableCompletion (fun fuel => TypedFieldRequest.extension p degree width fuel parent kind label count) := by
  intro lower upper world state next log larger finished
  exact request_finished_stable p lower upper _ label _ world state next log larger finished

/-- A preceding adaptive computation selects the request and contributes the
same prefix log at each allowance. -/
theorem adaptive_stable {A : Type} (preceding : Program A) (program : A → ℕ → Program Status)
    (stable : ∀ output, StableCompletion (program output)) :
    StableCompletion (fun fuel => OracleProgram.bind preceding (fun output => program output fuel)) := by
  intro lower upper world state next log larger finished
  rw [OracleProgram.run_bind, ObservationReplay.run_bind] at finished ⊢
  let output := (run preceding world).run.1
  let earlier := (run (program output lower) world).run
  have result : earlier.1 = .finished state next := congrArg Prod.fst finished
  have packet : earlier = (.finished state next, earlier.2) := Prod.ext result rfl
  have later := stable output lower upper world state next earlier.2 larger packet
  have logEq : (run preceding world).run.2 ++ earlier.2 = log := congrArg Prod.snd finished
  change ((run (program output upper) world).run.1,
    (run preceding world).run.2 ++ (run (program output upper) world).run.2) = _
  rw [later, logEq]


/-- The event that a completed phase has a specified property of its output,
transcript and observation log. Suspended phases contribute no outcomes. -/
def FinishedEvent (program : ℕ → Program Status)
    (event : State → Transcript → List Observation → Prop) (fuel : ℕ) : Set World :=
  {world | ∃ state next log, (run (program fuel) world).run = (.finished state next, log) ∧ event state next log}

theorem finishedEvent_mono (program : ℕ → Program Status) (stable : StableCompletion program)
    (event : State → Transcript → List Observation → Prop) :
    Monotone (FinishedEvent program event) := by
  intro lower upper larger world member
  obtain ⟨state, next, log, completed, qualifies⟩ := member
  exact ⟨state, next, log, stable lower upper world state next log larger completed, qualifies⟩

/-- The ideal-oracle probability of completing at any finite candidate count
is the supremum of the corresponding finite-prefix probabilities. -/
theorem eventuallyFinished_measure (program : ℕ → Program Status) (stable : StableCompletion program)
    (event : State → Transcript → List Observation → Prop) :
    law (⋃ fuel, FinishedEvent program event fuel) = ⨆ fuel, law (FinishedEvent program event fuel) :=
  (finishedEvent_mono program stable event).measure_iUnion

theorem eventuallyFinished_le (program : ℕ → Program Status) (stable : StableCompletion program)
    (event : State → Transcript → List Observation → Prop) (bound : ENNReal)
    (uniform : ∀ fuel, law (FinishedEvent program event fuel) ≤ bound) :
    law (⋃ fuel, FinishedEvent program event fuel) ≤ bound := by
  rw [eventuallyFinished_measure program stable event]
  exact iSup_le uniform

open MeasureTheory in
/-- A finite-prefix estimate extends to eventually finished executions by
charging the worlds where the prefix still has a suspended phase. -/
theorem eventuallyFinished_le_add_suspension (program : ℕ → Program Status) (stable : StableCompletion program)
    (event : State → Transcript → List Observation → Prop) (cap : ℕ) :
    law (⋃ fuel, FinishedEvent program event fuel) ≤ law (FinishedEvent program event cap) +
      law {world | ∃ pending, (run (program cap) world).run.1 = .suspended pending} := by
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro world member
  obtain ⟨fuel, witnessed⟩ := Set.mem_iUnion.mp member
  by_cases smaller : fuel ≤ cap
  · exact Or.inl (finishedEvent_mono program stable event smaller witnessed)
  cases capStatus : (run (program cap) world).run.1 with
  | suspended pending => exact Or.inr ⟨pending, capStatus⟩
  | finished state next =>
    obtain ⟨later, returned, log, completed, qualifies⟩ := witnessed
    let prefixLog := (run (program cap) world).run.2
    have prefixPacket : (run (program cap) world).run = (.finished state next, prefixLog) :=
      Prod.ext capStatus rfl
    have laterPacket := stable cap fuel world state next prefixLog (by omega) prefixPacket
    rw [completed] at laterPacket
    exact Or.inl ⟨later, returned, log, prefixPacket.trans laterPacket.symm, qualifies⟩

end FormalProof4FHE.HasteBoots.NativeFieldFuelLimit
