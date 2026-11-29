module
public import FormalProof4FHE.HasteBoots.ClosedByteMachineRootBudget
public import FormalProof4FHE.HasteBoots.OracleProgramMachine
@[expose] public section

/-! Conditional first source/collision failure at a real SHA-512 request.
The posterior includes the full mixed history. Cached calls, partial SHAKE
reads and earlier source freezes use the same existing global world. -/
namespace FormalProof4FHE.HasteBoots.NativeRootFamilyHashStep
open InputIndexedOracle (Input World law sha512)
open NativeRootMessage (Digest)
open NativeTranscript (Observation Execution)
open NativeGoldColumnAuthentication (encoding)
open NativeGoldBatchFamilyAvailability (reconstructed)
open NativeMerkleShapeFamily (shape)
open NativeRootFamilyLifetime (Bad)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section
open scoped Classical

section Encoding

variable {Payload : Type} (enc : MerkleOracle.Encoding Input Digest Payload)

abbrev checkpointState (dummy : Digest) (history : List Observation) :=
  (NativeRootFamilyHistory.reconstruct enc dummy history).2

def BadFor (dummy : Digest) (history : List Observation) : Prop :=
  CheckpointCollision.Bad shape (checkpointState enc dummy history)

theorem safe_iff_not_bad (dummy : Digest) (world : World) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history) :
    CheckpointCollision.Safe enc dummy shape (checkpointState enc dummy history) ↔ ¬BadFor enc dummy history := by
  constructor
  · intro safe bad
    rcases bad with failed | collision
    · simp only [safe.1.2.1, Bool.false_eq_true] at failed
    · exact safe.2 collision
  · intro good
    have audited := NativeRootFamilyAudit.reconstructed_audited_for enc dummy world history truthful
    have clear : (checkpointState enc dummy history).failed = false := by
      cases failed : (checkpointState enc dummy history).failed
      · rfl
      · exact False.elim (good (Or.inl failed))
    exact ⟨⟨audited.1, clear, audited.2 clear⟩, fun collision => good (Or.inr collision)⟩

/-- Safety of a truthful final history supplies safety at every earlier execution cut. -/
theorem safe_prefix (dummy : Digest) (world : World) (earlier later : List Observation)
    (truthful : ObservationReplay.Agrees world later) (growing : earlier.IsPrefix later)
    (safe : CheckpointCollision.Safe enc dummy shape (checkpointState enc dummy later)) :
    CheckpointCollision.Safe enc dummy shape (checkpointState enc dummy earlier) := by
  have prior : ObservationReplay.Agrees world earlier :=
    fun entry member => truthful entry (growing.sublist.subset member)
  apply (safe_iff_not_bad enc dummy world earlier prior).mpr
  intro bad
  exact (safe_iff_not_bad enc dummy world later truthful).mp safe
    (NativeRootFamilyAudit.bad_persistent_for enc dummy world earlier later truthful growing bad)

theorem reconstructed_append_for (dummy : Digest) (before later : List Observation) :
    checkpointState enc dummy (before++later) =
      (later.foldl (NativeRootFamilyState.record enc dummy)
        (NativeRootFamilyHistory.reconstruct enc dummy before)).2 := by
  simp only [checkpointState,NativeRootFamilyHistory.reconstruct,NativeRootFamilyHistory.initial,List.foldl_append]

theorem bad_start_for (dummy : Digest) (before : List Observation) (input : Input) :
    BadFor enc dummy (before++[.start input]) ↔ BadFor enc dummy before := by
  rw [BadFor,reconstructed_append_for]
  rfl

theorem bad_read_for (dummy : Digest) (before : List Observation) (input : Input) (offset : ℕ) (values : Input) :
    BadFor enc dummy (before++[.output input offset values]) ↔ BadFor enc dummy before := by
  rw [BadFor,reconstructed_append_for]
  simp only [List.foldl_cons,List.foldl_nil,NativeRootFamilyState.record]
  split
  · rfl
  · simp only [CheckpointCollision.Bad,RecordRoots.hash_eq,NativeRootFamilyAudit.roots_failed]
    rfl

theorem reconstructed_hash_step_for (dummy : Digest) (before : List Observation) (input : Input) (digest : Digest) :
    checkpointState enc dummy (before++[.hash input (List.ofFn digest)]) =
      CheckpointExecution.afterHash enc dummy shape (checkpointState enc dummy before)
        (JointHashCache.record (JointHashCache.project before) (.hash input (List.ofFn digest))) := by
  rw [reconstructed_append_for]
  simp only [List.foldl_cons,List.foldl_nil,NativeRootFamilyState.record,NativeLazyStateExecution.record]
  change CheckpointExecution.afterHash enc dummy shape (checkpointState enc dummy before)
    (JointHashCache.record (checkpointState enc dummy before).hash (.hash input (List.ofFn digest))) = _
  rw [NativeRootFamilyAudit.reconstructed_hash_for]

def event_for (dummy : Digest) (input : Input) (before : List Observation) (world : World) : Prop :=
  ¬BadFor enc dummy before ∧ BadFor enc dummy (before++[.hash input (List.ofFn (sha512 world input))])

def risk_for (dummy : Digest) (input : Input) (before : List Observation) : ENNReal :=
  CheckpointCollision.loss unifSpec shape (.inr (.inl input)) (checkpointState enc dummy before)

/-- Bound the hash hazard from the log's entry count and input bytes. -/
theorem risk_for_le_log (dummy : Digest) (input : Input) (history : List Observation) :
    risk_for enc dummy input history ≤
      ((3 * history.length + 256 * ClosedByteMachineRootBudget.inputWork history *
        ClosedByteMachineRootBudget.inputWork history : ℕ) : ENNReal) / (2 : ENNReal)^512 := by
  have count : (checkpointState enc dummy history).checkpoints.checkpoints.length =
      64 * (NativeRootFamilyBudget.ledger dummy history).frozen.card := by
    have counted := NativeRootFamilyBudget.fold_counted enc dummy history NativeRootFamilyHistory.initial (by rfl)
    calc
      _ = 64 * (NativeRootFamilyHistory.reconstruct enc dummy history).1.1.frozen.card := counted
      _ = _ := by
        simp only [NativeRootFamilyHistory.reconstruct, NativeRootFamilyBudget.ledger,
          NativeRootFamilyState.fold_parent, NativeRootFamilyHistory.initial]
  rw [risk_for, CheckpointCollision.hash_loss, NativeRootFamilyAudit.reconstructed_hash_for]
  split
  · rw [JointHashKernel.digest_card, Nat.cast_pow, Nat.cast_ofNat]
    apply ENNReal.div_le_div_right
    apply Nat.cast_le.mpr
    rw [count]
    have clamp := Nat.min_le_right (checkpointState enc dummy history).checkpoints.totalNodeBudget
      (2 * (JointHashCache.project history).keys.card + 64 * (NativeRootFamilyBudget.ledger dummy history).frozen.card)
    have keys := ClosedByteMachineRootBudget.hash_keys_le_log history
    have frozen := NativeParentLedgerPools.frozen_card_le dummy history
    obtain ⟨contexts, roots⟩ := ClosedByteMachineRootBudget.observed_pools_card history
    have product := Nat.mul_le_mul contexts roots
    nlinarith
  · exact zero_le

theorem conditional_bound_for {A : Type} {past : World → Execution A} (replay : ObservationReplay.Replayable past)
    (dummy : Digest) (world : World) (input : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | event_for enc dummy input (past world).run.2 other} ≤ risk_for enc dummy input (past world).run.2 := by
  by_cases oldBad : BadFor enc dummy (past world).run.2
  · simp only [event_for,oldBad,not_true_eq_false,false_and,Set.ofPred_false,measure_empty]
    exact zero_le
  · have audited := NativeRootFamilyAudit.reconstructed_audited_for enc dummy world (past world).run.2 (replay.truthful world)
    have clear : (checkpointState enc dummy (past world).run.2).failed = false := by
      have notTrue : (checkpointState enc dummy (past world).run.2).failed ≠ true := fun yes => oldBad (Or.inl yes)
      cases h : (checkpointState enc dummy (past world).run.2).failed <;> simp_all
    have stable := audited.2 clear
    rw [NativeRootFamilyAudit.reconstructed_hash_for] at stable
    have noCollision : ¬CacheHasCollision (JointHashCache.project (past world).run.2).cache := by
      rw [← NativeRootFamilyAudit.reconstructed_hash_for enc dummy (past world).run.2]
      exact fun yes => oldBad (Or.inr yes)
    have cover : {other | event_for enc dummy input (past world).run.2 other} ⊆
        {other | ¬MerklePayloadCheckpoints.StableAt enc dummy shape
          (checkpointState enc dummy (past world).run.2).checkpoints
          (JointHashCache.record (JointHashCache.project (past world).run.2)
            (.hash input (List.ofFn (sha512 other input)))).log} ∪
        {other | CacheHasCollision (JointHashCache.record (JointHashCache.project (past world).run.2)
          (.hash input (List.ofFn (sha512 other input)))).cache} := by
      intro other member
      have bad := member.2
      rw [BadFor,reconstructed_hash_step_for] at bad
      rcases bad with failed | collision
      · have failure := (CheckpointExecution.afterHash_failed_iff enc dummy shape _ _).mp failed
        rcases failure with earlier | unstable
        · rw [clear] at earlier
          contradiction
        · exact Or.inl unstable
      · exact Or.inr collision
    apply (measure_mono cover).trans
    apply (measure_union_le _ _).trans
    have source := JointHashKernel.checkpoint_step replay world input enc dummy shape _ stable
    have collision := JointHashKernel.collision_step replay world input noCollision
    apply (add_le_add source collision).trans
    rw [risk_for,CheckpointCollision.hash_loss,NativeRootFamilyAudit.reconstructed_hash_for]
    by_cases fresh : (JointHashCache.project (past world).run.2).cache input = none
    · simp only [fresh,ite_true,JointHashKernel.digest_card,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
      exact ENNReal.add_div.symm.le
    · simp only [fresh,ite_false,zero_add,le_refl]

theorem event_measurable_for (dummy : Digest) (input : Input) (before : List Observation) :
    MeasurableSet {world | event_for enc dummy input before world} := by
  exact OracleExecutionLaw.event_measurable (OracleProgram.run_replay (.hash input (fun _ => .pure ())))
    (fun result => ¬BadFor enc dummy before ∧ BadFor enc dummy (before++result.2))

/-- A failing completed history has a first failure at a hash request
selected by an actual native execution prefix. -/
theorem first_failure_for {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (world : World)
    (failure : BadFor enc dummy (OracleProgram.run program world).run.2) :
    ∃ position input,
      OracleProgram.nextRequest (OracleProgram.runPrefix position program world).run.1 = some (.hash input) ∧
      event_for enc dummy input (OracleProgram.runPrefix position program world).run.2 world := by
  let step := OracleProgramMachine.step (A := A)
  have emptyTaken (next : OracleProgram.Program A) :
      (OracleProgram.run (OracleMachine.take step 0 next) world).run.2 = [] := by
    cases next <;> rfl
  have reached (fuel : ℕ)
      (failed : BadFor enc dummy (OracleProgram.run (OracleMachine.take step fuel program) world).run.2) :
      ∃ position input,
        OracleProgram.nextRequest (OracleProgram.run (OracleMachine.take step position program) world).run.1 =
          some (.hash input) ∧
        event_for enc dummy input (OracleProgram.run (OracleMachine.take step position program) world).run.2 world := by
    induction fuel with
    | zero =>
      rw [show step = OracleProgramMachine.step from rfl, OracleProgramMachine.take_run] at failed
      have empty : (OracleProgram.runPrefix 0 program world).run.2 = [] := by cases program <;> rfl
      rw [empty] at failed
      rcases failed with flag | collision
      · cases flag
      · exact False.elim (CachedHashCollision.no_collision_empty collision)
    | succ fuel ih =>
      let past := (OracleProgram.run (OracleMachine.take step fuel program) world).run
      by_cases earlier : BadFor enc dummy past.2
      · exact ih earlier
      rw [OracleMachine.take_resume, OracleProgram.run_bind, ObservationReplay.run_bind] at failed
      change BadFor enc dummy
        (past.2 ++ (OracleProgram.run (OracleMachine.resume step 1 past.1) world).run.2) at failed
      cases residual : past.1 with
      | inr value =>
        rw [residual, show (OracleProgram.run (OracleMachine.resume step 1 (.inr value)) world).run.2 = [] from rfl,
          List.append_nil] at failed
        exact False.elim (earlier failed)
      | inl next =>
        rw [residual] at failed
        cases next with
        | pure value =>
          rw [show (OracleProgram.run (OracleMachine.resume step 1 (.inl (.pure value))) world).run.2 = [] from rfl,
            List.append_nil] at failed
          exact False.elim (earlier failed)
        | start input next =>
          change BadFor enc dummy (past.2 ++
            (.start input :: (OracleProgram.run (OracleMachine.take step 0 next) world).run.2)) at failed
          rw [emptyTaken] at failed
          exact False.elim (earlier ((bad_start_for enc dummy past.2 input).mp failed))
        | read input offset count next =>
          let bytes := InputIndexedOracle.bytes world input offset count
          change BadFor enc dummy (past.2 ++
            (.output input offset bytes :: (OracleProgram.run (OracleMachine.take step 0 (next bytes)) world).run.2)) at failed
          rw [emptyTaken] at failed
          exact False.elim (earlier ((bad_read_for enc dummy past.2 input offset _).mp failed))
        | hash input next =>
          let digest := sha512 world input
          change BadFor enc dummy (past.2 ++
            (.hash input (List.ofFn digest) :: (OracleProgram.run (OracleMachine.take step 0 (next digest)) world).run.2)) at failed
          rw [emptyTaken] at failed
          refine ⟨fuel, input, ?_, earlier, failed⟩
          change OracleProgram.nextRequest past.1 = _
          simp only [residual, OracleProgram.nextRequest]
  obtain ⟨fuel, complete⟩ := OracleProgramMachine.complete program world
  have began : BadFor enc dummy (OracleProgram.run (OracleMachine.take step fuel program) world).run.2 :=
    congrArg Prod.snd complete ▸ failure
  simpa only [show step = OracleProgramMachine.step from rfl, OracleProgramMachine.take_run] using reached fuel began

theorem first_unsafe_for {A : Type} (program : OracleProgram.Program A) (dummy : Digest) (world : World)
    (notSafe : ¬CheckpointCollision.Safe enc dummy shape (checkpointState enc dummy (OracleProgram.run program world).run.2)) :
    ∃ position input,
      OracleProgram.nextRequest (OracleProgram.runPrefix position program world).run.1 = some (.hash input) ∧
      event_for enc dummy input (OracleProgram.runPrefix position program world).run.2 world := by
  apply first_failure_for
  by_contra noFailure
  exact notSafe ((safe_iff_not_bad enc dummy world _ ((OracleProgram.run_replay program).truthful world)).2 noFailure)
end Encoding

theorem reconstructed_append (dummy : Digest) (before later : List Observation) :
    reconstructed dummy (before++later) =
      (later.foldl (NativeRootFamilyState.record encoding dummy)
        (NativeRootFamilyHistory.reconstruct encoding dummy before)).2 :=
  reconstructed_append_for encoding dummy before later

theorem bad_start (dummy : Digest) (before : List Observation) (input : Input) :
    Bad dummy (before++[.start input]) ↔ Bad dummy before :=
  bad_start_for encoding dummy before input

theorem bad_read (dummy : Digest) (before : List Observation) (input : Input) (offset : ℕ) (values : Input) :
    Bad dummy (before++[.output input offset values]) ↔ Bad dummy before :=
  bad_read_for encoding dummy before input offset values

theorem reconstructed_hash_step (dummy : Digest) (before : List Observation) (input : Input) (digest : Digest) :
    reconstructed dummy (before++[.hash input (List.ofFn digest)]) =
      CheckpointExecution.afterHash encoding dummy shape (reconstructed dummy before)
        (JointHashCache.record (JointHashCache.project before) (.hash input (List.ofFn digest))) :=
  reconstructed_hash_step_for encoding dummy before input digest

def event (dummy : Digest) (input : Input) (before : List Observation) (world : World) : Prop :=
  ¬Bad dummy before ∧ Bad dummy (before++[.hash input (List.ofFn (sha512 world input))])

def risk (dummy : Digest) (input : Input) (before : List Observation) : ENNReal :=
  CheckpointCollision.loss unifSpec shape (.inr (.inl input)) (reconstructed dummy before)

theorem conditional_bound {A : Type} {past : World → Execution A} (replay : ObservationReplay.Replayable past)
    (dummy : Digest) (world : World) (input : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | event dummy input (past world).run.2 other} ≤ risk dummy input (past world).run.2 :=
  conditional_bound_for encoding replay dummy world input

theorem event_measurable (dummy : Digest) (input : Input) (before : List Observation) :
    MeasurableSet {world | event dummy input before world} :=
  event_measurable_for encoding dummy input before


end
end FormalProof4FHE.HasteBoots.NativeRootFamilyHashStep
