module
public import FormalProof4FHE.HasteBoots.FirstReadMissKernel
public import FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion
@[expose] public section

/-! Adaptive kernel on receipt-completed first-read fibres. A hazard indexed by
a prefix position is assumed to have conditional probability, on the
receipt-completed fibre of that prefix, at most `rate` times the number of
bytes of the stream input first read at that position (zero when the prefix
does not end in a first read). The hazard at some position is then charged to
the first-read bytes of the program, hence to specified interpreter work for
every private tape, and a continuation-stable event is charged for every
instruction horizon.

Claimed: these three generic bounds. Not claimed: that any protocol event is
such a hazard; no hash or receipt event is used or excluded here. -/
namespace FormalProof4FHE.HasteBoots.CompletedFirstReadKernel
open InputIndexedOracle (Input World law)
open NativeTranscript (Observation)
open OracleProgram (Program bind run runPrefix)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- Prefix execution followed by completion of every receipt key it names. -/
abbrev completed {A : Type} (program : Program A) (position : ℕ) :=
  ReceiptCandidateCompletion.extend (fun candidate => runPrefix position program candidate)

/-- Input bytes of the first read selected by a prefix packet, times `rate`. -/
def score {A : Type} (rate : ENNReal) (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal)*rate

/-- A hazard with the conditional bound at every position is charged to the
stream bytes first read by the program. -/
theorem bound {A : Type} (program : Program A) (rate : ENNReal) (hazard : ℕ → World → Prop)
    (conditional : ∀ position world,
      (law[|{other | (completed program position other).run = (completed program position world).run}])
        {other | hazard position other} ≤ score rate (runPrefix position program world).run) :
    law {world | ∃ position, hazard position world} ≤
      ∫⁻ world, ScalarEquationWork.totalBytes program world*rate ∂law := by
  have union : {world | ∃ position, hazard position world} = ⋃ position : ℕ, {world | hazard position world} := by
    ext world
    simp
  rw [union]
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | hazard position world} ≤
      ∫⁻ world, score rate (runPrefix position program world).run ∂law :=
    OracleFiberOuterBound.score_bound (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program))
      _ (fun packet => score rate packet.1.1) (conditional position)
  apply (ENNReal.tsum_le_tsum each).trans
  unfold score
  rw [← lintegral_tsum (fun position => ((OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program)
    (fun packet => (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal))).mul_const _).aemeasurable)]
  simp only [ScalarEquationWork.totalBytes,ENNReal.tsum_mul_right]
  exact le_rfl

/-- Fixed-tape bound at one instruction horizon. -/
theorem private_probability (rate : ENNReal) (hazard : Program State → ℕ → World → Prop)
    (conditional : ∀ (program : Program State) position world,
      (law[|{other | (completed program position other).run = (completed program position world).run}])
        {other | hazard program position other} ≤ score rate (runPrefix position program world).run)
    (code : List Instruction) (publicData : Input) (tape : Tape) (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) :
    law {world | ∃ position, hazard (privateProgram code publicData tape privateData fuel) position world} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData*rate := by
  apply (bound _ rate _ (conditional (privateProgram code publicData tape privateData fuel))).trans
  calc
    _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate ∂law := by
      apply lintegral_mono
      intro world
      exact (mul_le_mul' (ScalarLogWork.program_bytes _ world) le_rfl).trans
        ((mul_le_mul' (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel _ world)) le_rfl).trans
          (mul_le_mul' (le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape,world)) fuel) le_rfl))
    _ = _ := lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)

/-- Private coins at one instruction horizon: the hazard is charged to
expected specified work. -/
theorem prefix_bound (rate : ENNReal) (hazard : Program State → ℕ → World → Prop)
    (conditional : ∀ (program : Program State) position world,
      (law[|{other | (completed program position other).run = (completed program position world).run}])
        {other | hazard program position other} ≤ score rate (runPrefix position program world).run)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) :
    (coins.prod law) {execution : Tape × World |
        ∃ position, hazard (privateProgram code publicData execution.1 privateData fuel) position execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate := by
  let event := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    ∃ position, hazard (privateProgram code publicData (PrivateCoinProgramPrefix.restore fuel values) privateData fuel) position world}
  have same (tape : Tape) : privateProgram code publicData (PrivateCoinProgramPrefix.restore fuel
      (PrivateCoinProgramPrefix.select fuel tape)) privateData fuel = privateProgram code publicData tape privateData fuel :=
    PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  have equal : {execution : Tape × World |
        ∃ position, hazard (privateProgram code publicData execution.1 privateData fuel) position execution.2} =
      {execution : Tape × World | execution.2 ∈ event (PrivateCoinProgramPrefix.select fuel execution.1)} := by
    ext execution
    simp only [event,same,Set.mem_ofPred_eq]
  rw [equal]
  apply (CountableCoinOuterBound.bound coins _ (PrivateCoinProgramPrefix.select_measurable fuel) event
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape,world)*rate ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution*rate ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = PrivateCoinByteWork.expectedWork coins code publicData privateData*rate :=
        lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    change law {world | ∃ position, hazard _ position world} ≤ _
    rw [same]
    have bounded := private_probability rate hazard conditional code publicData tape privateData fuel
    change _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate ∂law
    rw [lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)]
    exact bounded

/-- An event of the machine program that persists through continuation and is
bounded at every instruction horizon is bounded over all horizons. -/
theorem lifetime_bound (event : Program State → World → Prop)
    (continued : ∀ (program : Program State) (next : State → Program State) world,
      event program world → event (bind program next) world)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (budget : ENNReal)
    (bounded : ∀ fuel, (coins.prod law) {execution : Tape × World |
      event (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤ budget) :
    (coins.prod law) {execution : Tape × World |
      ∃ fuel, event (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤ budget := by
  have monotone : Monotone (fun fuel => {execution : Tape × World |
      event (privateProgram code publicData execution.1 privateData fuel) execution.2}) := by
    intro first later ordered execution occurred
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le ordered
    change event (privateProgram code publicData execution.1 privateData (first+extra)) execution.2
    change event (privateProgram code publicData execution.1 privateData first) execution.2 at occurred
    unfold privateProgram at occurred ⊢
    rw [PrivateCoinByteMachine.take_resume]
    exact continued _ _ execution.2 occurred
  have union : {execution : Tape × World |
      ∃ fuel, event (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      ⋃ fuel, {execution : Tape × World |
        event (privateProgram code publicData execution.1 privateData fuel) execution.2} := by
    ext execution
    simp
  rw [union,monotone.measure_iUnion]
  exact iSup_le bounded

end
end FormalProof4FHE.HasteBoots.CompletedFirstReadKernel
