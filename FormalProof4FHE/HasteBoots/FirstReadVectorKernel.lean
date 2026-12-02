module
public import FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
@[expose] public section

/-! Adaptive first-read kernel for arbitrary events of a base-field vector
stream. At the first positive read of a stream input, a finite family of
events of the `count`-word Goldilocks vector is computed from the earlier
observations and the input alone. The event that the original base-field
collector on that stream eventually returns a vector in one of them is charged
to the family size at that read times a uniform bound of every member, hence
to the input bytes and to specified interpreter work for every private tape
and every instruction horizon. This generalises `FirstReadMissKernel` from
missed equality slices to arbitrary vector events.

Claimed: the conditional, lifetime and private-coin bounds for an arbitrary
family whose size is at most the input length and whose members all have
uniform probability at most `rate`. Not claimed: that any protocol event
belongs to such a family; no hash event is used or excluded. -/
namespace FormalProof4FHE.HasteBoots.FirstReadVectorKernel
open InputIndexedOracle (Input World law)
open NativeTranscript (FieldPhase Observation)
open OracleProgram (Program bind run runPrefix)
open NativeFields (Goldilocks goldilocksModulus)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open NativeRootMessage (Digest)
open FirstReadMissKernel (phase)
open NativeGoldVectorEventLaw (Collected)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

/-- Vector events computed from earlier observations and the stream input. -/
abbrev Family (count : ℕ) := List Observation → Input → List ((Fin count → Goldilocks) → Prop)

def At {A : Type} {count : ℕ} (family : Family count) (program : Program A) (position : ℕ) (world : World) : Prop :=
  ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run = some input ∧
    ∃ event ∈ family (runPrefix position program world).run.2 input, Collected count event input world

/-- At some first positive read, the collected vector lies in an event of the family computed at that read. -/
def Event {A : Type} {count : ℕ} (family : Family count) (program : Program A) (world : World) : Prop :=
  ∃ input, ∃ first : ProgramFirstStreamRead.First program world input,
    ∃ event ∈ family (runPrefix first.position program world).run.2 input, Collected count event input world

def score {A : Type} {count : ℕ} (family : Family count) (rate : ENNReal) (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  match CausalStreamExposure.firstRead OracleProgramMachine.step packet with
  | none => 0
  | some input => ((family packet.2 input).length : ENNReal)*rate

theorem list_bound {count : ℕ} (measure : Measure World) (input : Input) (risk : ENNReal)
    (candidates : List ((Fin count → Goldilocks) → Prop))
    (bounded : ∀ event ∈ candidates, measure {other | Collected count event input other} ≤ risk) :
    measure {other | ∃ event ∈ candidates, Collected count event input other} ≤ (candidates.length : ENNReal)*risk := by
  induction candidates with
  | nil => simp
  | cons head tail ih =>
    have split : {other | ∃ event ∈ head :: tail, Collected count event input other} =
        {other | Collected count head input other} ∪ {other | ∃ event ∈ tail, Collected count event input other} := by
      ext other
      simp only [Set.mem_ofPred_eq,Set.mem_union,List.mem_cons,exists_eq_or_imp]
    rw [split]
    apply (measure_union_le _ _).trans
    apply (add_le_add (bounded head List.mem_cons_self)
      (ih (fun event member => bounded event (List.mem_cons_of_mem head member)))).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem conditional {A : Type} {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (program : Program A) (position : ℕ)
    (world : World) (dummy : Digest) :
    (law[|{other | (runPrefix position program other).run = (runPrefix position program world).run}])
      {other | At family program position other} ≤ score family rate (runPrefix position program world).run := by
  have replay := OracleProgram.prefix_replay position program
  unfold score
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have included := FactorPosteriorMismatch.conditional_mono replay world (At family program position) (fun _ => False) (by
      rintro other fiber ⟨input,read,_⟩
      rw [fiber,selected] at read
      cases read)
    simpa using included
  | some input =>
    apply (FactorPosteriorMismatch.conditional_mono replay world (At family program position)
      (fun other => ∃ event ∈ family (runPrefix position program world).run.2 input, Collected count event input other) (by
        rintro other fiber ⟨otherInput,read,event,member,missed⟩
        rw [fiber] at read member
        cases Option.some.inj (read.symm.trans selected)
        exact ⟨event,member,missed⟩)).trans
    apply list_bound
    intro event member
    exact (NativeFieldVectorLaw.eventual_le_uniform replay world NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (runPrefix position program world).run.2)
      (NativeGoldBatchFamilyAvailability.reconstructed_hash dummy (runPrefix position program world).run.2)
      goldilocksModulus (by decide +kernel) count (phase input)
      (CausalStreamExposure.firstRead_fresh OracleProgramMachine.step (runPrefix position program world).run
        (phase input).pending.input selected world (phase input).consumed.length) event).trans
      (uniform _ input event member)

theorem score_le {A : Type} {count : ℕ} (family : Family count) (rate : ENNReal)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (packet : (Program A ⊕ A) × List Observation) :
    score family rate packet ≤ (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal)*rate := by
  unfold score ScalarEquationWork.selectedBytes
  cases CausalStreamExposure.firstRead OracleProgramMachine.step packet with
  | none => simp
  | some input => exact mul_le_mul' (Nat.cast_le.mpr (size packet.2 input)) le_rfl

/-- The event is charged to the stream bytes first read by the program. -/
theorem bound {A : Type} {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (size : ∀ history input, (family history input).length ≤ input.length) (program : Program A) (dummy : Digest) :
    law {world | Event family program world} ≤
      ∫⁻ world, ScalarEquationWork.totalBytes program world*rate ∂law := by
  have included : {world | Event family program world} ⊆ ⋃ position : ℕ, {world | At family program position world} := by
    rintro world ⟨input,first,event,member,missed⟩
    exact Set.mem_iUnion.mpr ⟨first.position,input,first.selected,event,member,missed⟩
  apply (measure_mono included).trans
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | At family program position world} ≤
      ∫⁻ world, (ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program world).run : ENNReal)*
        rate ∂law :=
    (OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ (score family rate)
      (fun world => conditional family rate uniform program position world dummy)).trans
      (lintegral_mono (fun world => score_le family rate size (runPrefix position program world).run))
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position => ((OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program)
    (fun packet => (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal))).mul_const _).aemeasurable)]
  simp only [ScalarEquationWork.totalBytes,ENNReal.tsum_mul_right]
  exact le_rfl

/-- The event persists through program continuation. -/
theorem continued {A B : Type} {count : ℕ} (family : Family count) (program : Program A) (next : A → Program B)
    (world : World) (occurred : Event family program world) : Event family (bind program next) world := by
  obtain ⟨input,first,event,member,missed⟩ := occurred
  have same : (runPrefix first.position (bind program next) world).run.2 = (runPrefix first.position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next first.position world _ first.active)
  refine ⟨input,ProgramContinuationPrefix.first first next,event,?_,missed⟩
  change event ∈ family (runPrefix first.position (bind program next) world).run.2 input
  rw [same]
  exact member

/-- Fixed-tape bound at one instruction horizon. -/
theorem private_probability {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (code : List Instruction) (publicData : Input) (tape : Tape) (privateData : ClosedByteMachine.Tape → Input)
    (fuel : ℕ) (dummy : Digest) :
    law {world | Event family (privateProgram code publicData tape privateData fuel) world} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData*rate := by
  apply (bound family rate uniform size _ dummy).trans
  calc
    _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate ∂law := by
      apply lintegral_mono
      intro world
      exact (mul_le_mul' (ScalarLogWork.program_bytes _ world) le_rfl).trans
        ((mul_le_mul' (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel _ world)) le_rfl).trans
          (mul_le_mul' (le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape,world)) fuel) le_rfl))
    _ = _ := lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)

def Joint {count : ℕ} (family : Family count) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) (execution : Tape × World) : Prop :=
  Event family (privateProgram code publicData execution.1 privateData fuel) execution.2

theorem prefix_bound {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (fuel : ℕ) :
    (coins.prod law) {execution | Joint family code publicData privateData fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate := by
  let event := fun values : Fin fuel → InputIndexedOracle.Byte => {world |
    Event family (privateProgram code publicData (PrivateCoinProgramPrefix.restore fuel values) privateData fuel) world}
  have same (tape : Tape) : privateProgram code publicData (PrivateCoinProgramPrefix.restore fuel
      (PrivateCoinProgramPrefix.select fuel tape)) privateData fuel = privateProgram code publicData tape privateData fuel :=
    PrivateCoinProgramPrefix.selected_program code publicData privateData fuel tape
  have equal : {execution | Joint family code publicData privateData fuel execution} =
      {execution : Tape × World | execution.2 ∈ event (PrivateCoinProgramPrefix.select fuel execution.1)} := by
    ext execution
    simp only [event,same,Joint,Set.mem_ofPred_eq]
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
    change law {world | Event family _ world} ≤ _
    rw [same]
    have bounded := private_probability family rate uniform size code publicData tape privateData fuel dummy
    change _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate ∂law
    rw [lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)]
    exact bounded

theorem joint_monotone {count : ℕ} (family : Family count) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) :
    Monotone (fun fuel => {execution | Joint family code publicData privateData fuel execution}) := by
  intro first later ordered execution occurred
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le ordered
  change Event family (privateProgram code publicData execution.1 privateData (first+extra)) execution.2
  change Event family (privateProgram code publicData execution.1 privateData first) execution.2 at occurred
  unfold privateProgram at occurred ⊢
  rw [PrivateCoinByteMachine.take_resume]
  exact continued family _ _ execution.2 occurred

/-- All private tapes and all instruction horizons: the event is charged to
expected specified work at the per-family-member rate. -/
theorem joint_lifetime_bound {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | ∃ fuel, Joint family code publicData privateData fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate := by
  have union : {execution | ∃ fuel, Joint family code publicData privateData fuel execution} =
      ⋃ fuel, {execution | Joint family code publicData privateData fuel execution} := by ext execution; simp
  rw [union,(joint_monotone family code publicData privateData).measure_iUnion]
  exact iSup_le (prefix_bound family rate uniform size coins code publicData privateData dummy)

/-- The lifetime bound with the event stated directly. -/
theorem lifetime_bound {count : ℕ} (family : Family count) (rate : ENNReal)
    (uniform : ∀ history input, ∀ event ∈ family history input,
      Pr{let values ← $ᵗ (Fin count → Goldilocks)}[event values] ≤ rate)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | ∃ fuel, Event family (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate :=
  joint_lifetime_bound family rate uniform size coins code publicData privateData dummy

end
end FormalProof4FHE.HasteBoots.FirstReadVectorKernel
