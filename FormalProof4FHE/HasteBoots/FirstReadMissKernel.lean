module
public import FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw
public import FormalProof4FHE.HasteBoots.EqualityCollectorInputCongruence
public import FormalProof4FHE.HasteBoots.EqualityLogWork
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
public import FormalProof4FHE.HasteBoots.PrivateCoinProgramPrefix
public import FormalProof4FHE.HasteBoots.CountableCoinOuterBound
@[expose] public section

/-! Adaptive kernel for missed base-field equality slices. At the first
positive read of a stream input, a finite family of slice tables is computed
from the earlier observations and the input alone. The event that the
original base-field collector on that stream misses one of them is charged
to the family size at that read, hence to the input bytes and to specified
interpreter work for every private tape and every instruction horizon.

Claimed: the conditional, lifetime and private-coin bounds for an arbitrary
family whose size is at most the input length. Not claimed: that any
protocol event belongs to such a family; no hash event is used or excluded. -/
namespace FormalProof4FHE.HasteBoots.FirstReadMissKernel
open InputIndexedOracle (Input World law)
open NativeTranscript (FieldPhase Observation)
open OracleProgram (Program bind run runPrefix)
open NativeFields (Goldilocks goldilocksModulus)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open NativeRootMessage (Digest)
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev Slices (width vars : ℕ) := Bool × Fin width → PackedZeroEquality.Cell vars → Goldilocks

/-- Slice tables computed from earlier observations and the stream input. -/
abbrev Family (width vars : ℕ) := List Observation → Input → List (Slices width vars)

/-- Canonical collector phase of a stream input. -/
def phase (input : Input) : FieldPhase := ⟨⟨input,fun _ => 0⟩,[],[]⟩

def rate (width vars : ℕ) : ENNReal := (2*width : ℕ)*((vars : ENNReal)/(goldilocksModulus : ℕ))^width

/-- The original collector on `input` misses the fixed slices at some budget. -/
def Missed {width vars : ℕ} (slices : Slices width vars) (input : Input) (world : World) : Prop :=
  ∃ budget, (NativeGoldEqualityVectorLaw.values width vars budget (phase input) world).elim False
    (NativeGoldEqualityVectorLaw.Miss slices)

/-- Any collector phase on the same input with an empty cursor gives the same event. -/
theorem missed_of_phase {width vars : ℕ} (slices : Slices width vars) (actual : FieldPhase) (world : World)
    (cursor : actual.consumed.length = 0)
    (failed : ∃ budget, (NativeGoldEqualityVectorLaw.values width vars budget actual world).elim False
      (NativeGoldEqualityVectorLaw.Miss slices)) : Missed slices actual.pending.input world := by
  obtain ⟨budget,failed⟩ := failed
  refine ⟨budget,?_⟩
  have same := EqualityCollectorInputCongruence.coefficients goldilocksModulus budget (width*vars) actual
    (phase actual.pending.input) world rfl cursor
  unfold NativeGoldEqualityVectorLaw.values at failed ⊢
  rw [← same]
  exact failed

def At {A : Type} {width vars : ℕ} (family : Family width vars) (program : Program A) (position : ℕ) (world : World) : Prop :=
  ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run = some input ∧
    ∃ slices ∈ family (runPrefix position program world).run.2 input, Missed slices input world

/-- Some first positive read misses a slice table of its own family. -/
def Event {A : Type} {width vars : ℕ} (family : Family width vars) (program : Program A) (world : World) : Prop :=
  ∃ input, ∃ first : ProgramFirstStreamRead.First program world input,
    ∃ slices ∈ family (runPrefix first.position program world).run.2 input, Missed slices input world

def score {A : Type} {width vars : ℕ} (family : Family width vars) (packet : (Program A ⊕ A) × List Observation) : ENNReal :=
  match CausalStreamExposure.firstRead OracleProgramMachine.step packet with
  | none => 0
  | some input => ((family packet.2 input).length : ENNReal)*rate width vars

theorem list_bound {width vars : ℕ} (measure : Measure World) (input : Input) (risk : ENNReal)
    (candidates : List (Slices width vars))
    (bounded : ∀ slices ∈ candidates, measure {other | Missed slices input other} ≤ risk) :
    measure {other | ∃ slices ∈ candidates, Missed slices input other} ≤ (candidates.length : ENNReal)*risk := by
  induction candidates with
  | nil => simp
  | cons head tail ih =>
    have split : {other | ∃ slices ∈ head :: tail, Missed slices input other} =
        {other | Missed head input other} ∪ {other | ∃ slices ∈ tail, Missed slices input other} := by
      ext other
      simp only [Set.mem_ofPred_eq,Set.mem_union,List.mem_cons,exists_eq_or_imp]
    rw [split]
    apply (measure_union_le _ _).trans
    apply (add_le_add (bounded head List.mem_cons_self)
      (ih (fun slices member => bounded slices (List.mem_cons_of_mem head member)))).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem conditional {A : Type} {width vars : ℕ} (family : Family width vars) (program : Program A) (position : ℕ)
    (world : World) (dummy : Digest) :
    (law[|{other | (runPrefix position program other).run = (runPrefix position program world).run}])
      {other | At family program position other} ≤ score family (runPrefix position program world).run := by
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
      (fun other => ∃ slices ∈ family (runPrefix position program world).run.2 input, Missed slices input other) (by
        rintro other fiber ⟨otherInput,read,slices,member,missed⟩
        rw [fiber] at read member
        cases Option.some.inj (read.symm.trans selected)
        exact ⟨slices,member,missed⟩)).trans
    apply list_bound
    intro slices _
    exact NativeGoldEqualityVectorLaw.eventual_miss_bound OracleProgramMachine.step replay world dummy width vars (phase input)
      selected slices

theorem score_le {A : Type} {width vars : ℕ} (family : Family width vars)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (packet : (Program A ⊕ A) × List Observation) :
    score family packet ≤ (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal)*rate width vars := by
  unfold score ScalarEquationWork.selectedBytes
  cases CausalStreamExposure.firstRead OracleProgramMachine.step packet with
  | none => simp
  | some input => exact mul_le_mul' (Nat.cast_le.mpr (size packet.2 input)) le_rfl

/-- The event is charged to the stream bytes first read by the program. -/
theorem bound {A : Type} {width vars : ℕ} (family : Family width vars)
    (size : ∀ history input, (family history input).length ≤ input.length) (program : Program A) (dummy : Digest) :
    law {world | Event family program world} ≤
      ∫⁻ world, ScalarEquationWork.totalBytes program world*rate width vars ∂law := by
  have included : {world | Event family program world} ⊆ ⋃ position : ℕ, {world | At family program position world} := by
    rintro world ⟨input,first,slices,member,missed⟩
    exact Set.mem_iUnion.mpr ⟨first.position,input,first.selected,slices,member,missed⟩
  apply (measure_mono included).trans
  apply (measure_iUnion_le _).trans
  have each (position : ℕ) : law {world | At family program position world} ≤
      ∫⁻ world, (ScalarEquationWork.selectedBytes OracleProgramMachine.step (runPrefix position program world).run : ENNReal)*
        rate width vars ∂law :=
    (OracleFiberOuterBound.score_bound (OracleProgram.prefix_replay position program) _ (score family)
      (fun world => conditional family program position world dummy)).trans
      (lintegral_mono (fun world => score_le family size (runPrefix position program world).run))
  apply (ENNReal.tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun position => ((OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program)
    (fun packet => (ScalarEquationWork.selectedBytes OracleProgramMachine.step packet : ENNReal))).mul_const _).aemeasurable)]
  simp only [ScalarEquationWork.totalBytes,ENNReal.tsum_mul_right]
  exact le_rfl

/-- The event persists through program continuation. -/
theorem continued {A B : Type} {width vars : ℕ} (family : Family width vars) (program : Program A) (next : A → Program B)
    (world : World) (occurred : Event family program world) : Event family (bind program next) world := by
  obtain ⟨input,first,slices,member,missed⟩ := occurred
  have same : (runPrefix first.position (bind program next) world).run.2 = (runPrefix first.position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next first.position world _ first.active)
  refine ⟨input,ProgramContinuationPrefix.first first next,slices,?_,missed⟩
  change slices ∈ family (runPrefix first.position (bind program next) world).run.2 input
  rw [same]
  exact member

/-- Fixed-tape bound at one instruction horizon. -/
theorem private_probability {width vars : ℕ} (family : Family width vars)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (code : List Instruction) (publicData : Input) (tape : Tape) (privateData : ClosedByteMachine.Tape → Input)
    (fuel : ℕ) (dummy : Digest) :
    law {world | Event family (privateProgram code publicData tape privateData fuel) world} ≤
      PrivateCoinByteFixed.expectedWork code publicData tape privateData*rate width vars := by
  apply (bound family size _ dummy).trans
  calc
    _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate width vars ∂law := by
      apply lintegral_mono
      intro world
      exact (mul_le_mul' (ScalarLogWork.program_bytes _ world) le_rfl).trans
        ((mul_le_mul' (Nat.cast_le.mpr (ByteScalarLogWork.private_prefix_bytes code publicData tape fuel _ world)) le_rfl).trans
          (mul_le_mul' (le_iSup (fun index => PrivateCoinByteWork.prefixWork code publicData privateData index (tape,world)) fuel) le_rfl))
    _ = _ := lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)

def Joint {width vars : ℕ} (family : Family width vars) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) (execution : Tape × World) : Prop :=
  Event family (privateProgram code publicData execution.1 privateData fuel) execution.2

theorem prefix_bound {width vars : ℕ} (family : Family width vars)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (fuel : ℕ) :
    (coins.prod law) {execution | Joint family code publicData privateData fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate width vars := by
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
    (fun tape => ∫⁻ world, PrivateCoinByteWork.lifetimeWork code publicData privateData (tape,world)*rate width vars ∂law) ?_).trans
  · calc
      _ = ∫⁻ execution, PrivateCoinByteWork.lifetimeWork code publicData privateData execution*rate width vars ∂coins.prod law :=
        (lintegral_prod _ ((PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData).mul_const _).aemeasurable).symm
      _ = PrivateCoinByteWork.expectedWork coins code publicData privateData*rate width vars :=
        lintegral_mul_const _ (PrivateCoinByteWork.lifetimeWork_measurable code publicData privateData)
      _ ≤ _ := le_rfl
  · intro tape
    change law {world | Event family _ world} ≤ _
    rw [same]
    have bounded := private_probability family size code publicData tape privateData fuel dummy
    change _ ≤ ∫⁻ world, PrivateCoinByteFixed.lifetimeWork code publicData tape privateData world*rate width vars ∂law
    rw [lintegral_mul_const _ (PrivateCoinByteFixed.lifetimeWork_measurable code publicData tape privateData)]
    exact bounded

theorem joint_monotone {width vars : ℕ} (family : Family width vars) (code : List Instruction) (publicData : Input)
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
theorem lifetime_bound {width vars : ℕ} (family : Family width vars)
    (size : ∀ history input, (family history input).length ≤ input.length)
    (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | ∃ fuel, Joint family code publicData privateData fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate width vars := by
  have union : {execution | ∃ fuel, Joint family code publicData privateData fuel execution} =
      ⋃ fuel, {execution | Joint family code publicData privateData fuel execution} := by ext execution; simp
  rw [union,(joint_monotone family code publicData privateData).measure_iUnion]
  exact iSup_le (prefix_bound family size coins code publicData privateData dummy)

end
end FormalProof4FHE.HasteBoots.FirstReadMissKernel
