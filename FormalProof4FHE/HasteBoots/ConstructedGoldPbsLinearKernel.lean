module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent
public import FormalProof4FHE.HasteBoots.ClassicalGoldLinearStoppingRate
public import FormalProof4FHE.HasteBoots.CompletedFirstReadKernel
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionLayout
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearResidualFiber
@[expose] public section

/-! Kernel for the common query of the linear check of the final key-switch
radix stage. A witness at a prefix position is an accepted native radix run
inside the program history, at decomposition width 5, whose sampled common
query has a first-zero stop on the residual of one linear relation of the
candidate tables decoded from the program history, with the compression
request of the stop first read at that position, outside the receipt
coverage, receipt collision and context target events of the program. The
witness carries no row claim and no opening alternative.

The single-opening and batch schedulers are fields of the witness; only their
memory type is a parameter of the hazard.

Claimed: every witness yields the hazard of `OriginalGoldLinearStoppingEvent`
for the same program and its own scheduler (`original`); on a
receipt-completed fibre two witnesses, with possibly different schedulers,
have the same stopping table (`table_heq`, `fixed`), hence the conditional
bound `input bytes * rate` with `rate = (7/q)^4 ≤ 1/2^240` (`keyed`,
`conditional`); persistence through continuation outside the three events
(`hazard_continued`); the charge of the hazard of the machine program to
expected specified work at one horizon (`prefix_bound`).
Not claimed: that an accepted verifier run yields a witness (see
`ConstructedGoldPbsLinearSplit`); no bound for the three excluded events. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearKernel
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldLinearPairFiber (Ready)
open NativeGoldLinearReaderCuts (phase)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscriptFraming (Framed)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- The role stage of the final key-switch radix sources. -/
abbrev stage : Stage := .finalCoefficients

/-- An accepted radix run inside the program history whose common query stops
first on a nonzero residual of the history candidate tables, the request of
the stop being first read at `position`. -/
structure Witness {A : Type} (program : Program A) (bundle : Bundle) (Memory : Type) (dummy : Digest) (position : ℕ)
    (world : World) where
  context : Context
  single : NativeGoldPcsProgram.Scheduler Memory
  batch : NativeGoldBatchPcsProgram.Scheduler Memory
  memory : Memory
  reached : Reached Memory
  result : NativeGoldLookupVerification.Outcome Memory
  computed : (run (NativeGoldRadixProgram.program context single batch memory) world).run.1 = .lookup reached result
  observed : (run (NativeGoldRadixProgram.program context single batch memory) world).run.2.Sublist (run program world).run.2
  framed : Framed context.parent
  roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.linear (parameters bundle stage)
  canonical : context.input.config.bits = 5
  layout : NativeGoldRadixLayout.Spec context reached
  query : ExtensionQuery.Broadcast Goldilocks (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
  sampled : NativeGoldCoefficientsQuery.interpret (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
    ⟨reached.linearWork.compression.pairs,none⟩ = some query
  stop : PackedLinearFirstZero.Stop query.query
    (DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix context.input.config.bits : Goldilocks))
    (OriginalGoldLinearCompression.tables bundle stage context world reached layout dummy (run program world).run.2)
  index : Fin reached.linearWork.bound.first.parameters.numVariables.val
  reader : NativeGoldLinearReaders.Reader reached.linearWork.bound.first.parameters.width context.runtime.fieldFuel world
    reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 index.val
  atStop : index.val = stop.index
  first : ProgramFirstStreamRead.First program world (phase reader).pending.input
  atPosition : first.position = position
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world
  contextSafe : ¬ProgramContextTarget.Bad program world

/-- Some accepted radix run over the memory type has a witness at the position. -/
def Hazard {A : Type} (program : Program A) (bundle : Bundle) (Memory : Type) (dummy : Digest) (position : ℕ)
    (world : World) : Prop :=
  Nonempty (Witness program bundle Memory dummy position world)

/-- Rate of the kernel per input byte: the first-zero rate of one width-4 round. -/
def rate : ENNReal := ((7 : ENNReal)/Fintype.card Goldilocks)^4

theorem rate_eq (bundle : Bundle) : OriginalGoldLinearStoppingLaw.rate bundle stage = rate := by
  rw [ClassicalGoldLinearStoppingRate.finalCoefficients,rate,NativeFields.goldilocks_card]

theorem rate_bound : rate ≤ 1/(2 : ENNReal)^240 := by
  rw [rate,NativeFields.goldilocks_card]
  exact ClassicalGoldLinearStoppingRate.four_lane

/-- The reader models of an accepted radix run inside any containing program
outside its context target event. -/
theorem ready {A Memory : Type} (program : Program A) (bundle : Bundle) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.linear (parameters bundle stage))
    (contextSafe : ¬ProgramContextTarget.Bad program world) :
    Ready program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork := by
  have views := NativeGoldLinearProgramViews.radix program ctx single batch memory world reached result computed framed
  have ordered := NativeGoldLinearProgramSequence.radix program ctx single batch memory world reached result computed framed
  have facts := NativeGoldLinearProgramLineage.radix program ctx single batch memory world reached result computed views
  have selected := NativeGoldLinearProgramReaders.radix program ctx single batch memory world reached result computed observed framed
  have cuts := (NativeGoldLinearContextCuts.radix program ctx single batch memory world reached result computed observed
    selected).resolve_right contextSafe
  exact ⟨views,ordered,facts,OriginalGoldLinearContextCuts.upgrade program bundle stage _ world _ cuts roles⟩

/-- The candidate tables of the full history are those of the history before
the first read of any reader of the common query. -/
theorem tables_first {A Memory : Type} (program : Program A) (bundle : Bundle) (ctx : Context) (world : World)
    (reached : Reached Memory) (layout : NativeGoldRadixLayout.Spec ctx reached)
    (cuts : OriginalGoldLinearContextCuts.AtFirst program bundle stage (linearContext ctx reached.assembly reached.relations)
      world reached.linearWork)
    (index : Fin reached.linearWork.bound.first.parameters.numVariables.val)
    (reader : NativeGoldLinearReaders.Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world
      reached.linearWork.bound.parent reached.linearWork.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) (dummy : Digest) :
    OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy (run program world).run.2 =
      OriginalGoldLinearCompression.tables bundle stage ctx world reached layout dummy
        (runPrefix first.position program world).run.2 := by
  obtain ⟨chosen,_,fixed⟩ := OriginalGoldLinearContextCuts.tables_at_cut program bundle stage ctx world reached layout cuts index
  have entry : chosen.entry = reader.entry := Option.some.inj (chosen.atEntry.symm.trans reader.atEntry)
  have same : phase chosen = phase reader := by
    unfold NativeGoldLinearReaderCuts.phase
    rw [entry]
  rw [same] at fixed
  exact fixed first dummy

variable {A Memory : Type} {program : Program A} {bundle : Bundle} {dummy : Digest} {position : ℕ} {world : World}

/-- The stream input of a witness has at least one byte. -/
theorem input_positive (witness : Witness program bundle Memory dummy position world) :
    1 ≤ (phase witness.reader).pending.input.length := by
  rw [show phase witness.reader = NativeGoldNttCompressionLayout.phase witness.reader.entry.1.request from rfl,
    NativeGoldNttCompressionLayout.pending_input]
  simp only [NativeGoldNttCompressionLayout.header,TranscriptFrame.encodeMany,TranscriptFrame.encode,List.length_append,
    List.length_cons]
  omega

/-- The reader models of a witness. -/
theorem models (witness : Witness program bundle Memory dummy position world) :
    Ready program bundle stage (linearContext witness.context witness.reached.assembly witness.reached.relations) world
      witness.reached.linearWork :=
  ready program bundle witness.context witness.single witness.batch witness.memory world witness.reached witness.result
    witness.computed witness.observed witness.framed witness.roles witness.contextSafe

/-- The original common-query record of a witness, with the query of the witness. -/
theorem common (witness : Witness program bundle Memory dummy position world) :
    ∃ common : OriginalGoldLinearValues.Common bundle stage program dummy
        (linearContext witness.context witness.reached.assembly witness.reached.relations) witness.single world
        witness.reached.linearWork witness.reached.linear, common.query = witness.query := by
  obtain ⟨_,⟨common⟩⟩ := OriginalGoldLinearValues.radix bundle stage (Or.inr rfl) program dummy witness.context witness.single
    witness.batch witness.memory world witness.reached witness.result witness.computed witness.roles witness.framed witness.observed
  exact ⟨common,Option.some.inj (common.sampled.symm.trans witness.sampled)⟩

/-- A witness yields the first-zero hazard of the original stopping event for
its own scheduler. -/
theorem original (witness : Witness program bundle Memory dummy position world) :
    OriginalGoldLinearStoppingEvent.Hazard program bundle stage 5 witness.single dummy position world := by
  obtain ⟨⟨query,read,sampled,rows⟩,same⟩ := common witness
  dsimp only at same
  subst same
  exact ⟨⟨⟨witness.context,witness.reached,witness.layout,⟨witness.query,read,sampled,rows⟩,models witness,witness.stop,
    witness.index,witness.reader,witness.atStop,witness.first,witness.atPosition,witness.canonical⟩⟩,witness.safe,
    witness.collisionSafe⟩

/-- The matrix of the stop of a witness erases its stopping table. -/
theorem actual (witness : Witness program bundle Memory dummy position world) :
    OriginalGoldLinearStoppingLaw.killed bundle stage witness.stop.remaining (phase witness.reader) witness.stop.table world := by
  obtain ⟨⟨query,read,sampled,rows⟩,same⟩ := common witness
  dsimp only at same
  subst same
  exact OriginalGoldLinearStoppingLaw.actual program bundle stage witness.context world witness.reached witness.layout
    witness.single dummy ⟨witness.query,read,sampled,rows⟩ (models witness) witness.stop witness.index witness.reader witness.atStop

/-- The stopping table of a witness is erased on its receipt-completed fibre
with conditional probability at most the stopping rate. -/
theorem erased (witness : Witness program bundle Memory dummy position world) :
    (law[|{other | (completed program witness.first.position other).run = (completed program witness.first.position world).run}])
      {other | OriginalGoldLinearStoppingLaw.killed bundle stage witness.stop.remaining (phase witness.reader)
        witness.stop.table other} ≤ OriginalGoldLinearStoppingLaw.rate bundle stage := by
  obtain ⟨⟨query,read,sampled,rows⟩,same⟩ := common witness
  dsimp only at same
  subst same
  exact OriginalGoldLinearStoppingLaw.conditional program bundle stage witness.context world witness.reached witness.layout
    witness.single dummy ⟨witness.query,read,sampled,rows⟩ (models witness) witness.stop witness.index witness.reader witness.first

/-- On the receipt-completed fibre two witnesses have the same stream input. -/
theorem same_input {other : World} (left : Witness program bundle Memory dummy position world)
    (right : Witness program bundle Memory dummy position other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    (phase left.reader).pending.input = (phase right.reader).pending.input := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have leftRead := left.first.selected
  have rightRead := right.first.selected
  rw [left.atPosition] at leftRead
  rw [right.atPosition,old] at rightRead
  exact Option.some.inj (leftRead.symm.trans rightRead)

/-- On the receipt-completed fibre two witnesses, with possibly different
schedulers, have the same stopping table. -/
theorem table_heq {other : World} (left : Witness program bundle Memory dummy position world)
    (right : Witness program bundle Memory dummy position other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    HEq left.stop.table right.stop.table := by
  have same := same_input left right fiber
  have atFirst : (completed program left.first.position other).run = (completed program left.first.position world).run := by
    rw [left.atPosition]
    exact fiber
  have sources := OriginalGoldLinearSourceFiber.original_tables program bundle stage left.context right.context world other
    left.reached right.reached left.layout right.layout (models left) (models right) left.index right.index left.reader
    right.reader same left.first atFirst dummy
  have matched := NativeGoldLinearMatchedSlots.binding program program _ _ world other _ _ (models left).1 (models right).1
    left.index right.index left.reader right.reader same
  have index : left.stop.index = right.stop.index := by
    have ordinal := matched.2.2.1
    have leftStop := left.atStop
    have rightStop := right.atStop
    omega
  have raw := NativeGoldLinearPairFiber.pair_prefix program bundle stage _ _ world other _ _ (models left) (models right)
    left.index right.index left.reader right.reader same left.first atFirst left.safe right.safe left.collisionSafe
  have queries : left.query.query.toList.take left.stop.index = right.query.query.toList.take left.stop.index := by
    rw [QueryRectangularNativeMeaning.interpreted_list _ _ _ _ left.sampled,
      QueryRectangularNativeMeaning.interpreted_list _ _ _ _ right.sampled]
    change (left.reached.linearWork.compression.pairs.map _).take left.stop.index =
      (right.reached.linearWork.compression.pairs.map _).take left.stop.index
    rw [←List.map_take,←List.map_take,←left.atStop]
    exact congrArg (List.map (NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val)) raw
  have transfer (d e : ℕ) (digits : d = e) (radix otherRadix : Goldilocks) (radices : radix = otherRadix)
      (values : Fin (2*d+2) → MatrixFold.Cube (parameters bundle stage).numVariables.val →
        Fin (parameters bundle stage).width.val → Goldilocks)
      (otherValues : Fin (2*e+2) → MatrixFold.Cube (parameters bundle stage).numVariables.val →
        Fin (parameters bundle stage).width.val → Goldilocks)
      (leftStop : PackedLinearFirstZero.Stop left.query.query (DecompositionLinear.relations (d := d) radix) values)
      (rightStop : PackedLinearFirstZero.Stop right.query.query (DecompositionLinear.relations (d := e) otherRadix) otherValues)
      (sameValues : HEq values otherValues) (sameIndex : leftStop.index = rightStop.index)
      (samePrefix : left.query.query.toList.take leftStop.index = right.query.query.toList.take leftStop.index) :
      HEq leftStop.table rightStop.table := by
    cases digits
    cases radices
    exact PackedLinearFirstZero.table_heq leftStop rightStop (eq_of_heq sameValues) sameIndex samePrefix
  exact transfer _ _ sources.1 _ _ (congrArg (fun value => (NativeGoldPbsDigits.radix value : Goldilocks))
    (left.canonical.trans right.canonical.symm)) _ _ left.stop right.stop sources.2 index queries

/-- On the receipt-completed fibre of a witness, the matrix of the stop of any
other witness erases the stopping table of the first. -/
theorem fixed {other : World} (left : Witness program bundle Memory dummy position world)
    (right : Witness program bundle Memory dummy position other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    OriginalGoldLinearStoppingLaw.killed bundle stage left.stop.remaining (phase left.reader) left.stop.table other := by
  have same := same_input left right fiber
  have table := table_heq left right fiber
  have ordinal := (NativeGoldLinearMatchedSlots.binding program program _ _ world other _ _ (models left).1 (models right).1
    left.index right.index left.reader right.reader same).2.2.1
  have count : left.stop.remaining = right.stop.remaining := by
    have leftArity := MatrixFoldFirstZero.arity left.stop.cut
    have rightArity := MatrixFoldFirstZero.arity right.stop.cut
    have leftIndex := left.atStop
    have rightIndex := right.atStop
    omega
  have transfer (n m : ℕ) (equal : n = m)
      (values : MatrixFold.Cube (n+1) → Fin (parameters bundle stage).width.val → Goldilocks)
      (otherValues : MatrixFold.Cube (m+1) → Fin (parameters bundle stage).width.val → Goldilocks)
      (tables : HEq values otherValues) :
      OriginalGoldLinearStoppingLaw.killed bundle stage m (phase right.reader) otherValues other →
      OriginalGoldLinearStoppingLaw.killed bundle stage n (phase left.reader) values other := by
    cases equal
    cases eq_of_heq tables
    exact (OriginalGoldLinearStoppingLaw.input_congr bundle stage n (phase left.reader) (phase right.reader) values other same rfl).mpr
  exact transfer _ _ count left.stop.table right.stop.table table (actual right)

/-- The hazard of a receipt-completed fibre has conditional probability at
most `rate`. -/
theorem keyed (program : Program A) (bundle : Bundle) (Memory : Type) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program bundle Memory dummy position other} ≤ rate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ reference, (completed program position reference).run = (completed program position world).run ∧
      Hazard program bundle Memory dummy position reference
  · obtain ⟨reference,packet,⟨left⟩⟩ := hit
    rw [←packet]
    have restricted := NativeShakeProjection.conditional_event_congr replay reference
      (Hazard program bundle Memory dummy position)
      (fun other => Hazard program bundle Memory dummy position other ∧
        (completed program position other).run = (completed program position reference).run)
      (by intro other same; simp only [same,and_true])
    rw [restricted]
    have included : {other | Hazard program bundle Memory dummy position other ∧
        (completed program position other).run = (completed program position reference).run} ⊆
        {other | OriginalGoldLinearStoppingLaw.killed bundle stage left.stop.remaining (phase left.reader)
          left.stop.table other} := by
      rintro other ⟨⟨right⟩,same⟩
      exact fixed left right same
    apply (measure_mono included).trans
    rw [←rate_eq bundle]
    simpa only [left.atPosition] using erased left
  · have empty := NativeShakeProjection.conditional_event_congr replay world
      (Hazard program bundle Memory dummy position) (fun _ => False) (by
        intro other same
        exact ⟨fun member => hit ⟨other,same,member⟩,False.elim⟩)
    rw [empty]
    simp only [Set.ofPred_false,measure_empty]
    exact zero_le

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional (program : Program A) (bundle : Bundle) (Memory : Type) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program bundle Memory dummy position other} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Hazard program bundle Memory dummy position other) (fun _ => False) (by
      rintro other inside ⟨right⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have selection := right.first.selected
      rw [right.atPosition,old,selected] at selection
      cases selection)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    by_cases positive : 1 ≤ input.length
    · apply (keyed program bundle Memory dummy position world).trans
      calc rate = 1*rate := (one_mul _).symm
        _ ≤ (input.length : ENNReal)*rate := mul_le_mul' (by exact_mod_cast positive) le_rfl
    · have empty := FactorPosteriorMismatch.conditional_mono replay world
        (fun other => Hazard program bundle Memory dummy position other) (fun _ => False) (by
        rintro other inside ⟨right⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have selection := right.first.selected
        rw [right.atPosition,old,selected] at selection
        cases Option.some.inj selection
        exact positive (input_positive right))
      simp only [Set.ofPred_false,measure_empty] at empty
      exact empty.trans zero_le

/-- A witness persists through continuation when the continued program avoids
the receipt and context target events. -/
theorem continued {B : Type} (witness : Witness program bundle Memory dummy position world)
    (next : A → Program B) (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world)
    (contextSafe : ¬ProgramContextTarget.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) bundle Memory dummy position world) := by
  have included : (run program world).run.2.Sublist (run (bind program next) world).run.2 := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  let reader : NativeGoldLinearReaders.Reader witness.reached.linearWork.bound.first.parameters.width
      witness.context.runtime.fieldFuel world witness.reached.linearWork.bound.parent witness.reached.linearWork.compression
      (run (bind program next) world).run.2 witness.index.val :=
    ⟨witness.reader.entry,witness.reader.atEntry,witness.reader.prior,witness.reader.priorEntries,witness.reader.priorCount,
      witness.reader.parent,witness.reader.requested,witness.reader.checked,witness.reader.observed.trans included⟩
  let first : ProgramFirstStreamRead.First (bind program next) world (phase reader).pending.input :=
    ProgramContinuationPrefix.first witness.first next
  have before := ready program bundle witness.context witness.single witness.batch witness.memory world witness.reached witness.result
    witness.computed witness.observed witness.framed witness.roles witness.contextSafe
  have after := ready (bind program next) bundle witness.context witness.single witness.batch witness.memory world witness.reached
    witness.result witness.computed (witness.observed.trans included) witness.framed witness.roles contextSafe
  have old := tables_first program bundle witness.context world witness.reached witness.layout before.2.2.2 witness.index
    witness.reader witness.first dummy
  have new := tables_first (bind program next) bundle witness.context world witness.reached witness.layout after.2.2.2
    witness.index reader first dummy
  have cut : (runPrefix first.position (bind program next) world).run.2 =
      (runPrefix witness.first.position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next witness.first.position world _ witness.first.active)
  rw [cut,←old] at new
  obtain ⟨stop,sameIndex⟩ : ∃ stop : PackedLinearFirstZero.Stop witness.query.query
      (DecompositionLinear.relations (d := witness.reached.bound.geometry.digits.val)
        (NativeGoldPbsDigits.radix witness.context.input.config.bits : Goldilocks))
      (OriginalGoldLinearCompression.tables bundle stage witness.context world witness.reached witness.layout dummy
        (run (bind program next) world).run.2), stop.index = witness.stop.index := by
    rw [new]
    exact ⟨witness.stop,rfl⟩
  exact ⟨{
    context := witness.context
    single := witness.single
    batch := witness.batch
    memory := witness.memory
    reached := witness.reached
    result := witness.result
    computed := witness.computed
    observed := witness.observed.trans included
    framed := witness.framed
    roles := witness.roles
    canonical := witness.canonical
    layout := witness.layout
    query := witness.query
    sampled := witness.sampled
    stop := stop
    index := witness.index
    reader := reader
    atStop := witness.atStop.trans sameIndex.symm
    first := first
    atPosition := witness.atPosition
    safe := safe
    collisionSafe := collisionSafe
    contextSafe := contextSafe }⟩

/-- The hazard persists through continuation outside the receipt and context
target events. -/
theorem hazard_continued {B : Type} (next : A → Program B) (hazard : Hazard program bundle Memory dummy position world)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world)
    (contextSafe : ¬ProgramContextTarget.Bad (bind program next) world) :
    Hazard (bind program next) bundle Memory dummy position world := by
  obtain ⟨witness⟩ := hazard
  exact continued witness next safe collisionSafe contextSafe

/-- Private coins at one instruction horizon: the hazard of the machine
program is charged to expected specified work. -/
theorem prefix_bound (Memory : Type) (bundle : Bundle) (dummy : Digest)
    (coins : Measure PrivateCoinReplay.Tape) (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) :
    (coins.prod law) {execution : PrivateCoinReplay.Tape × World |
        ∃ position, Hazard (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) bundle Memory
          dummy position execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate :=
  CompletedFirstReadKernel.prefix_bound rate
    (fun machine position world => Hazard machine bundle Memory dummy position world)
    (fun machine position world => conditional machine bundle Memory dummy position world)
    coins code publicData privateData fuel

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearKernel
