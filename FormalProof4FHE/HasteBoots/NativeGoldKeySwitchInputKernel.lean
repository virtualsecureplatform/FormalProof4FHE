module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputLifetime
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionKernel
public import FormalProof4FHE.HasteBoots.CompletedFirstReadKernel
public import FormalProof4FHE.HasteBoots.ProgramContinuationPrefix
@[expose] public section

/-! Kernel for the compression rounds of the key-switch known-input stage. A
witness at a prefix position is an accepted run of the stage inside the
program history with one of its compression requests first read at that
position, such that the difference between the candidate table of the
committed source (a decoder applied to the bound context digest, the proof
root and the owner log selected by the prefix history) and the public table,
folded by the earlier compression matrices, is nonzero and is erased by the
matrix of that request. On the receipt-completed fibre the pending input of
the request fixes the round, the context digest, the root, the public words
and the earlier pairs, so the event is one erasure event of the stream.

Claimed: the conditional bound `input bytes * rate` with `rate = (7/q)^4` for
the witnesses of any request width of value 4 and any decoder (`keyed`,
`conditional`), with no factor for the number of rounds; `rate ≤ 1/2^244`;
persistence of a witness through continuation; the charge of the hazard of
the machine program to expected specified work at one horizon
(`prefix_bound`). `Hazard` is the instance at width 4 for a flat reader (read
at side `false`) at natural cell positions.
Not claimed: that any accepted verifier run yields a witness (see
`NativeGoldKeySwitchInputExposure`); no bound for the receipt coverage and
collision events, which every witness excludes. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputKernel
open NativeGoldKeySwitchInput (Context Work)
open NativeGoldKeySwitchInputCandidate (Decoder difference)
open NativeGoldKeySwitchInputLifetime (draw)
open NativeGoldKeySwitchSampling (request phase)
open NativeGoldNttCompressionKernel (Reader)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscriptFraming (Framed)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

/-- An accepted known-input run inside the program history whose compression
request number `ordinal` is first read at `position`, with the erasure of the
incoming difference for the candidate table decoded at the prefix history,
outside the receipt coverage and collision events of the program. -/
structure Witness {A : Type} (program : Program A) (Memory : Type) (width : Usize) {arity : ℕ}
    (decoder : Decoder arity width.val) (position : ℕ) (world : World) where
  ctx : Context
  single : NativeGoldPcsProgram.Scheduler Memory
  memory : Memory
  work : Work
  progress : NativeGoldRelationOpenings.Progress Memory
  computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress)
  observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2
  framed : Framed ctx.parent
  size : ctx.table.values.length ≤ 2048
  ordinal : Fin (ctx.input.parameters 3).numVariables.val
  parent : NativeTranscript.Transcript
  state : NativeFieldVector.State
  after : NativeTranscript.Transcript
  pair : NativeGoldCoefficientsQuery.Pair
  entryAt : work.sampled.entries[ordinal.val]? = some (draw width parent state after pair)
  checked : NativeGoldNttRelationSampling.Checked ctx.fieldFuel world (draw width parent state after pair)
  remaining : ℕ
  table : MatrixFold.Cube (remaining+1) → Fin width.val → Goldilocks
  incoming : ((work.sampled.pairs.take ordinal.val).map (NativeGoldPackedMeaning.pairValue width.val)).foldl
    PackedSumcheckSubclaim.Query.partialFoldStep
      ⟨arity,difference decoder work.bound.context ctx.input.proof.input (runPrefix position program world).run.2
        ctx.table.values⟩ = ⟨remaining+1,table⟩
  nonzero : table ≠ 0
  killed : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue width.val pair) table = 0
  first : ProgramFirstStreamRead.First program world (phase (request width parent)).pending.input
  atPosition : first.position = position
  safe : ¬ProgramReceiptCoverage.Bad program world
  collisionSafe : ¬ProgramReceiptCollision.Bad program world

/-- The request width of the calibrated stage. -/
abbrev four : Usize := ⟨4,by decide⟩

/-- Cube decoder of a flat reader: the table read at side `false` and nominal
width 4 from the source key and owner log, at natural cell positions. -/
def decoder (read : Reader) (arity : ℕ) : Decoder arity 4 :=
  fun context root log cell => read false (context,root) log 4 (FlatMatrixFold.index arity cell).val

/-- Some width-4 known-input run has a witness at the position for the table
of the flat reader on `arity` cube variables. -/
def Hazard {A : Type} (program : Program A) (Memory : Type) (read : Reader) (arity : ℕ) (position : ℕ)
    (world : World) : Prop :=
  Nonempty (Witness program Memory four (decoder read arity) position world)

/-- Rate of the kernel per input byte: the erasure rate of one width-4 round. -/
def rate : ENNReal := ((7 : ENNReal)/Fintype.card Goldilocks)^4

theorem rate_bound : rate ≤ 1/(2 : ENNReal)^244 :=
  NativeGoldKeySwitchSampling.width_four_erasure_rate

variable {A Memory : Type} {program : Program A} {width : Usize} {arity : ℕ} {decoder : Decoder arity width.val}
  {position : ℕ} {world : World}

/-- The stream input of a witness has at least one byte. -/
theorem input_positive (witness : Witness program Memory width decoder position world) :
    1 ≤ (phase (request width witness.parent)).pending.input.length := by
  rw [show phase (request width witness.parent) = NativeGoldNttCompressionLayout.phase (request width witness.parent) from rfl,
    NativeGoldNttCompressionLayout.pending_input]
  simp only [NativeGoldNttCompressionLayout.header,TranscriptFrame.encodeMany,TranscriptFrame.encode,List.length_append,
    List.length_cons]
  omega

/-- On the receipt-completed fibre two witnesses have the same stream input. -/
theorem same_input {other : World} (left : Witness program Memory width decoder position world)
    (right : Witness program Memory width decoder position other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    (phase (request width left.parent)).pending.input = (phase (request width right.parent)).pending.input := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have leftRead := left.first.selected
  have rightRead := right.first.selected
  rw [left.atPosition] at leftRead
  rw [right.atPosition,old] at rightRead
  exact Option.some.inj (leftRead.symm.trans rightRead)

/-- On the receipt-completed fibre two witnesses have the same incoming
difference table. -/
theorem fixed {other : World} (left : Witness program Memory width decoder position world)
    (right : Witness program Memory width decoder position other)
    (fiber : (completed program position other).run = (completed program position world).run) :
    (⟨left.remaining+1,left.table⟩ : Σ n, MatrixFold.Cube n → Fin width.val → Goldilocks) =
      ⟨right.remaining+1,right.table⟩ := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have same := same_input left right fiber
  have atFirst : (completed program left.first.position other).run = (completed program left.first.position world).run := by
    rw [left.atPosition]
    exact fiber
  have pairs := NativeGoldKeySwitchInputFrames.compression_pair_prefix_on_fiber program left.ctx right.ctx
    left.single right.single left.memory right.memory world other left.work right.work left.progress right.progress
    left.computed right.computed left.observed right.observed left.framed right.framed left.size right.size
    left.ordinal right.ordinal _ _ left.entryAt right.entryAt same left.first atFirst left.safe right.safe left.collisionSafe
  obtain ⟨_,context,root,reference⟩ := NativeGoldKeySwitchInputFrames.compression_reference_matches
    left.ctx right.ctx left.single right.single left.memory right.memory world other left.work right.work
    left.progress right.progress left.computed right.computed left.framed right.framed left.size right.size
    left.ordinal right.ordinal _ _ left.entryAt right.entryAt same
  have incoming := NativeGoldKeySwitchInputFrames.compression_incoming_congr (width := width.val) pairs
    (show difference decoder left.work.bound.context left.ctx.input.proof.input (runPrefix position program world).run.2
        left.ctx.table.values =
      difference decoder right.work.bound.context right.ctx.input.proof.input (runPrefix position program other).run.2
        right.ctx.table.values by rw [context,root,reference,congrArg Prod.snd old])
  exact left.incoming.symm.trans (incoming.trans right.incoming)

/-- The witnesses of a receipt-completed fibre have conditional probability at
most `rate`. -/
theorem keyed (program : Program A) (Memory : Type) (width : Usize) (widthFour : width.val = 4) {arity : ℕ}
    (decoder : Decoder arity width.val) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program Memory width decoder position other)} ≤ rate := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases hit : ∃ base, (completed program position base).run = (completed program position world).run ∧
      Nonempty (Witness program Memory width decoder position base)
  · obtain ⟨base,baseEq,⟨left⟩⟩ := hit
    have fibers : {other | (completed program position other).run = (completed program position world).run} =
        {other | (completed program position other).run = (completed program position base).run} := by
      rw [baseEq]
    rw [fibers]
    obtain ⟨frames,bytes,_⟩ := NativeGoldKeySwitchInputFrames.compression_request_framed left.ctx left.single left.memory
      base left.work left.progress left.computed left.framed left.size left.ordinal.val _ left.entryAt
    have small : 2*width.val ≤ goldilocksModulus := by
      rw [widthFour]
      decide +kernel
    have bound := NativeGoldKeySwitchSampling.conditional_erases program base (request width left.parent) left.first
      frames bytes NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape small left.table
      left.nonzero
    dsimp only at bound
    rw [left.atPosition] at bound
    refine (le_trans ?_ bound).trans ?_
    · apply measure_mono_ae
      filter_upwards [ae_cond_mem (μ := law) (ObservationReplay.fiber_measurable replay base)] with other inFiber inEvent
      obtain ⟨right⟩ := inEvent
      exact NativeGoldKeySwitchInputCandidate.completed_erasure_on_key width left.parent right.parent other widthFour
        right.state right.after right.pair right.checked small (same_input left right inFiber) left.table right.table
        (fixed left right inFiber) right.killed
    · change (((2*width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^width.val ≤ _
      rw [widthFour]
      exact le_rfl
  · have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program Memory width decoder position other)) (fun _ => False) (by
        intro other inside occurred
        exact hit ⟨other,inside,occurred⟩)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le

/-- The witnesses at a position are charged to the bytes of the stream input
first read there. -/
theorem witness_conditional (program : Program A) (Memory : Type) (width : Usize) (widthFour : width.val = 4) {arity : ℕ}
    (decoder : Decoder arity width.val) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Nonempty (Witness program Memory width decoder position other)} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run := by
  have replay : ObservationReplay.Replayable (completed program position) :=
    ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  unfold CompletedFirstReadKernel.score ScalarEquationWork.selectedBytes
  cases selected : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none =>
    have empty := FactorPosteriorMismatch.conditional_mono replay world
      (fun other => Nonempty (Witness program Memory width decoder position other)) (fun _ => False) (by
      rintro other inside ⟨right⟩
      have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
      have selection := right.first.selected
      rw [right.atPosition,old,selected] at selection
      cases selection)
    simp only [Set.ofPred_false,measure_empty] at empty
    exact empty.trans zero_le
  | some input =>
    by_cases positive : 1 ≤ input.length
    · apply (keyed program Memory width widthFour decoder position world).trans
      calc rate = 1*rate := (one_mul _).symm
        _ ≤ (input.length : ENNReal)*rate := mul_le_mul' (by exact_mod_cast positive) le_rfl
    · have empty := FactorPosteriorMismatch.conditional_mono replay world
        (fun other => Nonempty (Witness program Memory width decoder position other)) (fun _ => False) (by
        rintro other inside ⟨right⟩
        have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other inside
        have selection := right.first.selected
        rw [right.atPosition,old,selected] at selection
        cases Option.some.inj selection
        exact positive (input_positive right))
      simp only [Set.ofPred_false,measure_empty] at empty
      exact empty.trans zero_le

/-- The hazard at a position is charged to the bytes of the stream input first
read there. -/
theorem conditional (program : Program A) (Memory : Type) (read : Reader) (arity : ℕ) (position : ℕ) (world : World) :
    (law[|{other | (completed program position other).run = (completed program position world).run}])
      {other | Hazard program Memory read arity position other} ≤
        CompletedFirstReadKernel.score rate (runPrefix position program world).run :=
  witness_conditional program Memory four rfl (NativeGoldKeySwitchInputKernel.decoder read arity) position world

/-- A witness persists through continuation when the continued program avoids
the receipt events. -/
theorem continued {B : Type} (witness : Witness program Memory width decoder position world)
    (next : A → Program B) (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Nonempty (Witness (bind program next) Memory width decoder position world) := by
  have active := witness.first.active
  rw [witness.atPosition] at active
  have same : (runPrefix position (bind program next) world).run.2 = (runPrefix position program world).run.2 :=
    congrArg Prod.snd (ProgramContinuationPrefix.active_bind program next position world _ active)
  have included : (run program world).run.2.Sublist (run (bind program next) world).run.2 := by
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact ⟨{
    ctx := witness.ctx
    single := witness.single
    memory := witness.memory
    work := witness.work
    progress := witness.progress
    computed := witness.computed
    observed := witness.observed.trans included
    framed := witness.framed
    size := witness.size
    ordinal := witness.ordinal
    parent := witness.parent
    state := witness.state
    after := witness.after
    pair := witness.pair
    entryAt := witness.entryAt
    checked := witness.checked
    remaining := witness.remaining
    table := witness.table
    incoming := by rw [same]; exact witness.incoming
    nonzero := witness.nonzero
    killed := witness.killed
    first := ProgramContinuationPrefix.first witness.first next
    atPosition := witness.atPosition
    safe := safe
    collisionSafe := collisionSafe }⟩

/-- The hazard persists through continuation outside the receipt events. -/
theorem hazard_continued {B : Type} {read : Reader} (next : A → Program B)
    (hazard : Hazard program Memory read arity position world)
    (safe : ¬ProgramReceiptCoverage.Bad (bind program next) world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad (bind program next) world) :
    Hazard (bind program next) Memory read arity position world := by
  obtain ⟨witness⟩ := hazard
  exact continued witness next safe collisionSafe

/-- Private coins at one instruction horizon: the hazard of the machine
program is charged to expected specified work. -/
theorem prefix_bound (Memory : Type) (read : Reader) (arity : ℕ) (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ) :
    (coins.prod law) {execution : PrivateCoinReplay.Tape × World |
        ∃ position, Hazard (InterpreterScalarLifetime.privateProgram code publicData execution.1 privateData fuel) Memory read
          arity position execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate :=
  CompletedFirstReadKernel.prefix_bound rate
    (fun machine position world => Hazard machine Memory read arity position world)
    (fun machine position world => conditional machine Memory read arity position world)
    coins code publicData privateData fuel

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputKernel
