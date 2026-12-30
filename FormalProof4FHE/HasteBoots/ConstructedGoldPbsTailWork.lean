module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHidingWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailKernel
import all Init.Data.String.Defs
@[expose] public section

/-! The tail-round root event of the final extraction ZeroCheck of the
calibrated native Goldilocks PBS verifier is charged to specified work. For a
source view of the machine history, an accepted standard-entry run with the
root event at some tail round yields a witness of `ConstructedGoldPbsTailKernel`
at the first read of the stream of that round, unless the machine program has
one of the non-root reference events `GlobalReferenceBad.OtherBad`. The union
of the hiding hazard, the tail hazard and `OtherBad` persists through
continuation and is bounded for every tape and horizon, with `OtherBad`
counted once.

Claimed: the bound for `TailCase` alone at rate `8*(21/q)^4 + 1/2^159`; the
joint bound for `HidingCase` or `TailCase` at rate
`(15/q)^4 + (8*(21/q)^4 + 1/2^159)`, where the last term is the single charge
for `OtherBad` shared by both cases (it replaces, and is not added to, the
charge inside `ConstructedGoldPbsHidingWork.rate`); and the partial union
bound with the smaller `Residual`. Not claimed: any bound for `Residual`,
which keeps the wrong claimed accumulator and the increment event.
`decoding` remains a free parameter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailWork
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View IncrementResidual)
open ConstructedGoldPbsAlgebraicExposure (HidingResidual TailResidual)
open ConstructedGoldPbsAlgebraicWork (parameters stage back source source_cast)
open ConstructedGoldPbsOpeningWork (targetOrigin)
open ConstructedGoldPbsHidingKernel (stage_small stage_width)
open ConstructedGoldPbsTailKernel (Witness Hazard)
open ConstructedGoldPbsHidingWork (HidingCase)
open NativeGoldSingleZeroRoundFixation (difference)
open NativeGoldSingleFirstTailSource (reduced)
open NativeGoldPackedTerminalMeaning (fieldVector)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionOrigin (context)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroWire (Instance Row)
open NativeGoldPackedZeroVerifier (Draw Subclaim CompletedRound)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open NativeGoldKeySwitchBindingTail (label)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript Observation)
open NativeTranscriptFraming (Framed)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open OracleProgram (Program bind run runPrefix)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction State)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

/-- The decoder returns the public tables on a tail-round stream input of an
accepted run with public-key radix width at most twenty bits. -/
theorem round_decoded {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20) (draw : Draw)
    (member : draw ∈ (execute (shape (nativeContext ctx prior reached)) (nativeContext ctx prior reached).input.proof.extraction.zero
      (nativeContext ctx prior reached).zeroFuel (initial (nativeContext ctx prior reached).parent (shape (nativeContext ctx prior reached))
        (nativeContext ctx prior reached).input.proof.extraction.zero) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet)
    (message : Row) (head : packet.messages.val.head? = some message) (sized : message.val.length ≤ 7176) :
    decodeTables (fieldPhase draw.request).pending.input = some (work.tables.1.values,work.tables.2.values) := by
  have framed : Framed (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent :=
    ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBinding.binding_origin _ _ world reached.product.front.bound frontOrigin.bound
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ world reached.product.front.bound frontOrigin.bound
  have size := NativeGoldKeySwitchBindingFrames.payload_length
    (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts
  have accumulator := dimensions.2.2.1
  have output := dimensions.2.2.2
  have valid : TranscriptFrame.Valid ⟨1,label,NativeGoldKeySwitchBinding.payload
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts⟩ := by
    constructor
    · change label.length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldKeySwitchBinding.payload
        (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts).length ≤ 38020 by omega)
        (by decide +kernel : 38020 < TranscriptFrame.lengthLimit)
  have shared : Framed (NativeGoldKeySwitchBinding.shared (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent) :=
    NativeTranscriptFraming.of_extension framed (NativeTranscriptExtension.absorb _ 1
      (NativeTranscript.utf8 "canonical shared-comparison final key switch v1") [] (by unfold TranscriptFrame.Valid; decide +kernel))
  have tables := (NativeGoldKeySwitchExtraction.program_origin (nativeContext ctx prior reached)
    ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work (.done progress)
    (initialized_native ctx memory world prior reached work progress computed)).tables
  refine NativeGoldKeySwitchTableDecoder.decodeTables_complete
    (NativeGoldKeySwitchBinding.shared (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent)
    (fieldPhase draw.request).pending shared _ reached.product.front.bound.contexts valid ?_ work.tables tables
  intro marker named
  have tail := NativeGoldKeySwitchBindingTail.program_avoiding (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ actual.2
    accumulator.le (ConstructedGoldPbsTableDecoder.bounds ctx prior) bits marker named
  rw [bound.2.2.2.2] at tail
  exact tail.trans (NativeGoldSingleZeroRoundFixation.round_draw_avoiding (nativeContext ctx prior reached).parent
    (shape (nativeContext ctx prior reached)) _ (nativeContext ctx prior reached).zeroFuel world
    (stage_small ctx.monomial.accumulator.radix.ntt.bundle) draw member width packet purpose message head sized marker
    (NativeGoldKeySwitchBindingTail.named_zero named))


/-- A finished final-coefficient ZeroCheck in the program history with the
root relation at a tail round for a mentioned key and decoded tables yields a
kernel witness outside the receipt events. -/
theorem witness_of_tail {A : Type} (program : Program A) (bundle : Bundle) (dummy : Digest) (world : World)
    (parent : Transcript) (proof : Instance) (fuel : ℕ) (output : List Subclaim) (machine : NativeGoldSingleZeroVerifier.Machine)
    (machineAt : machine = (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1)
    (finished : machine.inner.control = .finished output) (framed : Framed parent)
    (history : (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).2.Sublist (run program world).run.2)
    (admitted : Admitted (stage bundle)) (draw : Draw) (first : Pair)
    (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world (stage bundle) proof machine.inner draw first claim points)
    (front : List CompletedRound) (entry : CompletedRound) (later : List CompletedRound)
    (ordered : machine.inner.rounds = front++entry::later)
    (message : Row) (previous next : List GoldWord)
    (roundFacts : NativeGoldSingleRoundData.Facts (stage bundle) proof front.length entry message previous next)
    (key : Digest × Digest) (mentioned : key ∈ NativeParentLedger.direct (fieldPhase entry.draw.request).pending.input)
    (tables : List GoldWord × List GoldWord) (decoded : decodeTables (fieldPhase entry.draw.request).pending.input = some tables)
    (length : (parameters bundle).code.messageLength.val = 2^back bundle)
    (degree : ℕ) (messageSize : message.val.length = degree+1)
    (table : Fin (stage bundle).numFactors.val → ℕ → Fin (stage bundle).width.val → Goldilocks)
    (tableAt : ∀ read : ProgramFirstStreamRead.First program world (fieldPhase entry.draw.request).pending.input,
      table = ConstructedGoldPbsHidingKernel.candidate bundle dummy length (runPrefix read.position program world).run.2 key tables)
    (nonzero : difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
      (reduced world (stage bundle) proof machine.inner draw first claim points facts table) ≠ 0)
    (bounded : (difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
      (reduced world (stage bundle) proof machine.inner draw first claim points facts table)).natDegree ≤ degree)
    (roots : ∀ lane, (difference (stage bundle) degree message messageSize admitted (front.map CompletedRound.pair) later.length
      (reduced world (stage bundle) proof machine.inner draw first claim points facts table)).eval
        (fieldVector (stage bundle).width.val entry.challenges roundFacts.sampleSize lane) = 0)
    (safe : ¬ProgramReceiptCoverage.Bad program world) (collisionSafe : ¬ProgramReceiptCollision.Bad program world) :
    ∃ position, Hazard program bundle dummy position world := by
  subst machineAt
  have found : (execute (stage bundle) proof fuel (initial parent (stage bundle) proof) world).1.inner.rounds[front.length]? =
      some entry := by
    rw [ordered]
    simp
  obtain ⟨read⟩ := NativeGoldSingleZeroReturned.completed_round_first_read program parent (stage bundle) proof fuel world output
    finished front.length entry found (by rw [stage_width bundle]; decide) history
  have tableEq := tableAt read
  subst tableEq
  exact ⟨read.position,key,front.length,⟨{
    parent := parent
    proof := proof
    fuel := fuel
    output := output
    finished := finished
    framed := framed
    history := history
    draw := draw
    first := first
    claim := claim
    points := points
    facts := facts
    front := front
    entry := entry
    later := later
    ordered := ordered
    atRound := rfl
    message := message
    prior := previous
    next := next
    roundFacts := roundFacts
    read := read
    atPosition := rfl
    mentioned := mentioned
    tables := tables
    decoded := decoded
    length := length
    degree := degree
    messageSize := messageSize
    admitted := admitted
    nonzero := nonzero
    bounded := bounded
    roots := roots
    safe := safe
    collisionSafe := collisionSafe }⟩⟩

/-- The tail-round root event of a view in an ambient history is a kernel
hazard of the ambient program or one of its non-root reference events. -/
theorem tail_event {Memory A : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : Prepared} (view : View dummy (original ctx) world prior reached work prepared (run outer world).run.2)
    (failed : TailResidual dummy ctx memory world prior reached work progress computed view) :
    (∃ position, Hazard outer ctx.bundle dummy position world) ∨ GlobalReferenceBad.OtherBad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inl coverage)))
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr (Or.inr (Or.inr collision)))
  left
  obtain ⟨info,admitted,draw,first,claim,points,facts,front,entry,later,ordered,_,message,previous,next,roundFacts,messageSize,
    _,nonzero,bounded,_,roots⟩ := failed
  have bits : (original ctx).monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 := by
    change 5 ≤ 20
    decide +kernel
  have origin := NativeGoldKeySwitchExtraction.program_origin (nativeContext (original ctx) prior reached)
    (original ctx).monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work (.done progress)
    (initialized_native (original ctx) memory world prior reached work progress computed)
  have finished : (execute (shape (nativeContext (original ctx) prior reached))
      (nativeContext (original ctx) prior reached).input.proof.extraction.zero (nativeContext (original ctx) prior reached).zeroFuel
      (initial (nativeContext (original ctx) prior reached).parent (shape (nativeContext (original ctx) prior reached))
        (nativeContext (original ctx) prior reached).input.proof.extraction.zero) world).1.inner.control = .finished [work.claim] := by
    rw [← origin.machine]
    exact origin.finished
  have arranged : (execute (shape (nativeContext (original ctx) prior reached))
      (nativeContext (original ctx) prior reached).input.proof.extraction.zero (nativeContext (original ctx) prior reached).zeroFuel
      (initial (nativeContext (original ctx) prior reached).parent (shape (nativeContext (original ctx) prior reached))
        (nativeContext (original ctx) prior reached).input.proof.extraction.zero) world).1.inner.rounds = front++entry::later := by
    rw [← origin.machine]
    exact ordered
  have found : (execute (shape (nativeContext (original ctx) prior reached))
      (nativeContext (original ctx) prior reached).input.proof.extraction.zero (nativeContext (original ctx) prior reached).zeroFuel
      (initial (nativeContext (original ctx) prior reached).parent (shape (nativeContext (original ctx) prior reached))
        (nativeContext (original ctx) prior reached).input.proof.extraction.zero) world).1.inner.rounds[front.length]? = some entry := by
    rw [arranged]
    simp
  obtain ⟨round,_,_⟩ := NativeGoldSingleZeroReturned.completed_round _ _ _ _ world [work.claim] finished front.length entry found
  have member := List.mem_of_getElem? (NativeGoldSingleZeroRoundFixation.round_at _ _ _ _ world [work.claim] finished
    front.length entry found)
  have sized : message.val.length ≤ 7176 := by
    have bound := NativeGoldSingleZeroRoundFixation.message_length_le _ _ _ _ world [work.claim] finished front.length entry
      message previous next roundFacts 1024 (stage_small ctx.bundle).2.2
    have narrow : (shape (nativeContext (original ctx) prior reached)).width.val ≤ 4 := (stage_small ctx.bundle).1
    generalize (shape (nativeContext (original ctx) prior reached)).width.val = width at bound narrow
    have scaled := Nat.mul_le_mul_right 1025 (show 2*width-1 ≤ 7 by omega)
    omega
  have head : entry.packet.messages.val.head? = some message := by
    rw [roundFacts.packet]
    rfl
  have framed : Framed (nativeContext (original ctx) prior reached).parent :=
    ConstructedGoldClassicalKeySwitchFrames.initialized_lookup (original ctx) memory world prior reached work progress computed bits
  have history := (ConstructedGoldClassicalExtractionEqualityExposure.zero_observed (original ctx) memory world prior reached work
    progress computed).trans observed
  have decoded := round_decoded (original ctx) memory world prior reached work progress computed bits entry.draw member _ _
    round.purpose message head sized
  have key : (view.context,work.terminal.source.root) ∈ NativeParentLedger.direct (fieldPhase entry.draw.request).pending.input :=
    (NativeRootExtensionMentions.direct framed (NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension _ _ _ _ world
      (stage_small ctx.bundle) entry.draw member)).subset
      (ConstructedGoldPbsSourceMention.initialized dummy (original ctx) memory world prior reached work progress computed bits view)
  have length : (parameters ctx.bundle).code.messageLength.val = 2^back ctx.bundle :=
    (SingleOpeningExtractedTableMeaning.prepared_dimensions (context (original ctx) prior reached work) world prepared view.prepared).2
  refine witness_of_tail outer ctx.bundle dummy world (nativeContext (original ctx) prior reached).parent
    (nativeContext (original ctx) prior reached).input.proof.extraction.zero (nativeContext (original ctx) prior reached).zeroFuel
    [work.claim] work.machine origin.machine origin.finished framed history admitted draw first claim points facts
    front entry later ordered message previous next roundFacts
    (view.context,work.terminal.source.root) key (work.tables.1.values,work.tables.2.values) decoded length info.tailDegree
    messageSize _ ?_ nonzero bounded roots coverage collision
  intro read
  have owner : SourceHistoryOwnerLog.selected (run outer world).run.2 view.context work.terminal.source.root = view.log :=
    NativeGoldSingleSourceMeaning.View.selected_log view
  have frozen : SourceHistoryOwnerLog.selected (run outer world).run.2 view.context work.terminal.source.root =
      SourceHistoryOwnerLog.selected (runPrefix read.position outer world).run.2 view.context work.terminal.source.root :=
    ProgramSourceReadCut.resolved dummy read (view.context,work.terminal.source.root) (by
      rw [← ProgramSourceReadCut.sourceKeys_eq_native]
      exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset key)
  have table : GoldCommonSourceTable.rectangular (parameters ctx.bundle) (targetOrigin ctx.bundle).primitive
      (targetOrigin ctx.bundle).capacity dummy view.context work.terminal.source.root
      (SourceHistoryOwnerLog.selected (runPrefix read.position outer world).run.2 view.context work.terminal.source.root) radius =
      view.table radius := by
    rw [← frozen,owner,NativeGoldSingleSelectedTable.view_table view radius]
    rfl
  have same : NativeGoldExtractionRecovery.original (nativeContext (original ctx) prior reached) work
      (ConstructedGoldPbsAmbientSplit.candidate dummy (original ctx) memory world prior reached work progress computed view radius) =
      source ctx.bundle length (view.table radius) work.tables.1.values work.tables.2.values :=
    source_cast (factors := (stage ctx.bundle).numFactors.val) (width := (parameters ctx.bundle).width.val)
      (congrArg List.length (ConstructedGoldClassicalExtractionSource.initialized_models (original ctx) memory world prior reached
        work progress computed)).symm
      ((SingleOpeningRectangularData.query_length (context (original ctx) prior reached work) world prepared view.prepared).trans
        (SingleOpeningExtractedTableMeaning.prepared_dimensions (context (original ctx) prior reached work) world prepared
          view.prepared).1)
      (QueryRectangularNativeMeaning.source (parameters ctx.bundle) (back ctx.bundle) length (view.table radius))
      work.tables.1.values work.tables.2.values
  rw [same]
  unfold ConstructedGoldPbsHidingKernel.candidate
  rw [table]

/-- At some horizon the machine history contains an accepted calibrated run
and a source view whose candidate relation has the tail-round root event. -/
def TailCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (prepared : Prepared)
      (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
      TailResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view

/-- Tail hazard at some position, or a non-root reference event. -/
def TailCharged (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, Hazard machine bundle dummy position world) ∨ GlobalReferenceBad.OtherBad machine world

/-- Hiding hazard or tail hazard at some position, or a non-root reference
event; the reference event appears once. -/
def Charged (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ position, ConstructedGoldPbsHidingKernel.Hazard machine bundle dummy position world) ∨
    TailCharged bundle dummy machine world

theorem tailCharged_continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : TailCharged bundle dummy machine world) : TailCharged bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr other
  rcases occurred with ⟨position,key,round,⟨witness⟩⟩ | bad
  · exact Or.inl ⟨position,key,round,ConstructedGoldPbsTailKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (ReferenceContinuation.other machine next world bad)

theorem charged_continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (occurred : Charged bundle dummy machine world) : Charged bundle dummy (bind machine next) world := by
  by_cases other : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr (Or.inr other)
  rcases occurred with ⟨position,key,⟨witness⟩⟩ | tail
  · exact Or.inl ⟨position,key,ConstructedGoldPbsHidingKernel.continued witness next
      (fun coverage => other (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => other (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (tailCharged_continued bundle dummy machine next world tail)

/-- The tail case is a charged event of the machine at the same horizon. -/
theorem tailCase_event (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : TailCase Memory bundle code publicData privateData dummy execution) :
    ∃ fuel, TailCharged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2 := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,prepared,view,tail⟩ := failed
  subst calibrated
  exact ⟨fuel,tail_event dummy ctx memory execution.2 _ observed prior reached work progress computed view tail⟩

/-- The hiding case or the tail case is a charged event of the machine at the
same horizon. -/
theorem zeroCase_event (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : HidingCase Memory bundle code publicData privateData dummy execution ∨
      TailCase Memory bundle code publicData privateData dummy execution) :
    ∃ fuel, Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2 := by
  rcases failed with hidden | tail
  · obtain ⟨fuel,hazard | other⟩ :=
      ConstructedGoldPbsHidingWork.hidingCase_event Memory bundle code publicData privateData dummy execution hidden
    · exact ⟨fuel,Or.inl hazard⟩
    · exact ⟨fuel,Or.inr (Or.inr other)⟩
  · obtain ⟨fuel,charged⟩ := tailCase_event Memory bundle code publicData privateData dummy execution tail
    exact ⟨fuel,Or.inr charged⟩

/-- Tail rate plus the charge for the non-root reference events:
`8*(21/q)^4 + 1/2^159`. -/
def tailRate : ENNReal := ConstructedGoldPbsTailKernel.rate + 1/(2 : ENNReal)^159

/-- Hiding rate, tail rate and the single charge for the non-root reference
events: `(15/q)^4 + (8*(21/q)^4 + 1/2^159)`. -/
def rate : ENNReal := ConstructedGoldPbsHidingKernel.rate + tailRate

theorem tailRate_le : tailRate ≤ 1/(2 : ENNReal)^235 + 1/(2 : ENNReal)^159 :=
  add_le_add ConstructedGoldPbsTailKernel.rate_le le_rfl

theorem rate_le : rate ≤ 1/(2 : ENNReal)^240 + (1/(2 : ENNReal)^235 + 1/(2 : ENNReal)^159) :=
  add_le_add ConstructedGoldPbsHidingKernel.rate_le tailRate_le

/-- One instruction horizon: the tail hazard or a non-root reference event. -/
theorem tailCharged_prefix (coins : Measure Tape) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (fuel : ℕ) :
    (coins.prod law) {execution : Tape × World |
      TailCharged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * tailRate := by
  have split : {execution : Tape × World | TailCharged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, Hazard (privateProgram code publicData execution.1 privateData fuel) bundle dummy
        position execution.2} ∪
      {execution : Tape × World | GlobalReferenceBad.OtherBad (privateProgram code publicData execution.1 privateData fuel) execution.2} := by
    ext execution
    rfl
  rw [split]
  apply (measure_union_le _ _).trans
  apply (add_le_add
    (CompletedFirstReadKernel.prefix_bound ConstructedGoldPbsTailKernel.rate
      (fun machine position world => Hazard machine bundle dummy position world)
      (fun machine position world => ConstructedGoldPbsTailKernel.conditional machine bundle dummy position world)
      coins code publicData privateData fuel)
    ((PrivateCoinReferenceProbability.prefix_bound coins code publicData privateData fuel (2^160) (by positivity)).trans
      (mul_le_mul' le_rfl PrivateCoinReferenceProbability.rate_160))).trans
  rw [tailRate,mul_add]

/-- The tail case alone is charged to expected specified work. -/
theorem tailCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | TailCase Memory bundle code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * tailRate := by
  apply (measure_mono (t := {e : Tape × World | ∃ fuel, TailCharged bundle dummy
    (privateProgram code publicData e.1 privateData fuel) e.2}) (fun execution failed =>
    tailCase_event Memory bundle code publicData privateData dummy execution failed)).trans
  exact CompletedFirstReadKernel.lifetime_bound (TailCharged bundle dummy) (tailCharged_continued bundle dummy) coins code publicData
    privateData _ (tailCharged_prefix coins bundle code publicData privateData dummy)

/-- The hiding case and the tail case are jointly charged to expected
specified work, with one charge for the non-root reference events. -/
theorem zeroCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * rate := by
  apply (measure_mono (t := {e : Tape × World | ∃ fuel, Charged bundle dummy
    (privateProgram code publicData e.1 privateData fuel) e.2}) (fun execution failed =>
    zeroCase_event Memory bundle code publicData privateData dummy execution failed)).trans
  apply CompletedFirstReadKernel.lifetime_bound (Charged bundle dummy) (charged_continued bundle dummy) coins code publicData privateData
  intro fuel
  have split : {execution : Tape × World | Charged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} =
      {execution : Tape × World | ∃ position, ConstructedGoldPbsHidingKernel.Hazard
        (privateProgram code publicData execution.1 privateData fuel) bundle dummy position execution.2} ∪
      {execution : Tape × World | TailCharged bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2} := by
    ext execution
    rfl
  rw [split]
  apply (measure_union_le _ _).trans
  apply (add_le_add
    (CompletedFirstReadKernel.prefix_bound ConstructedGoldPbsHidingKernel.rate
      (fun machine position world => ConstructedGoldPbsHidingKernel.Hazard machine bundle dummy position world)
      (fun machine position world => ConstructedGoldPbsHidingKernel.conditional machine bundle dummy position world)
      coins code publicData privateData fuel)
    (tailCharged_prefix coins bundle code publicData privateData dummy fuel)).trans
  rw [rate,mul_add]

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, or, for a source view of the machine history, the
increment event. -/
def Residual (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ reference, decoding (publicFields witness.ctx) reference ∧ claimedOutput witness.ctx.statement ≠ reference.output ∧
      ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
        (computed : (run (program witness.ctx witness.memory) execution.2).run.1 =
          .verification prior (.verification reached (.verification work (.done progress)))),
        BlindResidual witness.ctx reference ∨
          ∃ (prepared : Prepared)
            (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
              (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
            SourceHistoryOwnerLog.selected (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
              view.context work.terminal.source.root = view.log ∧
            IncrementResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view reference

/-- The earlier residual is the hiding case, the tail case or the smaller
residual. -/
theorem residual_cases (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsEqualityWork.Residual Memory bundle decoding code publicData privateData dummy execution) :
    (HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution) ∨
      Residual Memory bundle decoding code publicData privateData dummy execution := by
  obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | ⟨prepared,view,selected,rest⟩⟩ := failed
  · exact Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩
  · rcases rest with increment | hidden | tail
    · exact Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
        Or.inr ⟨prepared,view,selected,increment⟩⟩
    · exact Or.inl (Or.inl ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,hidden⟩)
    · exact Or.inl (Or.inr ⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,tail⟩)

theorem residual_cover (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    {execution | ConstructedGoldPbsEqualityWork.Residual Memory bundle decoding code publicData privateData dummy execution} ⊆
      {execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
          TailCase Memory bundle code publicData privateData dummy execution} ∪
        {execution | Residual Memory bundle decoding code publicData privateData dummy execution} :=
  fun execution failed => residual_cases Memory bundle decoding code publicData privateData dummy execution failed

/-- Partial union bound: the root-hash, opening, equality-point, first-round
hiding, tail-round root and non-root reference terms are charged to expected
specified work at rate
`1/2^159 + (17/2^141 + 1/2^255) + 1/2^240 + ((15/q)^4 + (8*(21/q)^4 + 1/2^159))`;
no bound is claimed for the residual. -/
theorem wrongOutput_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      (ConstructedGoldPbsAlgebraicWork.rate + rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual Memory bundle decoding code publicData privateData dummy execution} := by
  apply (ConstructedGoldPbsEqualityWork.wrongOutput_bound coins Memory bundle decoding code publicData privateData dummy).trans
  apply (add_le_add le_rfl ((measure_mono (residual_cover Memory bundle decoding code publicData privateData dummy)).trans
    ((measure_union_le _ _).trans
      (add_le_add (zeroCase_bound coins Memory bundle code publicData privateData dummy) le_rfl)))).trans
  exact le_of_eq (by ring)

/-- The same statement at the `2^128` scale: the terms after the first two are
`expectedWork/2^112` (hiding), `expectedWork/2^107` (tail rounds) and
`expectedWork/2^31` (non-root reference events, charged once). -/
theorem wrongOutput_work_128 (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
            PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31)) +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | Residual Memory bundle decoding code publicData privateData dummy execution} := by
  have scale (low high : ℕ) (split : low = 128+high) : (2 : ENNReal)^128 * (1/(2 : ENNReal)^low) = (2^high : ENNReal)⁻¹ := by
    subst split
    rw [one_div,pow_add,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have charged : (2 : ENNReal)^128 * (coins.prod law)
      {execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
        TailCase Memory bundle code publicData privateData dummy execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^107 +
          PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^31) := by
    calc
      _ ≤ (2 : ENNReal)^128 * (PrivateCoinByteWork.expectedWork coins code publicData privateData *
          (1/(2 : ENNReal)^240 + (1/(2 : ENNReal)^235 + 1/(2 : ENNReal)^159))) :=
        mul_le_mul' le_rfl ((zeroCase_bound coins Memory bundle code publicData privateData dummy).trans
          (mul_le_mul' le_rfl rate_le))
      _ = PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128 * (1/(2 : ENNReal)^240)) +
          (PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128 * (1/(2 : ENNReal)^235)) +
            PrivateCoinByteWork.expectedWork coins code publicData privateData * ((2 : ENNReal)^128 * (1/(2 : ENNReal)^159))) := by
        ring
      _ = _ := by
        rw [scale 240 112 rfl,scale 235 107 rfl,scale 159 31 rfl]
        simp only [div_eq_mul_inv]
  calc
    _ ≤ PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        (2 : ENNReal)^128 * (coins.prod law)
          {execution | ConstructedGoldPbsEqualityWork.Residual Memory bundle decoding code publicData privateData dummy execution} :=
      ConstructedGoldPbsEqualityWork.wrongOutput_work_128 coins Memory bundle decoding code publicData privateData dummy
    _ ≤ PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^112 +
        ((2 : ENNReal)^128 * (coins.prod law) {execution | HidingCase Memory bundle code publicData privateData dummy execution ∨
            TailCase Memory bundle code publicData privateData dummy execution} +
          (2 : ENNReal)^128 * (coins.prod law)
            {execution | Residual Memory bundle decoding code publicData privateData dummy execution}) := by
      apply add_le_add le_rfl
      rw [← mul_add]
      exact mul_le_mul' le_rfl ((measure_mono (residual_cover Memory bundle decoding code publicData privateData dummy)).trans
        (measure_union_le _ _))
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl charged) le_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsTailWork
