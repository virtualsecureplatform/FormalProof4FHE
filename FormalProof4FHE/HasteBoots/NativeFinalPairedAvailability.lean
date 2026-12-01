module
public import FormalProof4FHE.HasteBoots.NativeFinalSparseSource
public import FormalProof4FHE.HasteBoots.SingleOpeningEarlyReceiptNative
public import FormalProof4FHE.HasteBoots.NativeGoldPbsFinalMarker
@[expose] public section

/-! The two accepted single openings over the same commitment agree on the
snapshot recovered at their own first column reads, when those reads follow
the original field exposures. -/
namespace FormalProof4FHE.HasteBoots.NativeFinalPairedAvailability
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open OracleProgram (Program run runPrefix)
open NativeFinalColumnOverlapLifetime (nativeDraw firstReadPacketTest)
open NativeFinalSparseSource (known selected overlapTest quote)
open MeasureTheory
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

structure AcceptedReceipt {A Memory : Type} (program : Program A) (world : World)
    (ctx : NativeGoldPcsExecution.Context) (key : Input) where
  work : NativeGoldPcsWorkers.Prepared
  sample : NativeIndexRequest.Result
  receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample
  keyEq : SingleOpeningColumnLaw.input receipt world = key
  origin : CacheBackedSingleOpening.Origin ctx
  choose : NativeGoldPcsProgram.Scheduler Memory
  fuel : ℕ
  memory : Memory
  accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work
  domain : ctx.parameters.code.blocks.val = 32
  quota : ctx.parameters.queries.val = 128
  size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32
  responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit

structure AtCut {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldPcsExecution.Context) (key : Input) where
  read : ProgramFirstStreamRead.First program world key
  decoded : SingleOpeningChallengeLink.View
  parsed : SingleOpeningChallengeLink.parse key = some decoded
  source : NativeRootFamilySourceSelection.Log
  frozen : SingleOpeningFirstFieldSource.recover dummy (runPrefix read.position program world).run.2 decoded.field = some source
  contextAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) world).run.1 =
    some decoded.field.data.context
  rootAt : decoded.field.data.root = ctx.root
  selected : selected dummy (runPrefix read.position program world).run.2 key =
    some (known dummy decoded.field.data.context decoded.field.data.root source)
  inside : ∀ index, nativeDraw key world index ∈ known dummy decoded.field.data.context decoded.field.data.root source

  acceptance : ∃ Memory : Type, Nonempty (AcceptedReceipt (Memory := Memory) program world ctx key)

theorem at_cut {A Memory : Type} (program : Program A) (dummy : Digest) (world : World)
    (ctx : NativeGoldPcsExecution.Context) (work : NativeGoldPcsWorkers.Prepared)
    (sample : NativeIndexRequest.Result) (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (origin : CacheBackedSingleOpening.Origin ctx) (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 ctx choose fuel memory work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (first : ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input receipt world))
    (logSize : NativeGoldBlockCode.logSize ctx.parameters.code = 5)
    (domain : ctx.parameters.code.blocks.val = 32) (quota : ctx.parameters.queries.val = 128)
    (width : 3 ≤ ctx.parameters.width.val)
    (responseFits : (SingleOpeningColumnLaw.payload ctx.opening).length < TranscriptFrame.lengthLimit) :
    SingleOpeningEarlyReceiptBound.event ctx.transcript.profile OracleProgramMachine.step
        (runPrefix first.position program world).run world ∨
      Nonempty (AtCut program dummy world ctx (SingleOpeningColumnLaw.input receipt world)) := by
  have acceptedCopy := accepted
  obtain ⟨⟨before, parent, valid, fits⟩, completion, _, executed, _, _⟩ := acceptedCopy
  have prepared := (NativeGoldPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
  obtain ⟨context, _, parsed, _, _⟩ :=
    SingleOpeningPreparedChallenge.prepared_link receipt prepared before parent valid fits responseFits
  let decoded := SingleOpeningPreparedChallenge.recovered receipt before context
  rcases SingleOpeningEarlyReceiptNative.first_column_sources dummy receipt prepared before parent valid fits responseFits
    width OracleProgramMachine.step (runPrefix first.position program world).run first.selected decoded parsed with early | recovery
  · exact Or.inl early
  · obtain ⟨source, frozen⟩ := recovery
    obtain ⟨_, _, _, _, _, _, rootAt, _, _, _, _, _, contextAt⟩ := SingleOpeningPreparedChallenge.parsed_origin receipt prepared before parent valid fits responseFits decoded parsed
    have available := NativeFinalSparseSource.accepted_available program dummy world ctx work sample receipt origin choose fuel memory
      accepted safe first logSize domain quota responseFits decoded parsed source frozen
    exact Or.inr ⟨⟨first, decoded, parsed, source, frozen, contextAt, rootAt,
      available.1, available.2, ⟨Memory, ⟨⟨work, sample, receipt, rfl, origin, choose, fuel, memory, accepted,
        domain, quota, by rw [logSize]; decide, responseFits⟩⟩⟩⟩⟩

private theorem recovered_full {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {ctx : NativeGoldPcsExecution.Context} {key : Input} (checkpoint : AtCut program dummy world ctx key) :
    SingleOpeningFirstFieldSource.recover dummy (run program world).run.2 checkpoint.decoded.field = some checkpoint.source := by
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix checkpoint.read.position program world).run.2
    ((run program world).run.2.drop checkpoint.read.position) checkpoint.decoded.field checkpoint.source checkpoint.frozen
  rw [checkpoint.read.history, List.take_append_drop] at retained
  exact retained

theorem shared_snapshot {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {left right : NativeGoldPcsExecution.Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root) :
    first.decoded.field.data.context = second.decoded.field.data.context ∧
    first.decoded.field.data.root = second.decoded.field.data.root ∧ first.source = second.source := by
  have hash := first.contextAt
  rw [parameters, second.contextAt] at hash
  have sameContext := (Option.some.inj hash).symm
  have sameRoot := first.rootAt.trans (root.trans second.rootAt.symm)
  have earlyLog := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 first.decoded.field
    (SingleOpeningFirstFieldSource.linked_field_parsed _ _ first.parsed) first.source (recovered_full first)
  have lateLog := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 second.decoded.field
    (SingleOpeningFirstFieldSource.linked_field_parsed _ _ second.parsed) second.source (recovered_full second)
  rw [sameContext, sameRoot] at earlyLog
  exact ⟨sameContext, sameRoot, earlyLog.symm.trans lateLog⟩

theorem shared {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {left right : NativeGoldPcsExecution.Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root) :
    known dummy first.decoded.field.data.context first.decoded.field.data.root first.source =
      known dummy second.decoded.field.data.context second.decoded.field.data.root second.source := by
  obtain ⟨context, rootAt, log⟩ := shared_snapshot first second parameters root
  rw [context, rootAt, log]

theorem observed_outside {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (ancestor : Input → Option Input) (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    {left right : NativeGoldPcsExecution.Context}
    (early : AtCut program dummy world left cut.earlier)
    (late : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (raw : nativeDraw cut.earlier world = cut.firstDraw)
    (selectedAncestor : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (firstSize : 7 ≤ (Finset.univ.image cut.firstDraw).card)
    (outside : ((known dummy late.decoded.field.data.context late.decoded.field.data.root late.source) \ Finset.univ.image cut.firstDraw).card ≤ 7)
    (few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8) :
    firstReadPacketTest (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key))
      (runPrefix cut.first.position program world).run world := by
  have kept := shared early late parameters root
  have later := Option.some.inj
    ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
  have atCut := late.selected
  rw [late.read.position_unique cut.first] at atCut
  apply NativeFinalSparseSource.observed_overlap program dummy world ancestor cut _ atCut selectedAncestor _ firstSize outside _ few
  · intro column member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    rw [← kept, ← raw]
    exact early.inside index
  · rw [← later]
    exact late.inside

theorem observed {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (ancestor : Input → Option Input) (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    {left right : NativeGoldPcsExecution.Context}
    (early : AtCut program dummy world left cut.earlier)
    (late : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (raw : nativeDraw cut.earlier world = cut.firstDraw)
    (selectedAncestor : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (firstSize : 14 ≤ (Finset.univ.image cut.firstDraw).card)
    (size : (known dummy late.decoded.field.data.context late.decoded.field.data.root late.source).card ≤ 21)
    (few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8) :
    firstReadPacketTest (fun packet key => overlapTest (selected dummy packet.2 key) (quote ancestor key))
      (runPrefix cut.first.position program world).run world := by
  have kept := shared early late parameters root
  have later := Option.some.inj
    ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
  have atCut := late.selected
  rw [late.read.position_unique cut.first] at atCut
  apply NativeFinalSparseSource.covered_twenty_one program dummy world ancestor cut _ atCut selectedAncestor _ firstSize size _ few
  · intro column member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    rw [← kept, ← raw]
    exact early.inside index
  · rw [← later]
    exact late.inside

open NativeGoldKeySwitchInputAncestor (marker)

def Evidence {A : Type} (program : Program A) (dummy : Digest) (world : World) : Prop :=
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      ((∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
        (runPrefix position program world).run world) ∨
        ∃ (left right : NativeGoldPcsExecution.Context)
          (_ : AtCut program dummy world left cut.earlier)
          (_ : AtCut program dummy world right
            (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
              NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
          left.parameters = right.parameters ∧ left.root = right.root)

def EvidenceWithKeys {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (provenance : Input → Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop) : Prop :=
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      ((∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
        (runPrefix position program world).run world) ∨
        ∃ (left right : NativeGoldPcsExecution.Context)
          (_ : AtCut program dummy world left cut.earlier)
          (_ : AtCut program dummy world right
            (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
              NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
          left.parameters = right.parameters ∧ left.root = right.root ∧ provenance cut.earlier (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) left right)

def EvidenceWith {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (provenance : Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop) : Prop :=
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      ((∃ position profile, SingleOpeningEarlyReceiptBound.event profile OracleProgramMachine.step
        (runPrefix position program world).run world) ∨
        ∃ (left right : NativeGoldPcsExecution.Context)
          (_ : AtCut program dummy world left cut.earlier)
          (_ : AtCut program dummy world right
            (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
              NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
          left.parameters = right.parameters ∧ left.root = right.root ∧ provenance cut.earlier left right)

theorem EvidenceWithKeys.mono {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {source target : Input → Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop}
    (evidence : EvidenceWithKeys program dummy world source)
    (included : ∀ early late left right, source early late left right → target early late left right) :
    EvidenceWithKeys program dummy world target := by
  obtain ⟨cut, draw, marker, early | paired⟩ := evidence
  · exact ⟨cut, draw, marker, Or.inl early⟩
  · obtain ⟨left, right, first, second, parameters, root, facts⟩ := paired
    exact ⟨cut, draw, marker, Or.inr ⟨left, right, first, second, parameters, root, included _ _ _ _ facts⟩⟩

theorem EvidenceWithKeys.project {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {source : Input → Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop}
    {target : Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop}
    (evidence : EvidenceWithKeys program dummy world source)
    (included : ∀ early late left right, source early late left right → target early left right) :
    EvidenceWith program dummy world target :=
  evidence.mono included

theorem EvidenceWith.erase {A : Type} {program : Program A} {dummy : Digest} {world : World}
    {provenance : Input → NativeGoldPcsExecution.Context → NativeGoldPcsExecution.Context → Prop}
    (evidence : EvidenceWith program dummy world provenance) : Evidence program dummy world := by
  obtain ⟨cut, draw, marker, early | paired⟩ := evidence
  · exact ⟨cut, draw, marker, Or.inl early⟩
  · obtain ⟨left, right, first, second, parameters, root, _⟩ := paired
    exact ⟨cut, draw, marker, Or.inr ⟨left, right, first, second, parameters, root⟩⟩

def KnownInput {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (left : NativeGoldPcsExecution.Context) : Prop :=
  ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
    receipt ∈ reached.product.front.input.receipts ∧
    left = receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before ∧
    left.parameters = ctx.front.input.parameters 3

/-- The literal column key of a checked known-input receipt. -/
def KnownInputRead {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (world : World) (key : Input) : Prop :=
  ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
    receipt ∈ reached.product.front.input.receipts ∧
    receipt.call.source.parameters.queries.val ≠ 0 ∧
    ∃ (sample : NativeIndexRequest.Result) (sampled : SingleOpeningSamplingReceipt.Receipt
      (receipt.call.context ctx.front.tables ctx.front.fieldFuel receipt.before) world receipt.work sample),
      SingleOpeningColumnLaw.input sampled world = key

def ReconstructionOpening {Memory : Type} (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (right : NativeGoldPcsExecution.Context) : Prop :=
  ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
    receipt ∈ reached.radix.linear.receipts ∧ receipt.call.index = 0 ∧
    right = receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before

/-- The literal column key retained by the actual final-radix source opening. -/
def ReconstructionOpeningRead {Memory : Type} (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (world : World) (key : Input) : Prop :=
  ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
    receipt ∈ reached.radix.linear.receipts ∧ receipt.call.index = 0 ∧
    ∃ (sample : NativeIndexRequest.Result) (sampled : SingleOpeningSamplingReceipt.Receipt
      (receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before)
        world receipt.work sample),
      SingleOpeningColumnLaw.input sampled world = key

/-- Both literal keys come from the two indexed checks of the original input source. -/
def SameSourceOpeningReads {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (world : World) (early late : Input) : Prop :=
  ∃ known radix : NativeGoldRelationOpenings.Receipt Memory,
    known ∈ reached.product.front.input.receipts ∧ radix ∈ reached.radix.linear.receipts ∧
    known.call.index = 0 ∧ radix.call.index = 0 ∧
    known.call.source = radix.call.source ∧
    known.call.source = ⟨ctx.front.input.parameters 3, ctx.front.input.proof.input⟩ ∧
    let left := known.call.context ctx.front.tables ctx.front.fieldFuel known.before
    let right := radix.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel radix.before
    ∃ (first second : NativeIndexRequest.Result)
      (a : SingleOpeningSamplingReceipt.Receipt left world known.work first)
      (b : SingleOpeningSamplingReceipt.Receipt right world radix.work second),
      SingleOpeningColumnLaw.input a world = early ∧ SingleOpeningColumnLaw.input b world = late ∧
      NativeTranscriptExtension.Extends first.transcript (NativeGoldKeySwitchInputRadixQuote.columnKey right world b)

theorem native_pair_with_opening_keys {A Memory : Type} (program : Program A) (dummy : Digest)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (entry : NativeTranscriptFraming.Avoids marker ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (domain : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (quota : (ctx.front.input.parameters 3).queries.val = 128)
    (width : 3 ≤ (ctx.front.input.parameters 3).width.val)
    (origin : ∀ pcs : NativeGoldPcsExecution.Context, pcs.parameters = ctx.front.input.parameters 3 →
      CacheBackedSingleOpening.Origin pcs)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    EvidenceWithKeys program dummy world (fun key laterKey left right =>
      KnownInput ctx reached left ∧ ReconstructionOpening reached right ∧ KnownInputRead ctx reached world key ∧
        ReconstructionOpeningRead reached world laterKey ∧ SameSourceOpeningReads ctx reached world key laterKey) := by
  obtain ⟨frames, bytes, valid, absent⟩ := entry
  have framed : NativeTranscriptFraming.Framed ctx.front.parent := ⟨frames, bytes, valid⟩
  obtain ⟨knownCall, laterCall, knownMember, laterMember, knownIndex, laterIndex, sharedCall, source, first, second, a, b, lineage, firstDraw,
    laterDraw, typed, laterTyped, quoted, distinct, named, extended, framedLeft, framedRight, raw⟩ :=
    NativeGoldKeySwitchInputAncestor.original_selected_quote ctx single batch memory world reached result computed
      framed accumulator output small domain quota
  let left := knownCall.call.context ctx.front.tables ctx.front.fieldFuel knownCall.before
  let runtime := reached.context.runtime
  let right := laterCall.call.context runtime.tables runtime.fieldFuel laterCall.before
  have leftAt : left.parameters = ctx.front.input.parameters 3 := congrArg (fun key => key.parameters) source
  have parameters : left.parameters = right.parameters := congrArg (fun key => key.parameters) sharedCall
  have rightAt : right.parameters = ctx.front.input.parameters 3 := parameters.symm.trans leftAt
  obtain ⟨cut, earlyKey, lateKey, sameDraw, _⟩ := NativeGoldKeySwitchInputRadixQuote.cut_of_quote
    program ctx single batch memory world reached result computed observed domain quota laterCall laterMember
    (sharedCall.symm.trans source) second b (SingleOpeningColumnLaw.input a world) firstDraw laterDraw
    laterTyped quoted distinct raw
  have actual := NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt left world a
    (by rw [leftAt]; exact domain) (by rw [leftAt]; exact quota) firstDraw typed
  have marked := NativeFirstIndexSelector.selectMarked_of_entry marker ctx.front.parent.input
    (SingleOpeningColumnLaw.input b world) (SingleOpeningColumnLaw.input a world)
    (NativeFirstIndexSelector.markedEntry_of_extension marker ctx.front.parent _ NativeGoldKeySwitchInputAncestor.marker_valid
      frames bytes valid absent extended) named
  refine ⟨cut, by rw [earlyKey, sameDraw]; exact actual, by rw [earlyKey, lateKey]; exact marked, ?_⟩
  have leftLog := NativeGoldKeySwitchInputRadixQuote.known_input_log program ctx single batch memory world reached result
    computed observed knownCall knownMember
  have rightLog := NativeGoldKeySwitchInputRadixQuote.reconstruction_log ctx single batch memory world reached result computed
    laterCall laterMember
  have leftAccepted : SingleOpeningAvailability.Accepted world (run program world).run.2 left single ctx.front.workerFuel
      knownCall.memory knownCall.work := ⟨framedLeft, knownCall.completion, knownCall.after, leftLog.1.1, leftLog.1.2, leftLog.2⟩
  have rightAccepted : SingleOpeningAvailability.Accepted world (run program world).run.2 right single runtime.workerFuel
      laterCall.memory laterCall.work :=
    ⟨framedRight, laterCall.completion, laterCall.after, rightLog.1.1, rightLog.1.2, rightLog.2.trans observed⟩
  obtain ⟨earlyRead⟩ := NativeGoldKeySwitchInputRadixQuote.known_input_column_first program ctx single batch memory world
    reached result computed observed knownCall knownMember first a (by change left.parameters.queries.val ≠ 0; rw [leftAt, quota]; decide)
  have lateRead : ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input b world) := lateKey ▸ cut.first
  have leftDomain := NativeGoldPcsCheckedFrames.prepared_domain left world knownCall.work
    (NativeGoldPcsProgram.completed_origin left single ctx.front.workerFuel knownCall.memory world knownCall.work
      knownCall.completion leftLog.1.1).prepared (by rw [leftAt]; exact (small 3).1) (by rw [leftAt]; exact (small 3).2)
  have rightDomain := NativeGoldPcsCheckedFrames.prepared_domain right world laterCall.work
    (NativeGoldPcsProgram.completed_origin right single runtime.workerFuel laterCall.memory world laterCall.work
      laterCall.completion rightLog.1.1).prepared (by rw [rightAt]; exact (small 3).1) (by rw [rightAt]; exact (small 3).2)
  have logSize : NativeGoldBlockCode.logSize (ctx.front.input.parameters 3).code = 5 := by
    unfold NativeGoldBlockCode.logSize
    rw [domain]
    decide +kernel
  rcases at_cut program dummy world left knownCall.work first a (origin left leftAt) single ctx.front.workerFuel knownCall.memory
      leftAccepted safe earlyRead (by rw [leftAt]; exact logSize) (by rw [leftAt]; exact domain)
      (by rw [leftAt]; exact quota) (by rw [leftAt]; exact width) leftDomain.2 with early | leftWitness
  · exact Or.inl ⟨earlyRead.position, left.transcript.profile, early⟩
  · obtain ⟨leftCut⟩ := leftWitness
    rcases at_cut program dummy world right laterCall.work second b (origin right rightAt) single runtime.workerFuel laterCall.memory
        rightAccepted safe lateRead (by rw [rightAt]; exact logSize) (by rw [rightAt]; exact domain)
        (by rw [rightAt]; exact quota) (by rw [rightAt]; exact width) rightDomain.2 with early | rightWitness
    · exact Or.inl ⟨lateRead.position, right.transcript.profile, early⟩
    · obtain ⟨rightCut⟩ := rightWitness
      exact Or.inr ⟨left, right, earlyKey.symm ▸ leftCut, lateKey.symm ▸ rightCut,
        parameters, congrArg (fun key => key.root) sharedCall,
        ⟨knownCall, knownMember, rfl, leftAt⟩, ⟨laterCall, laterMember, laterIndex, rfl⟩,
        ⟨knownCall, knownMember, by change left.parameters.queries.val ≠ 0; rw [leftAt, quota]; decide,
          first, a, earlyKey.symm⟩,
        ⟨laterCall, laterMember, laterIndex, second, b, lateKey.symm⟩,
        ⟨knownCall, laterCall, knownMember, laterMember, knownIndex, laterIndex, sharedCall, source, first, second,
          a, b, earlyKey.symm, lateKey.symm, lineage⟩⟩

theorem native_pair_with_input {A Memory : Type} (program : Program A) (dummy : Digest)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (entry : NativeTranscriptFraming.Avoids marker ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (domain : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (quota : (ctx.front.input.parameters 3).queries.val = 128)
    (width : 3 ≤ (ctx.front.input.parameters 3).width.val)
    (origin : ∀ pcs : NativeGoldPcsExecution.Context, pcs.parameters = ctx.front.input.parameters 3 →
      CacheBackedSingleOpening.Origin pcs)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    EvidenceWith program dummy world (fun key left right =>
      KnownInput ctx reached left ∧ ReconstructionOpening reached right ∧ KnownInputRead ctx reached world key) := by
  exact (native_pair_with_opening_keys program dummy ctx single batch memory world reached result computed observed
    entry accumulator output small domain quota width origin safe).project (fun _ _ _ _ facts =>
      ⟨facts.1, facts.2.1, facts.2.2.1⟩)

theorem native_pair {A Memory : Type} (program : Program A) (dummy : Digest)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (entry : NativeTranscriptFraming.Avoids marker ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (domain : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (quota : (ctx.front.input.parameters 3).queries.val = 128)
    (width : 3 ≤ (ctx.front.input.parameters 3).width.val)
    (origin : ∀ pcs : NativeGoldPcsExecution.Context, pcs.parameters = ctx.front.input.parameters 3 →
      CacheBackedSingleOpening.Origin pcs)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    Evidence program dummy world :=
  (native_pair_with_input program dummy ctx single batch memory world reached result computed observed entry
    accumulator output small domain quota width origin safe).erase

private def allocated_origin (bundle : NativeGoldRoleConstruction.Bundle) (pcs : NativeGoldPcsExecution.Context)
    (parameter : pcs.parameters = NativeGoldPbsPrefixMarker.roles bundle 14) : CacheBackedSingleOpening.Origin pcs := by
  let entry := NativeGoldRoleConstruction.entry bundle
    (ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages 14))
  have good := NativeGoldRoleConstruction.entry_good bundle
    (ClassicalGoldRoleBundle.roleIndex (NativeGoldPbsParameters.stages 14))
  have actual := NativeGoldParameterInitialization.finish_origin entry.header entry.config entry.initialized good.2
  let result := Classical.choose actual
  have finished := (Classical.choose_spec actual).1
  have encoded := (Classical.choose_spec actual).2
  refine ⟨entry.request, entry.config, good.1, result, finished, ?_⟩
  rw [parameter]
  exact (NativeGoldEncodedParameters.retained_code entry.header result.code entry.initialized encoded).symm

theorem verifier_pair_with_opening_keys_in_history {A Memory : Type} (program : Program A) (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (history : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2.Sublist (run program world).run.2)
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    EvidenceWithKeys program dummy world (fun key laterKey left right =>
      KnownInput ready.context reached left ∧ ReconstructionOpening reached right ∧ KnownInputRead ready.context reached world key ∧
        ReconstructionOpeningRead reached world laterKey ∧
        SameSourceOpeningReads ready.context reached world key laterKey) := by
  have original := NativeGoldPbsFinalMarker.verification_origin ctx memory world ready reached result executed
  have facts := NativeGoldPbsFinalMarker.prepare_facts ctx memory world ready original.1 small publicBounds
  have parameters (index : Fin 6) := facts.2.2.2 index
  have source : ready.context.front.input.parameters 3 = NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14 :=
    parameters 3
  exact native_pair_with_opening_keys program dummy ready.context
    ctx.prefixContext.single ctx.prefixContext.batch ready.memory world reached result original.2.1 (original.2.2.trans history)
    facts.1 facts.2.1.le facts.2.2.1.le
    (fun index => by rw [parameters index]; exact NativeGoldPbsPrefixMarker.role_bounds ctx.prefixContext.bundle small _)
    (by rw [source]; exact domain)
    (by rw [source]; exact NativeGoldPbsPrefixMarker.roles_queries ctx.prefixContext.bundle quota 14)
    (by rw [source]; exact width)
    (fun pcs same => allocated_origin ctx.prefixContext.bundle pcs (same.trans source)) safe

theorem verifier_pair_with_input_in_history {A Memory : Type} (program : Program A) (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (history : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2.Sublist (run program world).run.2)
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    EvidenceWith program dummy world (fun key left right =>
      KnownInput ready.context reached left ∧ ReconstructionOpening reached right ∧ KnownInputRead ready.context reached world key) := by
  exact (verifier_pair_with_opening_keys_in_history program ctx memory dummy world ready reached result executed history
    small publicBounds domain quota width safe).project (fun _ _ _ _ facts =>
      ⟨facts.1, facts.2.1, facts.2.2.1⟩)

theorem verifier_pair_with_input {Memory : Type} (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2)) :
    EvidenceWith (NativeGoldPbsFinalMarker.program ctx memory) dummy world (fun key left right =>
      KnownInput ready.context reached left ∧ ReconstructionOpening reached right ∧ KnownInputRead ready.context reached world key) :=
  verifier_pair_with_input_in_history (NativeGoldPbsFinalMarker.program ctx memory) ctx memory dummy world
    ready reached result executed (List.Sublist.refl _) small publicBounds domain quota width safe

theorem verifier_pair {Memory : Type} (ctx : NativeGoldPbsFinalMarker.Context Memory) (memory : Memory)
    (dummy : Digest) (world : World) (ready : NativeGoldPbsFinalMarker.Ready Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.1 = some (ready, .verification reached result))
    (small : NativeGoldPbsFinalMarker.RoleBounds ctx) (publicBounds : NativeGoldPbsFinalMarker.PublicBounds ctx)
    (domain : (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128)
    (width : 3 ≤ (NativeGoldPbsPrefixMarker.roles ctx.prefixContext.bundle 14).width.val)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (run (NativeGoldPbsFinalMarker.program ctx memory) world).run.2)) :
    Evidence (NativeGoldPbsFinalMarker.program ctx memory) dummy world :=
  (verifier_pair_with_input ctx memory dummy world ready reached result executed small publicBounds
    domain quota width safe).erase

/-- The provenance and exact samples in the bad event are those of the two
accepted receipts. The recovered set is read at their own column cuts. -/
def MediumFailure {A : Type} (program : Program A) (dummy : Digest) (world : World) : Prop :=
  ∃ (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    (left right : NativeGoldPcsExecution.Context)
    (_ : AtCut program dummy world left cut.earlier)
    (late : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)),
    left.parameters = right.parameters ∧ left.root = right.root ∧
    nativeDraw cut.earlier world = cut.firstDraw ∧
    NativeFirstIndexSelector.selectMarked marker
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
    14 ≤ (Finset.univ.image cut.firstDraw).card ∧
    (known dummy late.decoded.field.data.context late.decoded.field.data.root late.source).card ≤ 21 ∧
    (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8

theorem medium_lifetime {A : Type} (program : Program A) (dummy : Digest) :
    law {world | MediumFailure program dummy world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  apply le_trans (measure_mono ?_) (NativeFinalSparseSource.overlap_lifetime program dummy
    (NativeFirstIndexSelector.selectMarked marker))
  rintro world ⟨cut, left, right, early, late, parameters, root, raw, chosen, size, available, few⟩
  exact ⟨cut.first.position, observed program dummy world _ cut early late parameters root raw chosen size available few⟩

end
end FormalProof4FHE.HasteBoots.NativeFinalPairedAvailability
