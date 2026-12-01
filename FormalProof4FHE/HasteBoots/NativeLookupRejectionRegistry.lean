module

public import FormalProof4FHE.HasteBoots.NativeLookupRejectionTrace
public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupLogBudget
public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupRegistry
public import FormalProof4FHE.HasteBoots.NativeLookupTranscriptExtension
public import FormalProof4FHE.HasteBoots.LookupBatchReceiptLogs
public import FormalProof4FHE.HasteBoots.LookupConsumedBatch
public import FormalProof4FHE.HasteBoots.LookupInputSeparation
public import FormalProof4FHE.HasteBoots.EqualityCollectorInputCongruence
import all FormalProof4FHE.HasteBoots.NativeSharedLookupChild
import all FormalProof4FHE.HasteBoots.NativeTranscript
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeLookupRejectionRegistry

open InputIndexedOracle (Input World block bytes)
open NativeFields (BabyBear)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeBabyBearLookupRegistry (Invocation PrepareFramesFit prepare acceptedPrepare_fork_sources
  acceptedPrepare_fork_requests fork_named_at_scalar_first fork_registry_on_scalar_fiber fork_requests_eq)
open NativeBabyBearLookupChild (forkSeedInput forkedBytes)
open NativeBabyBearLookupPrelude (schedule)
open NativeLookupRejectionTrace (Rejected)
open OracleProgram (Program run runPrefix)

structure Origin {A : Type} (program : Program A) (world : World) (input : Input) (call : Invocation)
    {width : ℕ} {rows : List (List BabyBear)} {selection : NativeLookupChallenge.Machine BabyBear6}
    (witness : Rejected width rows selection) where
  state : NativeDeferredOpeningBatch.State
  prepared : (run (prepare call.params call.helper call.registry call.data call.helpers.length call.parent) world).run.1 =
    some state
  framesFit : PrepareFramesFit call.data call.registry
  framed : NativeTranscriptFraming.Framed call.parent
  groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit
  flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
    ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length <
      TranscriptFrame.lengthLimit
  key : witness.reciprocal.coefficients.phase.pending.input = input
  reached :
    let child := forkedBytes call.data state.parent world
    let machine := (NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
      (NativeLookupBatch.initial (schedule call.data.requests) child) world).1
    (∃ entry ∈ machine.completed, entry.selection = selection ∧
      entry.job.request.width = width ∧ entry.job.request.rows = rows) ∨
      ∃ job todo, machine.control = .sampling job todo selection ∧
        job.request.width = width ∧ job.request.rows = rows
  batchLog : (NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial (schedule call.data.requests) (forkedBytes call.data state.parent world))
    world).2.Sublist (run program world).run.2
  seedLogged : NativeTranscript.Observation.output (forkSeedInput call.data state.parent) 0
    (bytes world (forkSeedInput call.data state.parent) 0 64) ∈ (run program world).run.2

/-- The reciprocal input quotes the seed of its registered lookup child,
including for a job still sampling when the child runs out of fuel. -/
theorem Origin.fork_at_first {A : Type} {program : Program A} {world : World} {input : Input} {call : Invocation}
    {width : ℕ} {rows : List (List BabyBear)} {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness)
    (first : ProgramFirstStreamRead.First program world input)
    (safe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world) :
    let seed := forkSeedInput call.data origin.state.parent
    NativeChildSeedView.quote input = some (block world seed 0 64) ∧
      seed ∈ ParentSeedCandidates.inputs (runPrefix first.position program world).run.2 := by
  let child := forkedBytes call.data origin.state.parent world
  let actions := schedule call.data.requests
  let machine := (NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial actions child) world).1
  have batch : NativeLookupTranscriptExtension.Batch child machine :=
    NativeLookupTranscriptExtension.batch_execute child babyBearBasis 31 call.params.lookupFuel
      (NativeLookupBatch.initial actions child) world (by decide +kernel)
      (NativeLookupTranscriptExtension.batch_initial child actions)
  have selected : NativeLookupTranscriptExtension.Selection child selection := by
    rcases origin.reached with ⟨entry, member, same, _, _⟩ | ⟨job, todo, active, _, _⟩
    · rw [← same]
      exact batch.2 entry member
    · have atJob := batch.1
      change machine.control = .sampling job todo selection at active
      rw [active] at atJob
      exact atJob
  have retained := selected.2 witness.reciprocal (by
    rw [witness.ordered]
    exact List.mem_cons_of_mem _ witness.inTail)
  have quote := (retained.1.header (NativeBabyBearLookupChild.forkedBytes_header call.data
    origin.state.parent world)).quote
  rw [origin.key] at quote
  obtain ⟨frames, parsed, _⟩ := acceptedPrepare_fork_sources call.params call.helper call.registry call.data
    call.helpers.length call.parent world origin.state origin.framesFit origin.framed origin.groupFits origin.flatFits
    origin.prepared
  exact ⟨quote, fork_named_at_scalar_first program world input _ first frames parsed origin.seedLogged quote safe⟩

/-- The registered schedule at the transcript-derived index provides the
actual rows and width for the rejection witness. -/
theorem Origin.job_at_input {A : Type} {program : Program A} {world : World} {input : Input} {call : Invocation}
    {width : ℕ} {rows : List (List BabyBear)} {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness) :
    ∃ job, (NativeLookupBatch.jobs (schedule call.data.requests))[LookupCompressionCount.fromInput input - 1]? =
      some job ∧ job.request.width = width ∧ job.request.rows = rows := by
  let parent := NativeBabyBearLookupChild.prepareParent origin.state.parent call.data.requests call.data.flatFits
  let child := forkedBytes call.data origin.state.parent world
  have seeded := LookupInitialReceipt.fork world parent NativeSharedLookupChild.childLabel
    NativeSharedLookupChild.childContext (by decide +kernel) (by decide +kernel)
  have descriptorFits : (NativeExtensionDescriptor.descriptor 6 31).length < TranscriptFrame.lengthLimit := by decide +kernel
  have framed : ReceiptSequence.Framed child :=
    (LookupInitialReceipt.identity NativeFields.babyBearModulus 6 31 world _ seeded.1 descriptorFits).1
  have empty : LookupCompressionCount.fromInput child.input = 0 := by
    calc
      _ = LookupCompressionCount.fromInput (NativeTranscript.forkChild world parent NativeSharedLookupChild.childLabel
          NativeSharedLookupChild.childContext).run.1.2.input :=
        LookupCompressionCount.identity NativeFields.babyBearModulus 6 31 world _ seeded.1 descriptorFits
      _ = 0 := by rw [LookupCompressionCount.fromInput, seeded.2]; rfl
  have indexed := NativeLookupRejectionTrace.batch_job_from_rejected_input call.params.lookupFuel
    (schedule call.data.requests) child world framed empty
  rcases origin.reached with ⟨entry, member, same, widthEq, rowsEq⟩ | ⟨job, todo, active, widthEq, rowsEq⟩
  · subst selection
    subst width
    subst rows
    have found := indexed.1 entry member witness
    rw [origin.key] at found
    exact ⟨entry.job, found, rfl, rfl⟩
  · subst width
    subst rows
    have found := indexed.2 job todo selection active witness
    rw [origin.key] at found
    exact ⟨job, found, rfl, rfl⟩

/-- Receipt and seed completion fix the registered schedule before a
rejected reciprocal stream is read. -/
theorem Origin.requests_eq_at_first {A : Type} {program : Program A} {world other : World} {input : Input}
    {left right : Invocation} {width otherWidth : ℕ} {rows otherRows : List (List BabyBear)}
    {selection otherSelection : NativeLookupChallenge.Machine BabyBear6}
    {leftWitness : Rejected width rows selection} {rightWitness : Rejected otherWidth otherRows otherSelection}
    (l : Origin program world input left leftWitness) (r : Origin program other input right rightWitness)
    (first : ProgramFirstStreamRead.First program world input)
    (otherFirst : ProgramFirstStreamRead.First program other input)
    (position : otherFirst.position = first.position)
    (leftSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (rightSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program other)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (fiber : (ParentFactorFiber.extend (runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (runPrefix first.position program) world).run) :
    left.data.requests = right.data.requests := by
  obtain ⟨lView, lWire, lParsed, _, lGrouped, lRead, lEncoded⟩ :=
    acceptedPrepare_fork_requests left.params left.helper left.registry left.data left.helpers.length left.parent world
      l.state l.framesFit l.framed l.groupFits l.flatFits l.prepared
  obtain ⟨rView, rWire, rParsed, _, rGrouped, rRead, rEncoded⟩ :=
    acceptedPrepare_fork_requests right.params right.helper right.registry right.data right.helpers.length right.parent other
      r.state r.framesFit r.framed r.groupFits r.flatFits r.prepared
  obtain ⟨lQuote, lNamed⟩ := l.fork_at_first first leftSafe
  obtain ⟨rQuote, rNamed⟩ := r.fork_at_first otherFirst rightSafe
  rw [position] at rNamed
  obtain ⟨_, sameView⟩ := fork_registry_on_scalar_fiber program world other first.position input _ _
    lView rView lParsed rParsed lNamed rNamed lQuote rQuote fiber seedSafe
  exact fork_requests_eq left.data right.data lView rView sameView lWire rWire lRead rRead lGrouped rGrouped lEncoded rEncoded

/-- The completed first-read history and reciprocal input fix the width
and rows used by both rejection witnesses. -/
theorem Origin.table_eq_at_first {A : Type} {program : Program A} {world other : World} {input : Input}
    {left right : Invocation} {width otherWidth : ℕ} {rows otherRows : List (List BabyBear)}
    {selection otherSelection : NativeLookupChallenge.Machine BabyBear6}
    {leftWitness : Rejected width rows selection} {rightWitness : Rejected otherWidth otherRows otherSelection}
    (l : Origin program world input left leftWitness) (r : Origin program other input right rightWitness)
    (first : ProgramFirstStreamRead.First program world input)
    (otherFirst : ProgramFirstStreamRead.First program other input)
    (position : otherFirst.position = first.position)
    (leftSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (rightSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program other)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (fiber : (ParentFactorFiber.extend (runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (runPrefix first.position program) world).run) :
    width = otherWidth ∧ rows = otherRows := by
  have requests := l.requests_eq_at_first r first otherFirst position leftSafe rightSafe seedSafe fiber
  obtain ⟨lJob, lAt, lWidth, lRows⟩ := l.job_at_input
  obtain ⟨rJob, rAt, rWidth, rRows⟩ := r.job_at_input
  rw [requests] at lAt
  have same := Option.some.inj (lAt.symm.trans rAt)
  exact ⟨lWidth.symm.trans (congrArg (fun job => job.request.width) same) |>.trans rWidth,
    lRows.symm.trans (congrArg (fun job => job.request.rows) same) |>.trans rRows⟩

/-- The batch log supplies the compression receipt and its deterministic
coefficient replay, even if the batch ends during reciprocal sampling. -/
theorem Origin.compression_at_first {A : Type} {program : Program A} {world : World} {input : Input}
    {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness)
    (first : ProgramFirstStreamRead.First program world input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    LookupCompressionReceipt.latest input = some (ReceiptFrameView.frame world witness.compression.coefficients.phase) ∧
    FieldConsumedReplay.Traced NativeFields.babyBearModulus witness.compression.coefficients ∧
    witness.compression.coefficients.phase.consumed ∈ ReceiptPayloadView.payloads
      (runPrefix first.position program world).run.2 := by
  let parent := NativeBabyBearLookupChild.prepareParent origin.state.parent call.data.requests call.data.flatFits
  let child := forkedBytes call.data origin.state.parent world
  let actions := schedule call.data.requests
  let executed := NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial actions child) world
  have seeded := LookupInitialReceipt.fork world parent NativeSharedLookupChild.childLabel
    NativeSharedLookupChild.childContext (by decide +kernel) (by decide +kernel)
  have descriptorFits : (NativeExtensionDescriptor.descriptor 6 31).length < TranscriptFrame.lengthLimit := by decide +kernel
  have framed : ReceiptSequence.Framed child :=
    (LookupInitialReceipt.identity NativeFields.babyBearModulus 6 31 world _ seeded.1 descriptorFits).1
  have quoted := NativeLookupRejectionTrace.batch_quoted_rejection call.params.lookupFuel actions child world framed
  have logs := LookupBatchReceiptLogs.initialized babyBearBasis 31 call.params.lookupFuel actions child world
  have consumed := LookupConsumedBatch.execute babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial actions child) world (LookupConsumedBatch.initial actions child)
  have headMem : witness.compression ∈ selection.draws := by rw [witness.ordered]; exact List.mem_cons_self
  have cert :
      LookupCompressionReceipt.latest witness.reciprocal.coefficients.phase.pending.input =
        some (ReceiptFrameView.frame world witness.compression.coefficients.phase) ∧
      FieldConsumedReplay.Traced NativeFields.babyBearModulus witness.compression.coefficients ∧
      (NativeTranscript.finishField world witness.compression.coefficients.phase).run.2.Sublist executed.2 := by
    rcases origin.reached with ⟨entry, member, same, widthEq, rowsEq⟩ | ⟨job, todo, active, widthEq, rowsEq⟩
    · subst selection
      subst width
      subst rows
      exact ⟨quoted.1 entry member witness, (consumed.2 entry member).2 _ headMem, logs.2 entry member _ headMem⟩
    · subst width
      subst rows
      have activeLog := logs.1
      have activeConsumed := consumed.1
      rw [active] at activeLog activeConsumed
      exact ⟨quoted.2 job todo selection active witness, activeConsumed.2 _ headMem, activeLog _ headMem⟩
  rw [origin.key] at cert
  have logged := origin.batchLog.subset (cert.2.2.subset (LookupReceiptLogs.output_member world _))
  exact ⟨cert.1, cert.2.1, QuotedReceiptFirstRead.named program world input _ first
    (LookupCompressionReceipt.member _ _ cert.1) logged safe⟩

/-- Across a completed first-read history, both rejection witnesses use the
same compressed table. The forbidden target consists of zero and its negated rows. -/
theorem Origin.compressed_table_eq_at_first {A : Type} {program : Program A}
    {world other : World} {input : Input} {left right : Invocation} {width otherWidth : ℕ}
    {rows otherRows : List (List BabyBear)} {selection otherSelection : NativeLookupChallenge.Machine BabyBear6}
    {leftWitness : Rejected width rows selection} {rightWitness : Rejected otherWidth otherRows otherSelection}
    (l : Origin program world input left leftWitness) (r : Origin program other input right rightWitness)
    (first : ProgramFirstStreamRead.First program world input)
    (otherFirst : ProgramFirstStreamRead.First program other input)
    (position : otherFirst.position = first.position)
    (leftSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (rightSafe : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program other)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (leftReceipt : ¬ ProgramReceiptCoverage.Bad program world)
    (rightReceipt : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world)
    (fiber : (ParentFactorFiber.extend (runPrefix first.position program) other).run =
      (ParentFactorFiber.extend (runPrefix first.position program) world).run) :
    NativeLookupChallenge.tableAt rows width leftWitness.compression.value =
      NativeLookupChallenge.tableAt otherRows otherWidth rightWitness.compression.value := by
  obtain ⟨widthEq, rowsEq⟩ := l.table_eq_at_first r first otherFirst position leftSafe rightSafe seedSafe fiber
  obtain ⟨leftQuote, leftTrace, leftNamed⟩ := l.compression_at_first first leftReceipt
  obtain ⟨rightQuote, rightTrace, rightNamed⟩ := r.compression_at_first otherFirst rightReceipt
  rw [position] at rightNamed
  have compression := leftWitness.compression_eq_on_prefix rightWitness program world other first.position input
    leftQuote rightQuote leftTrace rightTrace leftNamed rightNamed fiber collisionSafe
  subst otherWidth
  subst otherRows
  rw [compression]

private theorem Origin.reciprocal_source {A : Type} {program : Program A} {world : World}
    {input : Input} {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness) :
    NativeLookupBatchFuel.Source witness.reciprocal.coefficients world (run program world).run.2 ∧
      witness.reciprocal.coefficients.remaining = 0 := by
  let child := forkedBytes call.data origin.state.parent world
  let actions := schedule call.data.requests
  let executed := NativeLookupBatch.execute babyBearBasis 31 call.params.lookupFuel
    (NativeLookupBatch.initial actions child) world
  have traces := NativeLookupBatchFuel.batch_initialized call.params.lookupFuel actions child world
  have traced : NativeLookupBatchFuel.Traced selection world executed.2 := by
    rcases origin.reached with ⟨entry, member, same, _, _⟩ | ⟨job, todo, active, _, _⟩
    · rw [← same]; exact traces.2 entry member
    · have current := traces.1
      change (match executed.1.control with
        | .sampling _ _ selection => NativeLookupBatchFuel.Traced selection world executed.2
        | _ => True) at current
      change executed.1.control = .sampling job todo selection at active
      rw [active] at current
      exact current
  obtain ⟨source, complete⟩ := (witness.sources traced).2
  exact ⟨NativeLookupBatchFuel.mono source origin.batchLog, complete⟩

/-- A rejected draw is a completed six-coefficient sample of its actual
input stream, starting at offset zero. -/
theorem Origin.sampled {A : Type} {program : Program A} {world : World} {input : Input} {call : Invocation}
    {width : ℕ} {rows : List (List BabyBear)} {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness)
    (phase : NativeTranscript.FieldPhase) (key : phase.pending.input = input) (empty : phase.consumed = []) :
    ∃ fuel, (NativeFieldVectorLaw.values NativeFields.babyBearModulus fuel 6 phase world).elim False
      (fun coefficients => babyBearBasis.equivFun.symm coefficients = witness.reciprocal.value) := by
  obtain ⟨⟨fuel, state, _⟩, complete⟩ := origin.reciprocal_source
  have same := EqualityCollectorInputCongruence.coefficients NativeFields.babyBearModulus fuel 6
    (NativeLookupBatchFuel.start witness.reciprocal.coefficients) phase world
    (origin.key.trans key.symm) (by simp [NativeLookupBatchFuel.start, empty])
  refine ⟨fuel, ?_⟩
  rw [← same, NativeFieldVectorLaw.values, state]
  simp only [NativeFieldVectorValues.project, complete, ite_true, Nat.zero_add, Option.elim_some]
  exact witness.reciprocalValue.symm

private theorem Origin.reciprocal_header {A : Type} {program : Program A} {world : World} {input : Input}
    {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness) :
    LookupInputSeparation.HasHeader NativeFields.babyBearModulus 6 witness.reciprocal.coefficients.phase ∧
      witness.reciprocal.coefficients.phase.label = NativeLookupChallenge.reciprocalLabel := by
  let parent := NativeBabyBearLookupChild.prepareParent origin.state.parent call.data.requests call.data.flatFits
  let child := forkedBytes call.data origin.state.parent world
  let actions := schedule call.data.requests
  let initial := NativeLookupBatch.initial (K := BabyBear6) actions child
  have seeded := LookupInitialReceipt.fork world parent NativeSharedLookupChild.childLabel
    NativeSharedLookupChild.childContext (by decide +kernel) (by decide +kernel)
  have descriptorFits : (NativeExtensionDescriptor.descriptor 6 31).length < TranscriptFrame.lengthLimit := by decide +kernel
  have framed : ReceiptSequence.Framed child :=
    (LookupInitialReceipt.identity NativeFields.babyBearModulus 6 31 world _ seeded.1 descriptorFits).1
  have separated := LookupInputSeparation.batch_execute babyBearBasis 31 call.params.lookupFuel initial world _
    (LookupBatchReceiptOrder.initial actions child world framed)
    (show LookupInputSeparation.BatchSeparated 6 initial from ⟨True.intro, by simp [initial, NativeLookupBatch.initial]⟩)
    descriptorFits
  have member : witness.reciprocal ∈ selection.draws := by
    rw [witness.ordered]
    exact List.mem_cons_of_mem _ witness.inTail
  have labels := LookupBatchReceiptLabels.execute babyBearBasis 31 call.params.lookupFuel initial world
    (LookupBatchReceiptLabels.initial actions child)
  have labelled (group : LookupReceiptLabels.Group selection.draws) :
      witness.reciprocal.coefficients.phase.label = NativeLookupChallenge.reciprocalLabel := by
    obtain ⟨head, tail, ordered, _, tailLabels⟩ := group
    obtain ⟨_, rfl⟩ := List.cons.inj (ordered.symm.trans witness.ordered)
    exact tailLabels _ witness.inTail
  rcases origin.reached with ⟨entry, reached, same, _, _⟩ | ⟨job, todo, active, _, _⟩
  · subst selection
    exact ⟨(separated.2 entry reached).2 _ member, labelled (labels.2 entry reached)⟩
  · have current := separated.1
    have currentLabels := labels.1
    rw [active] at current currentLabels
    exact ⟨current.2 _ member, labelled (witness.group currentLabels)⟩

theorem Origin.reciprocal_read_header {A : Type} {program : Program A} {world : World} {input : Input}
    {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness) :
    NativeBabyBearLookupLogBudget.reciprocalReadHeader input := by
  obtain ⟨header, label⟩ := origin.reciprocal_header
  have last := header.last
  rw [origin.key, label] at last
  exact last

/-- Completing the seed and receipt observations leaves the rejected
reciprocal key fresh at its first ambient read. -/
theorem Origin.fresh_at_first {A : Type} {program : Program A} {world : World} {input : Input} {call : Invocation}
    {width : ℕ} {rows : List (List BabyBear)} {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness)
    (first : ProgramFirstStreamRead.First program world input) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (ParentFactorFiber.extend (runPrefix first.position program) world).run.2 world) input 0 := by
  have header := origin.reciprocal_header.1
  obtain ⟨inputFrames, decoded⟩ := header.framed
  rw [origin.key] at decoded
  have encoded : input = TranscriptFrame.encodeMany inputFrames := (TranscriptFrame.decodeAll_sound _ _ decoded).2
  let past := runPrefix first.position program
  have rejected := header.rejected
  rw [origin.key] at rejected
  have parentFresh := ParentSeedCompletion.unseen past world input first.fresh rejected
  have unseen := ReceiptCandidateCompletion.unseen_extended (ParentSeedCompletion.extend past) world input parentFresh
    (fun raw _ => by rw [encoded]; exact NativeTranscript.receipt_not_frame_stream raw inputFrames)
  exact FreshShakeTail.observed_fresh _ world input 0 (fun position _ =>
    CausalStreamExposure.unseen_coordinates _ _ unseen position)

/-- A registered rejection at the first read of the indicated key. -/
def RejectionAtKey {A : Type} (program : Program A) (rowCap position : ℕ) (input : Input) : Set World :=
  {world | ∃ (call : Invocation) (width : ℕ) (rows : List (List BabyBear))
    (selection : NativeLookupChallenge.Machine BabyBear6) (witness : Rejected width rows selection)
    (_ : Origin program world input call witness)
    (first : ProgramFirstStreamRead.First program world input),
    first.position = position ∧
    ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world ∧
    ¬ ProgramReceiptCoverage.Bad program world ∧ rows.length + 1 ≤ rowCap}

/-- A rejection with the seed and receipt exceptions removed. -/
def RejectionAt {A : Type} (program : Program A) (rowCap position : ℕ) : Set World :=
  {world | ¬ ProgramParentSeedCollision.Bad program world ∧ ¬ ProgramReceiptCollision.Bad program world ∧
    ∃ input, world ∈ RejectionAtKey program rowCap position input}

/-- Every reached rejection outside the seed and receipt exceptions
appears at an actual first read of its reciprocal stream. -/
theorem Origin.mem_rejection {A : Type} {program : Program A} {world : World}
    {input : Input} {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6}
    {witness : Rejected width rows selection} (origin : Origin program world input call witness)
    (ordered : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (receiptSafe : ¬ ProgramReceiptCoverage.Bad program world)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world)
    {rowCap : ℕ} (bounded : rows.length + 1 ≤ rowCap) :
    world ∈ ⋃ position, RejectionAt program rowCap position := by
  obtain ⟨⟨fuel, state, logs⟩, done⟩ := origin.reciprocal_source
  let field := witness.reciprocal.coefficients
  let initial := NativeFieldVector.initial (NativeLookupBatchFuel.start field) 6
  cases fuel with
  | zero =>
    change initial = field at state
    change field.remaining = 0 at done
    rw [← state] at done
    exact False.elim ((by decide : ¬ (6 : ℕ) = 0) done)
  | succ fuel =>
    have member : NativeTranscript.Observation.output field.phase.pending.input 0
        (bytes world field.phase.pending.input 0 4) ∈
        (NativeFieldVector.execute NativeFields.babyBearModulus (fuel + 1) initial world).2 := by
      simp only [NativeFieldVector.execute, initial, NativeFieldVector.initial, OfNat.ofNat_ne_zero, ite_false]
      apply List.mem_append_left
      simp only [CanonicalTranscriptSampler.executePrefix, apply_ite Prod.snd, List.append_nil, ite_self]
      exact List.mem_cons_self
    have logged := logs.subset member
    change NativeTranscript.Observation.output witness.reciprocal.coefficients.phase.pending.input 0 _ ∈ _ at logged
    rw [origin.key] at logged
    obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world input 0 _
      (by rw [← List.length_pos_iff, InputIndexedOracle.bytes_length]; decide) logged
    exact Set.mem_iUnion.mpr ⟨first.position, seedSafe, collisionSafe, input, call, width, rows, selection,
      witness, origin, first, rfl, ordered, receiptSafe, bounded⟩

open MeasureTheory ProbabilityTheory OracleSpec OracleComp in
open scoped Classical in
/-- For a fresh reciprocal key, the conditional mass of registered
rejections outside the receipt and seed exceptions is at most one field
point per table row plus zero. -/
theorem Origin.rejection_bound_at_first {A : Type} {program : Program A} {world : World}
    {input : Input} {call : Invocation} {width : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6} {witness : Rejected width rows selection}
    (origin : Origin program world input call witness)
    (rowCap : ℕ) (first : ProgramFirstStreamRead.First program world input) (dummy : NativeRootMessage.Digest)
    (ordered : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (receiptSafe : ¬ ProgramReceiptCoverage.Bad program world)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    let past := ParentFactorFiber.extend (runPrefix first.position program)
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      (RejectionAtKey program rowCap first.position input) ≤
      ((rows.length + 1 : ℕ) : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ) := by
  intro past
  let : SampleableType BabyBear6 := SampleableType.ofFintype _
  let targets := (0 :: (NativeLookupChallenge.tableAt rows width witness.compression.value).map Neg.neg).toFinset
  let phase : NativeTranscript.FieldPhase := ⟨⟨input, dummy⟩, NativeLookupChallenge.reciprocalLabel, []⟩
  let checkpoint := { CheckpointExecution.empty NativeMerkleShapeFamily.shape with
    hash := JointHashCache.project (past world).run.2 }
  have replay := ParentFactorFiber.replay (OracleProgram.prefix_replay first.position program)
  have uniform := NativeFieldVectorLaw.eventual_le_uniform replay world
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape checkpoint rfl
    NativeFields.babyBearModulus (by decide) 6 phase (origin.fresh_at_first first)
    (fun coefficients => babyBearBasis.equivFun.symm coefficients ∈ targets)
  refine (FactorPosteriorMismatch.conditional_mono replay world _ _ ?_).trans (uniform.trans ?_)
  · rintro other fiber ⟨otherCall, otherWidth, otherRows, otherSelection, otherWitness, candidate,
      otherFirst, position, otherOrdered, otherReceipt, _⟩
    have same := origin.compressed_table_eq_at_first candidate first otherFirst position ordered otherOrdered
      seedSafe receiptSafe otherReceipt collisionSafe fiber
    obtain ⟨fuel, sampled⟩ := candidate.sampled phase rfl rfl
    refine ⟨fuel, ?_⟩
    cases values : NativeFieldVectorLaw.values NativeFields.babyBearModulus fuel 6 phase other with
    | none => simp only [values, Option.elim_none] at sampled
    | some coefficients =>
      simp only [values, Option.elim_some] at sampled ⊢
      rw [sampled]
      change otherWitness.reciprocal.value ∈
        (0 :: (NativeLookupChallenge.tableAt rows width witness.compression.value).map Neg.neg).toFinset
      rw [same, List.mem_toFinset, List.mem_cons]
      exact otherWitness.zero_or_pole.imp id (fun ⟨pole, member, equal⟩ =>
        List.mem_map.mpr ⟨pole, member, equal.symm⟩)
  · have filtered : Finset.univ.filter (fun r : BabyBear6 => r ∈ targets) = targets := by
      ext r
      simp
    refine (SampleableType.prEvent_uniformSample_equiv babyBearBasis.equivFun.symm.toEquiv
      (fun r => r ∈ targets)).le.trans ?_
    rw [SampleableType.prEvent_uniformSample, filtered, NativeExtensionFields.babyBear_card]
    apply ENNReal.div_le_div_right
    have count : targets.card ≤ rows.length + 1 :=
      (List.toFinset_card_le _).trans (by simp [NativeLookupChallenge.tableAt])
    exact_mod_cast count

/-- A row cap on the prepared requests bounds the rejected job. -/
theorem Origin.rows_le_of_requests {A : Type} {program : Program A} {world : World}
    {input : Input} {call : Invocation} {width cap : ℕ} {rows : List (List BabyBear)}
    {selection : NativeLookupChallenge.Machine BabyBear6} {witness : Rejected width rows selection}
    (origin : Origin program world input call witness)
    (tables : ∀ request ∈ call.data.requests.val, request.table.length + 1 ≤ cap) :
    rows.length + 1 ≤ cap := by
  obtain ⟨job, indexed, _, jobRows⟩ := origin.job_at_input
  have member := List.mem_of_getElem? indexed
  unfold NativeLookupBatch.jobs at member
  obtain ⟨action, scheduled, mapped⟩ := List.mem_filterMap.mp member
  cases action with
  | request ordinal => contradiction
  | sample actual =>
    have equal : actual = job := Option.some.inj mapped
    subst actual
    unfold schedule NativeLookupBatch.schedule at scheduled
    obtain ⟨group, inSchedule, inGroup⟩ := List.mem_flatten.mp scheduled
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp inSchedule
    rcases List.mem_cons.mp inGroup with impossible | inRepetitions
    · contradiction
    · obtain ⟨repetition, equal⟩ := List.mem_ofFn.mp inRepetitions
      have requestEq := congrArg NativeLookupBatch.Job.request (NativeLookupBatch.Action.sample.inj equal)
      rw [← jobRows, ← requestEq]
      simpa only [NativeBabyBearLookupPrelude.Request.sample, List.length_map] using
        tables (call.data.requests.val.get index) (List.get_mem _ _)

open NativeLookupBatch (jobs initial execute) in
open NativeFieldFuelLimit (FirstReadSuspension) in
/-- A registered batch cutoff is covered by reciprocal rejection or
coefficient suspension once its fuel exceeds the no-rejection allowance. -/
theorem registered_cutoff_mem {A : Type} (program : Program A) (world : World) (call : Invocation)
    (state : NativeDeferredOpeningBatch.State) (rowCap cap : ℕ)
    (tables : ∀ request ∈ call.data.requests.val, request.table.length + 1 ≤ rowCap)
    (prepared : (run (prepare call.params call.helper call.registry call.data call.helpers.length call.parent)
      world).run.1 = some state)
    (framesFit : PrepareFramesFit call.data call.registry)
    (framed : NativeTranscriptFraming.Framed call.parent)
    (groupFits : (NativeBabyBearLookupChild.grouped call.data.requests).length < TranscriptFrame.lengthLimit)
    (flatFits : (NativeBabyBearColumnAuthentication.rowCodec.encode
      ⟨NativeBabyBearLookupChild.multiplicities call.data.requests, call.data.flatFits⟩).length <
        TranscriptFrame.lengthLimit)
    (seedLogged : NativeTranscript.Observation.output (forkSeedInput call.data state.parent) 0
      (bytes world (forkSeedInput call.data state.parent) 0 64) ∈ (run program world).run.2)
    (included : (execute babyBearBasis 31 call.params.lookupFuel
      (initial (schedule call.data.requests) (forkedBytes call.data state.parent world)) world).2.Sublist
      (run program world).run.2)
    (budget : 4 * (schedule call.data.requests).length + 4 +
      (4 * cap * (0 + 2)) * ((jobs (schedule call.data.requests)).length + 1) < 4 * call.params.lookupFuel)
    (cutoff : ∀ next, (execute babyBearBasis 31 call.params.lookupFuel
      (initial (schedule call.data.requests) (forkedBytes call.data state.parent world)) world).1.control ≠ .finished next)
    (ordered : ¬ SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (seedSafe : ¬ ProgramParentSeedCollision.Bad program world)
    (receiptSafe : ¬ ProgramReceiptCoverage.Bad program world)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    world ∈ (⋃ position, RejectionAt program rowCap position) ∪
      (⋃ position, FirstReadSuspension program NativeFields.babyBearModulus cap 6 position) := by
  rcases NativeLookupRejectionTrace.cutoff_rejection program (schedule call.data.requests)
    (forkedBytes call.data state.parent world) world call.params.lookupFuel cap budget included cutoff with
    (⟨entry, member, ⟨witness⟩⟩ | ⟨job, todo, selection, active, ⟨witness⟩⟩) | suspension
  · let origin : Origin program world _ call witness :=
      ⟨state, prepared, framesFit, framed, groupFits, flatFits, rfl,
        Or.inl ⟨entry, member, rfl, rfl, rfl⟩, included, seedLogged⟩
    exact Or.inl (origin.mem_rejection ordered seedSafe receiptSafe collisionSafe (origin.rows_le_of_requests tables))
  · let origin : Origin program world _ call witness :=
      ⟨state, prepared, framesFit, framed, groupFits, flatFits, rfl,
        Or.inr ⟨job, todo, active, rfl, rfl⟩, included, seedLogged⟩
    exact Or.inl (origin.mem_rejection ordered seedSafe receiptSafe collisionSafe (origin.rows_le_of_requests tables))
  · exact Or.inr suspension

open MeasureTheory ProbabilityTheory in
/-- Charge rejections only at first reads that match an input predicate
known to hold for all attained rejections. -/
theorem rejection_le_first_read_charge {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (cap : ℕ)
    (eligible : Input → Prop)
    (eligibleAt : ∀ position input world, world ∈ RejectionAtKey program cap position input → eligible input) :
    InputIndexedOracle.law (⋃ position, RejectionAt program cap position) ≤
      ∫⁻ world, ∑' position,
        NativeBabyBearLookupLogBudget.lookupFactorReadScore eligible
          ((cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) (runPrefix position program world).run
        ∂InputIndexedOracle.law := by
  classical
  let rate : ENNReal := (cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)
  let score := NativeBabyBearLookupLogBudget.lookupFactorReadScore (A := A) eligible rate
  have perPosition (position : ℕ) :
      InputIndexedOracle.law (RejectionAt program cap position) ≤
        ∫⁻ world, score (runPrefix position program world).run ∂InputIndexedOracle.law := by
    let past := ParentFactorFiber.extend (runPrefix position program)
    let replay := ParentFactorFiber.replay (OracleProgram.prefix_replay position program)
    apply OracleFiberOuterBound.score_bound replay (RejectionAt program cap position) (fun packet => score packet.1.1.1.1)
    intro world
    change (InputIndexedOracle.law[|{other | (past other).run = (past world).run}]) (RejectionAt program cap position) ≤
      score (runPrefix position program world).run
    by_cases attained : ∃ reference, (past reference).run = (past world).run ∧ reference ∈ RejectionAt program cap position
    · obtain ⟨reference, packet, seedSafe, collisionSafe, input, hit⟩ := attained
      have allowed := eligibleAt position input reference hit
      obtain ⟨call, width, rows, selection, witness, origin, first, numbered, ordered, receiptSafe, capped⟩ := hit
      subst position
      have old := ParentFactorFiber.old_packet (runPrefix first.position program) world reference packet
      have selected := first.selected
      have scoreEq : score (runPrefix first.position program world).run = rate := by
        rw [← old]
        simp only [score, NativeBabyBearLookupLogBudget.lookupFactorReadScore,
          NativeBabyBearLookupLogBudget.lookupFactorReadEligible, first.active, first.positive, first.fresh, allowed,
          and_self, ite_true]
      rw [scoreEq]
      have bound := origin.rejection_bound_at_first cap first dummy ordered seedSafe receiptSafe collisionSafe
      have fiberEq : {other | (past other).run = (past reference).run} =
          {other | (past other).run = (past world).run} := by
        ext other
        exact ⟨fun h => h.trans packet, fun h => h.trans packet.symm⟩
      change (InputIndexedOracle.law[|{other | (past other).run = (past reference).run}]) _ ≤ _ at bound
      rw [fiberEq] at bound
      refine (FactorPosteriorMismatch.conditional_mono replay world
        (fun other => other ∈ RejectionAt program cap first.position)
        (fun other => other ∈ RejectionAtKey program cap first.position input) ?_).trans
        (bound.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr capped) _))
      intro other pair occurred
      obtain ⟨_, _, otherInput, otherHit⟩ := occurred
      have sameInput : otherInput = input := by
        obtain ⟨_, _, _, _, _, _, otherFirst, numbered, _, _, _⟩ := otherHit
        have selectedOther := otherFirst.selected
        rw [numbered, ParentFactorFiber.old_packet (runPrefix first.position program)
          reference other (pair.trans packet.symm), selected] at selectedOther
        exact Option.some.inj selectedOther.symm
      exact sameInput ▸ otherHit
    · have empty := FactorPosteriorMismatch.conditional_mono replay world
        (fun other => other ∈ RejectionAt program cap position) (fun _ => False)
        (fun other same hit => attained ⟨other, same, hit⟩)
      exact empty.trans (by simp)
  calc
    _ ≤ ∑' position, ∫⁻ world, score (runPrefix position program world).run ∂InputIndexedOracle.law :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum perPosition)
    _ = ∫⁻ world, ∑' position, score (runPrefix position program world).run ∂InputIndexedOracle.law := by
      rw [lintegral_tsum]
      intro position
      exact (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) score).aemeasurable

open MeasureTheory in
open NativeBabyBearLookupLogBudget (LookupFactorKeyBudget reciprocalReadHeader lookup_factor_first_read_charge_le_budget) in
open ClosedByteMachine (Instruction State Tape take initialise) in
/-- The verifier pays only for distinct reciprocal keys. The attacker's
contribution is bounded by its lifetime work. -/
theorem rejection_le_attacker_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel verificationBudget : ℕ) (verify : State → Program A)
    (dummy : NativeRootMessage.Digest) (cap : ℕ)
    (covered : ∀ world, LookupFactorKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1)
      world reciprocalReadHeader verificationBudget) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker verify
    InputIndexedOracle.law (⋃ position, RejectionAt program cap position) ≤
      ((cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + verificationBudget) := by
  intro attacker program
  let keyCap := fun world => (run attacker world).run.2.length + verificationBudget
  let work := ClosedByteMachineWork.lifetimeWork code publicData privateData
  let rate := (cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)
  have budget (world : World) : LookupFactorKeyBudget program world reciprocalReadHeader (keyCap world) :=
    LookupFactorKeyBudget.bind attacker verify world reciprocalReadHeader _ verificationBudget
      (LookupFactorKeyBudget.log attacker world reciprocalReadHeader) (covered world)
  refine (rejection_le_first_read_charge program dummy cap reciprocalReadHeader ?_).trans
    (le_trans (lintegral_mono (fun world =>
      lookup_factor_first_read_charge_le_budget program world reciprocalReadHeader rate (keyCap world) (budget world))) ?_)
  · intro position input world hit
    obtain ⟨_, _, _, _, _, origin, _⟩ := hit
    exact origin.reciprocal_read_header
  · have charge (world : World) : rate * keyCap world ≤ rate * (work world + verificationBudget) := by
      have before : ((run attacker world).run.2.length : ENNReal) ≤
          ClosedByteMachineWork.prefixWork code publicData privateData fuel world :=
        Nat.cast_le.mpr (ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world)
      have lifetime : ClosedByteMachineWork.prefixWork code publicData privateData fuel world ≤ work world :=
        le_iSup (fun budget => ClosedByteMachineWork.prefixWork code publicData privateData budget world) fuel
      exact mul_le_mul' le_rfl (by simpa only [keyCap, Nat.cast_add] using
        (add_le_add (before.trans lifetime) (le_refl (verificationBudget : ENNReal))))
    have measured : Measurable work := ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData
    have integrand : Measurable (fun world => work world + (verificationBudget : ENNReal)) :=
      measured.add measurable_const
    refine (lintegral_mono charge).trans ?_
    rw [lintegral_const_mul _ integrand,
      lintegral_add_left measured (fun _ => (verificationBudget : ENNReal)), lintegral_const]
    simp [work, rate, ClosedByteMachineWork.expectedWork]

open MeasureTheory in
/-- The total observation count bounds the first-read charge. -/
theorem rejection_le_expected_observations {A : Type} (program : Program A)
    (dummy : NativeRootMessage.Digest) (cap : ℕ) :
    InputIndexedOracle.law (⋃ position, RejectionAt program cap position) ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) *
        ((cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) ∂InputIndexedOracle.law := by
  refine (rejection_le_first_read_charge program dummy cap (fun _ => True) (fun _ _ _ _ => trivial)).trans ?_
  apply lintegral_mono
  intro world
  simpa only [mul_comm] using NativeBabyBearLookupLogBudget.lookup_factor_first_read_charge_le_budget
    program world (fun _ => True) ((cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ))
    (run program world).run.2.length (NativeBabyBearLookupLogBudget.LookupFactorKeyBudget.log program world _)

open MeasureTheory in
/-- Any work meter covering the original observations also pays the rejection charge. -/
theorem rejection_le_expected_work {A : Type} (program : Program A) (dummy : NativeRootMessage.Digest)
    (cap : ℕ) (work : World → ENNReal)
    (covered : ∀ world, ((run program world).run.2.length : ENNReal) ≤ work world) :
    InputIndexedOracle.law (⋃ position, RejectionAt program cap position) ≤
      ∫⁻ world, work world * ((cap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ)) ∂InputIndexedOracle.law :=
  (rejection_le_expected_observations program dummy cap).trans
    (lintegral_mono (fun world => mul_le_mul' (covered world) le_rfl))

open MeasureTheory in
open NativeFieldFuelLimit (FirstReadSuspension suspensionRisk) in
/-- A set of registered cutoffs covered by the two first-read events pays
both charges against the same work meter. -/
theorem cutoff_le_expected_work {A : Type} (program : Program A) (dummy : NativeRootMessage.Digest)
    (bad : Set World) (rowCap coefficientCap : ℕ)
    (work : World → ENNReal) (covered : ∀ world, ((run program world).run.2.length : ENNReal) ≤ work world)
    (classified : bad ⊆ (⋃ position, RejectionAt program rowCap position) ∪
      (⋃ position, FirstReadSuspension program NativeFields.babyBearModulus coefficientCap 6 position)) :
    InputIndexedOracle.law bad ≤
      (∫⁻ world, work world * ((rowCap : ENNReal) / (NativeFields.babyBearModulus ^ 6 : ℕ))
        ∂InputIndexedOracle.law) +
      ∫⁻ world, work world * suspensionRisk NativeFields.babyBearModulus coefficientCap 6 ∂InputIndexedOracle.law := by
  refine (measure_mono classified).trans ((measure_union_le _ _).trans (add_le_add
    (rejection_le_expected_work program dummy rowCap work covered) ?_))
  refine (NativeFieldFuelLimit.firstReadSuspension_le program NativeFields.babyBearModulus coefficientCap 6).trans ?_
  exact lintegral_mono (fun world => mul_le_mul' (covered world) le_rfl)

end FormalProof4FHE.HasteBoots.NativeLookupRejectionRegistry
