module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
public import FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedWord
public import FormalProof4FHE.HasteBoots.NativeGoldBatchCandidateSeparation
public import FormalProof4FHE.HasteBoots.NativeGoldSingleCandidateSeparation
public import FormalProof4FHE.HasteBoots.SingleOpeningSelectedWord
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
public import FormalProof4FHE.HasteBoots.SingleOpeningRectangularAcceptance
public import FormalProof4FHE.HasteBoots.NativeGoldBatchChallengeHistory
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedChecks
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtractionFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionCandidateCipher
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
@[expose] public section

/-! Two completed checks of the final key-switch coefficient object, derived
from the original execution. Full parameters, roots, parents and memory remain
in the actual receipts. Query quotas and security admission are unrestricted.
Source identity alone does not establish fresh or independent oracle inputs. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- An actual extraction tail round identifies the first positive read
of its stream in the full key-switch execution. -/
theorem extraction_round_first_read {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (result : NativeGoldRelationOpenings.Result Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work result))
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound)
    (found : work.machine.inner.rounds[position]? = some entry)
    (positive : (NativeGoldKeySwitchExtraction.shape (NativeGoldKeySwitchProgram.extractionContext ctx reached)).width.val ≠ 0) :
    Nonempty (ProgramFirstStreamRead.First (NativeGoldKeySwitchProgram.program ctx single batch memory) world
      (NativeGoldPackedZeroFieldInvariant.fieldPhase entry.draw.request).pending.input) := by
  let extraction := NativeGoldKeySwitchProgram.extractionContext ctx reached
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ computed
  have source := NativeGoldKeySwitchExtraction.program_origin extraction single reached.completed.batches.memory
    world work result origin.extraction
  refine NativeGoldSingleZeroReturned.completed_round_first_read _ extraction.parent
    (NativeGoldKeySwitchExtraction.shape extraction) extraction.input.proof.extraction.zero extraction.zeroFuel
    world [work.claim] ?_ position entry ?_ positive ?_
  · rw [← source.machine]
    exact source.finished
  · rw [← source.machine]
    exact found
  · have observed := NativeGoldExtractionHistory.zero_observed extraction single reached.completed.batches.memory
      world work result origin.extraction
    rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached _ computed]
    exact observed.trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

/-- The original extraction round has a fresh stream on the prefix
refined by completing earlier receipt keys. -/
theorem extraction_round_fresh {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (result : NativeGoldRelationOpenings.Result Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work result))
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound)
    (found : work.machine.inner.rounds[position]? = some entry)
    (positive : (NativeGoldKeySwitchExtraction.shape (NativeGoldKeySwitchProgram.extractionContext ctx reached)).width.val ≠ 0)
    (frontFramed : NativeTranscriptFraming.Framed ctx.front.parent)
    (bits : ctx.front.input.key.config.bits.val ≤ 20)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048)
    (output : ctx.front.input.outputA.val.length ≤ 728)
    (bounded : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧
      (ctx.front.input.parameters index).numVariables.val ≤ 21) :
    let program := NativeGoldKeySwitchProgram.program ctx single batch memory
    let phase := NativeGoldPackedZeroFieldInvariant.fieldPhase entry.draw.request
    ∃ first : ProgramFirstStreamRead.First program world phase.pending.input,
      FreshShakeTail.Fresh (NativeShakeKernel.observed
        (ReceiptCandidateCompletion.extend (fun other => OracleProgram.runPrefix first.position program other) world).run.2 world)
        phase.pending.input phase.consumed.length := by
  obtain ⟨first⟩ := extraction_round_first_read ctx single batch memory world reached work result
    computed position entry found positive
  let extraction := NativeGoldKeySwitchProgram.extractionContext ctx reached
  let shape := NativeGoldKeySwitchExtraction.shape extraction
  let proof := extraction.input.proof.extraction.zero
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ computed
  have source := NativeGoldKeySwitchExtraction.program_origin extraction single reached.completed.batches.memory
    world work result origin.extraction
  have finished : (NativeGoldSingleZeroVerifier.execute shape proof extraction.zeroFuel
      (NativeGoldSingleZeroVerifier.initial extraction.parent shape proof) world).1.inner.control =
      .finished [work.claim] := by rw [← source.machine]; exact source.finished
  obtain ⟨_, _, _, _, _, contract, _⟩ := NativeGoldSingleZeroReturned.returned
    extraction.parent shape proof extraction.zeroFuel world [work.claim] finished
  have member := contract.progress.draws entry (List.mem_of_getElem? (source.machine ▸ found))
  have small : NativeGoldSingleZeroFrameBounds.Small shape := by
    refine ⟨(bounded 0).1, ?_, ?_⟩
    · change 2 ≤ 2 ^ 21
      decide
    · change max 2 (max 1 0) ≤ 1024
      decide
  have parents := NativeGoldKeySwitchProductFrames.program_parents ctx.front single batch memory world
    reached.product origin.front accumulator output bounded
  have lookup := NativeGoldKeySwitchLookupFrames.completed ctx single batch memory world reached _ computed
    bits (bounded 3) (bounded 5)
  have parentFramed : NativeTranscriptFraming.Framed extraction.parent :=
    NativeTranscriptFraming.of_extension frontFramed (parents.1.trans lookup)
  have extended := NativeGoldSingleZeroTranscriptExtension.draw_request_pending_extension
    extraction.parent shape proof extraction.zeroFuel world small entry.draw member
  obtain ⟨frames, encoded, _⟩ := NativeTranscriptFraming.of_extension parentFramed extended
  exact ⟨first, NativeGoldPackedZeroFieldInvariant.fresh_at_first_read _ world entry.draw.request first frames encoded⟩

private theorem extraction_observed {Memory : Type} (ctx : NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldKeySwitchExtraction.Work) (result : NativeGoldRelationOpenings.Result Memory)
    (origin : NativeGoldKeySwitchExtraction.Origin ctx single memory world work result) :
    (run (NativeGoldKeySwitchExtraction.openings ctx work single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  simp only [NativeGoldKeySwitchExtraction.program, origin.tables, OracleProgram.run_bind,
    ObservationReplay.run_bind, NativeGoldSingleZeroVerifier.run_steps, ← origin.machine,
    NativeGoldKeySwitchExtraction.afterZero, origin.finished, origin.terminal,
    run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  exact List.sublist_append_right _ _

theorem extraction_receipt {Memory : Type} (ctx : NativeGoldKeySwitchExtraction.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 =
      .verification work (.done progress)) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory, receipt ∈ progress.receipts ∧
      receipt.call.index = 0 ∧ receipt.call.source = work.terminal.source ∧
      receipt.call.query = work.terminal.query ∧ receipt.call.value = ctx.input.proof.extraction.value ∧
      receipt.call.opening = ctx.input.proof.extraction.opening ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
        single ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work _ computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel
    0 (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have calls := trace.done_calls progress origin.opened
  let call : NativeGoldRelationOpenings.Call :=
    ⟨0,work.terminal.source,work.terminal.query,ctx.input.proof.extraction.value,ctx.input.proof.extraction.opening⟩
  have present : call ∈ progress.receipts.map NativeGoldRelationOpenings.Receipt.call := by
    rw [calls]
    simp [NativeGoldKeySwitchExtraction.items,call]
  obtain ⟨receipt,member,same⟩ := List.mem_map.mp present
  have checked := trace.receipts progress origin.opened receipt member
  rcases checked with impossible | checked
  · cases impossible
  exact ⟨receipt,member,congrArg NativeGoldRelationOpenings.Call.index same,
    congrArg NativeGoldRelationOpenings.Call.source same,congrArg NativeGoldRelationOpenings.Call.query same,
    congrArg NativeGoldRelationOpenings.Call.value same,congrArg NativeGoldRelationOpenings.Call.opening same,checked.1,
    checked.2.trans (extraction_observed ctx single memory world work _ origin)⟩

private theorem oracle_eq {first second : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored}
    (parameters : first.parameters = second.parameters) (root : first.root = second.root) : first = second := by
  cases first
  cases second
  cases parameters
  cases root
  rfl

/-- The NTT coefficient batch and output extraction single opening retain
one whole original source object, selected by slot d even when roots alias. -/
theorem initialized {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work (.done progress))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ∃ coefficient : NativeGoldNttRelationOpenings.Receipt Memory,
        coefficient ∈ child.completion.receipts ∧ coefficient.call.index = 0 ∧
        NativeGoldNttRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel batch ctx.front.workerFuel world coefficient ∧
      ∃ extraction : NativeGoldRelationOpenings.Receipt Memory,
        extraction ∈ progress.receipts ∧ extraction.call.index = 0 ∧
        NativeGoldRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel single ctx.front.workerFuel world extraction ∧
        coefficient.call.source = extraction.call.source ∧
        extraction.call.source = work.terminal.source ∧
        extraction.call.value = ctx.front.input.proof.extraction.value ∧
        (run (NativeGoldBatchPcsProgram.program (coefficient.call.context ctx.front.tables ctx.front.fieldFuel coefficient.before)
          batch ctx.front.workerFuel coefficient.memory) world).run.2.Sublist
          (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2 ∧
        (run (NativeGoldPcsProgram.program (extraction.call.context ctx.front.tables ctx.front.fieldFuel extraction.before)
          single ctx.front.workerFuel extraction.memory) world).run.2.Sublist
          (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2 ∧
        NativeGoldPbsNttLoop.Checked ctx.front.tables reached.product.front.shape ctx.front.fieldFuel
          batch ctx.front.workerFuel world child ∧
        child.call.coefficients.parameters = ctx.front.input.parameters 0 ∧
        child.call.evaluations.parameters = ctx.front.input.parameters 1 ∧
        extraction.call.query = work.terminal.query := by
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ computed
  obtain ⟨child,member,index,parameters,evParameters,root,_,_,checked,nttObserved⟩ :=
    NativeGoldKeySwitchNttHistory.initialized ctx.front single batch memory world reached.product.front
      reached.product.ntt reached.product.context _ origin.front
  obtain ⟨coefficient,coMember,coIndex,coSource,_,_,_,coChecked,coObserved⟩ :=
    NativeGoldNttCoefficientReceipt.initialized
      (child.call.context ctx.front.tables reached.product.front.shape ctx.front.fieldFuel ctx.front.workerFuel child.before)
      batch child.memory world child.work child.completion checked
  let extractionContext := NativeGoldKeySwitchProgram.extractionContext ctx reached
  have extractionOrigin := NativeGoldKeySwitchExtraction.program_origin extractionContext single
    reached.completed.batches.memory world work _ origin.extraction
  have terminal := NativeGoldKeySwitchExtraction.prepare_spec extractionContext work.tables work.claim work.terminal
    extractionOrigin.terminal
  have pp := terminal.2.2.2.2.1
  have rootAt := terminal.2.2.2.2.2
  obtain ⟨extraction,exMember,exIndex,exSource,exQuery,exValue,_,exChecked,exObserved⟩ :=
    extraction_receipt extractionContext single reached.completed.batches.memory world work progress origin.extraction
  refine ⟨child,member,index,coefficient,coMember,coIndex,coChecked,
    extraction,exMember,exIndex,exChecked,?_,exSource,exValue,?_,?_,checked,parameters,evParameters,exQuery⟩
  · rw [coSource,exSource]
    exact oracle_eq (parameters.trans pp.symm) (Option.some.inj (root.symm.trans rootAt))
  · rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached _ computed]
    exact coObserved.trans (nttObserved.trans
      ((NativeGoldKeySwitchNttHistory.ntt_observed ctx.front single batch memory world reached.product.front
        reached.product.ntt reached.product.context _ origin.front).trans (List.sublist_append_left _ _)))
  · rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached _ computed]
    exact exObserved.trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))

/-- Both actual opening receipts give framed acceptances in the enclosing
observation history. The entry framing and source bounds are shared with
the native key-switch framing proof. -/
theorem framed_pair {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work (.done progress)))
    (frontFramed : NativeTranscriptFraming.Framed ctx.front.parent)
    (bits : ctx.front.input.key.config.bits.val ≤ 20)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (history : List NativeTranscript.Observation)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist history) :
    ∃ (coefficient : NativeGoldNttRelationOpenings.Receipt Memory)
      (extraction : NativeGoldRelationOpenings.Receipt Memory),
      coefficient.call.source = extraction.call.source ∧
      extraction.call.source = work.terminal.source ∧
      extraction.call.query = work.terminal.query ∧
      extraction.call.value = ctx.front.input.proof.extraction.value ∧
      NativeGoldBatchAnySourceRisk.Accepted world history
        (coefficient.call.context ctx.front.tables ctx.front.fieldFuel coefficient.before)
        batch ctx.front.workerFuel coefficient.memory coefficient.work ∧
      SingleOpeningAvailability.Accepted world history
        (extraction.call.context ctx.front.tables ctx.front.fieldFuel extraction.before)
        single ctx.front.workerFuel extraction.memory extraction.work := by
  obtain ⟨child, member, _, coefficient, coMember, first, coChecked, extraction, exMember, _,
    exChecked, shared, terminal, exValue, coLog, exLog, childChecked, coParams, evParams, exQuery⟩ :=
    initialized ctx single batch memory world reached work progress computed
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ computed
  have parents := NativeGoldKeySwitchProductFrames.program_parents ctx.front single batch memory world
    reached.product origin.front accumulator output small
  have front := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world
    reached.product.front reached.product.ntt reached.product.context _ origin.front
  have links := NativeGoldKeySwitchPrefix.links_origin ctx.front reached.product.front.bound
    reached.product.front.table reached.product.front.work reached.product.front.input world reached.product.front front.links
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ reached.product.front.shape links.2.2.2.2.2
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.front.parent ctx.front.input world
    reached.product.front.bound front.bound
  have width : reached.product.front.shape.width.val ≤ 4 := by rw [shape.2.1]; exact (small 0).1
  have polynomial : reached.product.front.shape.polynomialSize.val ≤ 1024 := by rw [shape.1]; omega
  have coFramed := NativeGoldNttFullExtension.coefficient_framed
    (child.call.context ctx.front.tables reached.product.front.shape ctx.front.fieldFuel ctx.front.workerFuel child.before)
    batch child.memory world child.work child.completion childChecked width polynomial
    (coParams.symm ▸ small 0) (evParams.symm ▸ small 1)
    (NativeTranscriptFraming.of_extension frontFramed (parents.2 child member)) coefficient coMember first
  have lookup := NativeGoldKeySwitchLookupFrames.completed ctx single batch memory world reached _ computed
    bits (small 3) (small 5)
  have extractionFramed := NativeTranscriptFraming.of_extension frontFramed (parents.1.trans lookup)
  have exFramed := NativeGoldKeySwitchExtractionFrames.opening_framed
    (NativeGoldKeySwitchProgram.extractionContext ctx reached) single reached.completed.batches.memory
    world work progress origin.extraction (small 0) extractionFramed extraction exMember
  exact ⟨coefficient, extraction, shared, terminal, exQuery, exValue,
    ⟨coFramed, coefficient.completion, coefficient.after, coChecked.1, coChecked.2, coLog.trans observed⟩,
    ⟨exFramed, extraction.completion, extraction.after, exChecked.1, exChecked.2, exLog.trans observed⟩⟩

/-- The two address layouts yield the same word when both openings use the
same original source and the two records refer to its snapshots. -/
theorem shared_word (dummy : NativeRootMessage.Digest)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters) (root : batch.root = single.root)
    (context : NativeRootMessage.Digest)
    (before after : List NativeTranscript.Observation)
    (batchLog singleLog : NativeRootFamilySourceSelection.Log)
    (batchRecorded : ⟨(context,0),⟨batch.root,batchLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy before).checkpoints.checkpoints)
    (singleRecorded : ⟨(context,0),⟨single.root,singleLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (before ++ after)).checkpoints.checkpoints) :
    HEq (NativeGoldBatchSelectedWord.word dummy context batch.root batch batchLog)
      (SingleOpeningSelectedWord.word dummy context single.root single singleLog) := by
  have history := SourceHistoryOwnerLog.selected_append dummy before after context batch.root 0 batchLog batchRecorded
  have early := SourceHistoryOwnerLog.of_snapshot dummy before context batch.root 0 batchLog batchRecorded
  have late := SourceHistoryOwnerLog.of_snapshot dummy (before ++ after) context single.root 0 singleLog singleRecorded
  rw [← root] at late
  have logs : batchLog = singleLog := early.symm.trans (history.symm.trans late)
  cases batch
  cases single
  simp only at parameters root
  subst_vars
  rfl

/-- Context hashing and the prepared single-opening layout recover the
shared word from the two native history records. -/
theorem shared_prepared_word (dummy : NativeRootMessage.Digest)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters) (root : batch.root = single.root)
    (world : World) (work : NativeGoldPcsWorkers.Prepared)
    (prepared : (run single.prefix world).run.1 = .prepared work)
    (origin : CacheBackedSingleOpening.Origin single)
    (batchContext singleContext : NativeRootMessage.Digest)
    (batchHashed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row batch.parameters) world).run.1 =
      some batchContext)
    (singleHashed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row single.parameters) world).run.1 =
      some singleContext)
    (before after : List NativeTranscript.Observation)
    (batchLog singleLog : NativeRootFamilySourceSelection.Log)
    (batchRecorded : ⟨(batchContext,0),⟨batch.root,batchLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy before).checkpoints.checkpoints)
    (singleRecorded : ⟨(singleContext,0),⟨work.root,singleLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (before ++ after)).checkpoints.checkpoints) :
    HEq (NativeGoldBatchSelectedWord.word dummy batchContext batch.root batch batchLog)
      (SingleOpeningRectangularChecks.source single world work prepared
        (SingleOpeningRectangularChecks.Frozen dummy singleContext work singleLog)) := by
  rw [parameters] at batchHashed
  have context := Option.some.inj (batchHashed.symm.trans singleHashed)
  subst singleContext
  have preparedRoot := (NativeGoldPcsOpeningChecks.prepared_parameters single.tables single.parameters
    single.transcript single.root single.query single.claimed single.opening single.fieldFuel world work prepared).2.2
  rw [preparedRoot] at singleRecorded
  rw [SingleOpeningSelectedWord.prepared_word dummy batchContext single world work prepared origin singleLog]
  exact shared_word dummy batch single parameters root batchContext before after batchLog singleLog
    batchRecorded singleRecorded

local instance pairDigestDecisions : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The exact accepted extraction draw uses recovered payloads in its own
immutable source checkpoint. -/
theorem single_view_draws_known {Memory : Type} (dummy : NativeRootMessage.Digest)
    (single : NativeGoldPcsExecution.Context) (world : World) (work : NativeGoldPcsWorkers.Prepared)
    (history : List NativeTranscript.Observation) (origin : CacheBackedSingleOpening.Origin single)
    (view : SingleOpeningRectangularAcceptance.View dummy single world work history origin)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (accepted : SingleOpeningAvailability.Accepted world history single choose fuel memory work)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding
      dummy NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    ∀ index, view.draw index ∈ NativeGoldBatchCandidateSeparation.knownAt dummy view.context single.root
      single.parameters.code view.log :=
  NativeGoldSingleCandidateSeparation.accepted_draws_known dummy single world work history origin view
    choose fuel memory accepted truthful safe

/-- At equal source keys, the batch-selected checkpoint and the accepted
extraction view recover precisely the same partial payload set. -/
theorem shared_known_columns (dummy : NativeRootMessage.Digest)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters)
    (field : NativeGoldBatchFieldInputView.View) (before history : List NativeTranscript.Observation)
    (context : NativeRootMessage.Digest) (log : NativeRootFamilySourceSelection.Log)
    (root : field.data.root = single.root) (contextEq : field.data.context = context)
    (batchSnapshot : ⟨(field.data.context, 0), ⟨field.data.root,
      NativeGoldBatchSelectedSource.log dummy before field⟩⟩ ∈
        (NativeGoldBatchFamilyAvailability.reconstructed dummy history).checkpoints.checkpoints)
    (singleSnapshot : ⟨(context, 0), ⟨single.root, log⟩⟩ ∈
        (NativeGoldBatchFamilyAvailability.reconstructed dummy history).checkpoints.checkpoints) :
    HEq (NativeGoldBatchCandidateSeparation.known dummy batch before field)
      (NativeGoldBatchCandidateSeparation.knownAt dummy context single.root single.parameters.code log) := by
  have early := SourceHistoryOwnerLog.of_snapshot dummy history field.data.context field.data.root 0
    (NativeGoldBatchSelectedSource.log dummy before field) batchSnapshot
  have late := SourceHistoryOwnerLog.of_snapshot dummy history context single.root 0 log singleSnapshot
  rw [contextEq, root] at early
  have logEq := early.symm.trans late
  unfold NativeGoldBatchCandidateSeparation.known
  rw [contextEq, root, logEq]
  cases batch
  cases single
  simp only at parameters
  subst_vars
  rfl

/-- Recover the common raw word in a joint history containing both accepted
calls. The batch log comes from its original positive field read, and the
extraction log comes from the accepted single-opening view. -/
theorem shared_accepted_word {BatchMemory SingleMemory : Type}
    (dummy : NativeRootMessage.Digest) (world : World)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters) (root : batch.root = single.root)
    (batchWork : NativeGoldBatchPcsProgram.Prepared) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single)
    (batchScheduler : NativeGoldBatchPcsProgram.Scheduler BatchMemory)
    (singleScheduler : NativeGoldPcsProgram.Scheduler SingleMemory)
    (batchFuel singleFuel : ℕ) (batchMemory : BatchMemory) (singleMemory : SingleMemory)
    (before after : List NativeTranscript.Observation) (field : NativeGoldBatchFieldInputView.View)
    (parsed : NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase batchWork).pending.input = some field)
    (offset : ℕ) (values : InputIndexedOracle.Input) (positive : values ≠ []) :
    let history := before ++ .output (NativeGoldBatchRandomLaw.phase batchWork).pending.input offset values :: after
    NativeGoldBatchAnySourceRisk.Accepted world history batch batchScheduler batchFuel batchMemory batchWork →
    SingleOpeningAvailability.Accepted world history single singleScheduler singleFuel singleMemory singleWork →
    ObservationReplay.Agrees world history →
    ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy history) →
    (∃ view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin,
      HEq (NativeGoldBatchSelectedWord.word dummy field.data.context batch.root batch
        (NativeGoldBatchSelectedSource.log dummy before field))
        (SingleOpeningRectangularChecks.source single world singleWork view.prepared
          (SingleOpeningRectangularChecks.Frozen dummy view.context singleWork view.log))) ∨
    NativeRootFamilyLifetime.Bad dummy history := by
  dsimp only
  intro batchAccept singleAccept truthful safe
  have available := SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy single world singleWork origin _
    singleScheduler singleFuel singleMemory singleAccept truthful
  rcases available with ⟨⟨view⟩⟩ | bad
  · left
    refine ⟨view, ?_⟩
    obtain ⟨_, hashed, _, snapshots, _⟩ := NativeGoldBatchSelectedSource.accepted_selected
      dummy batch world batchWork batchScheduler batchFuel batchMemory before after field parsed
      offset values positive batchAccept truthful safe
    obtain ⟨_, completion, _, executed, _, _⟩ := batchAccept
    have prepared := (NativeGoldBatchPcsProgram.completed_origin batch batchScheduler
      batchFuel batchMemory world batchWork completion executed).prepared
    have batchSnapshot := snapshots 0
    rw [(NativeGoldBatchPcsProgram.prepared_binding batch world batchWork prepared).1] at batchSnapshot
    exact shared_prepared_word dummy batch single parameters root world singleWork view.prepared
      origin field.data.context view.context hashed view.hashed _ [] _ view.log batchSnapshot
      (by simpa only [List.append_nil] using view.snapshots 0)
  · exact Or.inr bad

set_option maxHeartbeats 600000 in
/-- The original accepted extraction columns are all present in the
checkpoint selected before the coefficient batch's first field read. -/
theorem shared_accepted_known {BatchMemory SingleMemory : Type}
    (dummy : NativeRootMessage.Digest) (world : World)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters) (root : batch.root = single.root)
    (batchWork : NativeGoldBatchPcsProgram.Prepared) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single)
    (batchScheduler : NativeGoldBatchPcsProgram.Scheduler BatchMemory)
    (singleScheduler : NativeGoldPcsProgram.Scheduler SingleMemory)
    (batchFuel singleFuel : ℕ) (batchMemory : BatchMemory) (singleMemory : SingleMemory)
    (before after : List NativeTranscript.Observation) (field : NativeGoldBatchFieldInputView.View)
    (parsed : NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase batchWork).pending.input = some field)
    (offset : ℕ) (values : InputIndexedOracle.Input) (positive : values ≠ []) :
    let history := before ++ .output (NativeGoldBatchRandomLaw.phase batchWork).pending.input offset values :: after
    ∀ (view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin),
    NativeGoldBatchAnySourceRisk.Accepted world history batch batchScheduler batchFuel batchMemory batchWork →
    SingleOpeningAvailability.Accepted world history single singleScheduler singleFuel singleMemory singleWork →
    ObservationReplay.Agrees world history →
    ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy history) →
    ∀ index, Fin.cast (by rw [parameters]) (view.draw index) ∈
      NativeGoldBatchCandidateSeparation.known dummy batch before field := by
  dsimp only
  intro view batchAccept singleAccept truthful safe index
  obtain ⟨_, hashed, _, snapshots, _⟩ := NativeGoldBatchSelectedSource.accepted_selected
    dummy batch world batchWork batchScheduler batchFuel batchMemory before after field parsed
    offset values positive batchAccept truthful safe
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := batchAccept
  have prepared := (NativeGoldBatchPcsProgram.completed_origin batch batchScheduler batchFuel batchMemory
    world batchWork completion executed).prepared
  obtain ⟨_, _, _, native⟩ :=
    NativeGoldBatchFieldExposure.prepared_phase batch world batchWork prepared frames parent valid fits
  have fieldRoot : field.data.root = batch.root :=
    congrArg (fun view : NativeGoldBatchFieldInputView.View => view.data.root) (Option.some.inj (parsed.symm.trans native))
  have preparedRoot := (NativeGoldBatchPcsProgram.prepared_binding batch world batchWork prepared).1
  have singleRoot := (NativeGoldPcsOpeningChecks.prepared_parameters single.tables single.parameters single.transcript
    single.root single.query single.claimed single.opening single.fieldFuel world singleWork view.prepared).2.2
  rw [parameters] at hashed
  have contextEq := Option.some.inj (hashed.symm.trans view.hashed)
  have early := snapshots 0
  rw [preparedRoot, ← fieldRoot] at early
  have late := view.snapshots 0
  rw [singleRoot] at late
  have common := shared_known_columns dummy batch single parameters field before _ view.context view.log
    (fieldRoot.trans root) contextEq early late
  have known := single_view_draws_known dummy single world singleWork _ origin view
    singleScheduler singleFuel singleMemory singleAccept truthful safe index
  have transfer {n m : ℕ} (size : n = m) {left : Finset (Fin n)} {right : Finset (Fin m)}
      (same : HEq left right) (pos : Fin m) (present : pos ∈ right) :
      Fin.cast size.symm pos ∈ left := by
    subst m
    exact (eq_of_heq same).symm ▸ present
  exact transfer (by rw [parameters]) common (view.draw index) known

/-- Find the earliest positive read of the actual coefficient batch's field
input in the joint history, including an earlier partial prequery. -/
theorem batch_first_field_read {Memory : Type}
    (dummy : NativeRootMessage.Digest) (world : World)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (scheduler : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (history : List NativeTranscript.Observation)
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world history ctx scheduler fuel memory work) :
    ∃ (field : NativeGoldBatchFieldInputView.View) (before : List NativeTranscript.Observation)
      (offset : ℕ) (values : InputIndexedOracle.Input) (after : List NativeTranscript.Observation),
      NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase work).pending.input = some field ∧
      CausalStreamExposure.seen before (NativeGoldBatchRandomLaw.phase work).pending.input = false ∧
      values ≠ [] ∧ history = before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after := by
  have seen := (NativeGoldBatchChallengeHistory.accepted_exposures ctx world work
    history scheduler fuel memory accepted).2
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := accepted
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx scheduler fuel memory
    world work completion executed).prepared
  obtain ⟨context, _, phase, parsed⟩ := NativeGoldBatchFieldExposure.prepared_phase
    ctx world work prepared frames parent valid fits
  let field : NativeGoldBatchFieldInputView.View :=
    ⟨frames, ⟨context, ctx.root, ctx.queries, ctx.values⟩, work.geometry.randomCount⟩
  have inputEq : NativeGoldBatchFirstFieldSource.input field =
      (NativeGoldBatchRandomLaw.phase work).pending.input := by
    rw [← phase, NativeGoldBatchFieldInputView.phase_input]
    rfl
  obtain ⟨sourceLog, recovered⟩ := NativeGoldBatchFirstFieldSource.recover_exists dummy
    history field (inputEq.symm ▸ seen)
  obtain ⟨before, offset, values, after, unseen, positive, split, _⟩ :=
    NativeGoldBatchFirstFieldSource.recover_sound dummy history field sourceLog recovered
  rw [inputEq] at unseen split
  exact ⟨field, before, offset, values, after, parsed, unseen, positive, split⟩

/-- An accepted coefficient batch either has separating weights at its
original field first read or produces the charged native program event. -/
theorem accepted_batch_matrix_separates_or_failure {A Memory : Type}
    (dummy : NativeRootMessage.Digest) (program : OracleProgram.Program A) (world : World)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (scheduler : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world (run program world).run.2
      ctx scheduler fuel memory work) :
    NativeGoldBatchCandidateSeparation.failure dummy ctx primitive ctx.parent.profile program world ∨
      ∃ (field : NativeGoldBatchFieldInputView.View)
        (first : ProgramFirstStreamRead.First program world (NativeGoldBatchRandomLaw.phase work).pending.input),
        NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase work).pending.input = some field ∧
        field.data.root = ctx.root ∧
        ¬NativeGoldBatchCandidateSeparation.matrixBad dummy ctx primitive
          (OracleProgram.runPrefix first.position program world).run.2 field
          (NativeGoldBatchRecoveredMatrix.random ctx work.state) := by
  have seen := (NativeGoldBatchChallengeHistory.accepted_exposures ctx world work
    (run program world).run.2 scheduler fuel memory accepted).2
  obtain ⟨first⟩ := ProgramFirstStreamRead.recover program world _ seen
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := accepted
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx scheduler fuel memory world work completion executed).prepared
  obtain ⟨context, _, _, parsed⟩ :=
    NativeGoldBatchFieldExposure.prepared_phase ctx world work prepared frames parent valid fits
  let field : NativeGoldBatchFieldInputView.View :=
    ⟨frames, ⟨context, ctx.root, ctx.queries, ctx.values⟩, work.geometry.randomCount⟩
  by_cases mismatch : NativeGoldBatchCandidateSeparation.matrixBad dummy ctx primitive
      (OracleProgram.runPrefix first.position program world).run.2 field
      (NativeGoldBatchRecoveredMatrix.random ctx work.state)
  · exact Or.inl (NativeGoldBatchCandidateSeparation.prepared_matrix_failure dummy ctx primitive
      program world work prepared frames parent valid fits field parsed first mismatch)
  · exact Or.inr ⟨field, first, parsed, rfl, mismatch⟩

set_option maxHeartbeats 1000000 in
/-- Outside checkpoint disagreement and the charged matrix failure,
an accepted batch with enough distinct draws fixes an interpolated
candidate on every one of its original sampled columns. -/
theorem accepted_batch_candidate_or_failure {A Memory : Type}
    (dummy : NativeRootMessage.Digest) (program : OracleProgram.Program A) (world : World)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (scheduler : NativeGoldBatchPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize ctx.parameters.code + 1)))
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world (run program world).run.2
      ctx scheduler fuel memory work)
    (safe : ¬CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    NativeGoldBatchCandidateSeparation.failure dummy ctx primitive ctx.parent.profile program world ∨
      ∃ (field : NativeGoldBatchFieldInputView.View)
        (first : ProgramFirstStreamRead.First program world (NativeGoldBatchRandomLaw.phase work).pending.input)
        (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
        (draw : Fin ctx.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize ctx.parameters.code)),
        NativeGoldPcsDraws.typed (NativeGoldBlockCode.logSize ctx.parameters.code) ctx.parameters.queries.val
          work.sample.draws = some draw ∧
        (let before := (OracleProgram.runPrefix first.position program world).run.2
         let available := NativeGoldBatchCandidateSeparation.known dummy ctx before field
         let raw := NativeGoldBatchSelectedWord.selected dummy before field ctx
         let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
         (Finset.univ.image draw).card < ctx.parameters.code.messageBlocks.val ∨
          ∃ selected : available.powersetCard ctx.parameters.code.messageBlocks.val,
            let candidate := ResponseCoefficients.sourceCandidate domain available raw selected
            (∀ i row, BlockEncoder.encode domain (candidate row) (draw i) = raw (draw i) row) ∧
            ∀ query : NativeGoldBatchRectangularData.Query work,
              NativeGoldBatchRectangularData.claimed ctx work query =
                matrixEvaluation (NativeGoldBatchRectangularData.left ctx world work prepared
                  (NativeGoldBatchRectangularData.groupOf ctx work query))
                  (NativeGoldBatchRectangularData.right ctx world work prepared query)
                  (RectangularMatrixResponse.extractTable domain
                    (NativeGoldBlockCodeMeaning.constructor_dimensions tables message block blowup
                      ctx.parameters.code constructed).2.2.1
                    (fun pos row => BlockEncoder.encode domain (candidate row) pos))) := by
  rcases accepted_batch_matrix_separates_or_failure dummy program world ctx work scheduler fuel memory
    primitive accepted with bad | ⟨field, first, parsed, root, separated⟩
  · exact Or.inl bad
  · right
    let before := (OracleProgram.runPrefix first.position program world).run.2
    let after := (run program world).run.2.drop (first.position + 1)
    let bytes := InputIndexedOracle.bytes world (NativeGoldBatchRandomLaw.phase work).pending.input first.offset first.count
    have positive : bytes ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [InputIndexedOracle.bytes_length]
      exact first.positive
    obtain ⟨bound, atPosition⟩ := List.getElem?_eq_some_iff.mp first.outputAt
    have parts := List.take_append_drop first.position (run program world).run.2
    rw [List.drop_eq_getElem_cons bound, atPosition, ← first.history] at parts
    change before ++ .output (NativeGoldBatchRandomLaw.phase work).pending.input first.offset bytes :: after =
      (run program world).run.2 at parts
    have truthful := (OracleProgram.run_replay program).truthful world
    rw [← parts] at accepted safe truthful
    obtain ⟨prepared, draw, typed, ordered, random, groups, finishes⟩ :=
      NativeGoldBatchSelectedChecks.accepted_checks dummy ctx world work tables message block blowup
        constructed primitive scheduler fuel memory before after field parsed first.offset bytes
        positive accepted truthful safe
    refine ⟨field, first, prepared, draw, typed, ?_⟩
    dsimp only
    by_cases enough : ctx.parameters.code.messageBlocks.val ≤ (Finset.univ.image draw).card
    · right
      have known := NativeGoldBatchCandidateSeparation.accepted_draws_known dummy ctx world work tables
        message block blowup constructed scheduler fuel memory before after field parsed first.offset
        bytes positive accepted truthful safe draw ordered
      have randomChecks : RectangularMatrixOpeningKernel.Checks (m := ctx.parameters.code.messageBlocks.val)
          (NativeGoldBatchResponseMeaning.Domain ctx primitive)
          (NativeGoldBatchSelectedWord.selected dummy before field ctx)
          (NativeGoldBatchRecoveredMatrix.random ctx work.state)
          (NativeGoldBatchRectangularData.testMessages ctx work) draw := by
        unfold NativeGoldBatchSelectedWord.selected
        rw [root]
        exact random
      obtain ⟨selected, fitting⟩ := NativeGoldBatchCandidateSeparation.accepted_draws_fit_candidate
        dummy ctx primitive before field (NativeGoldBatchRecoveredMatrix.random ctx work.state)
        (NativeGoldBatchRectangularData.testMessages ctx work) draw known enough randomChecks separated
      refine ⟨selected, fitting, ?_⟩
      intro query
      obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq enough
      have covers (pos) (member : pos ∈ subset) : ∃ i, draw i = pos := by
        obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (included member)
        exact ⟨i, eq⟩
      have dimensions := NativeGoldBlockCodeMeaning.constructor_dimensions tables message block blowup
        ctx.parameters.code constructed
      have spec := NativeGoldBlockCode.build_spec tables message block blowup ctx.parameters.code constructed
      let : NeZero ctx.parameters.code.messageBlocks.val := ⟨Nat.ne_of_gt dimensions.1⟩
      let : NeZero ctx.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
      let raw := NativeGoldBatchSelectedWord.selected dummy before field ctx
      let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
      let candidate := ResponseCoefficients.sourceCandidate domain
        (NativeGoldBatchCandidateSeparation.known dummy ctx before field) raw selected
      let group := NativeGoldBatchRectangularData.groupOf ctx work query
      refine (finishes query).trans (RectangularMatrixOpeningKernel.finish_eq_interpolated_on_columns
        domain (by simpa only [Fintype.card_fin] using dimensions.2.1.le) dimensions.2.2.1
        subset count raw candidate ?_ (NativeGoldBatchRectangularData.left ctx world work prepared group)
        (NativeGoldBatchRectangularData.right ctx world work prepared query)
        (NativeGoldBatchRectangularData.messages ctx work group) draw covers ?_)
      · intro pos member row
        obtain ⟨i, rfl⟩ := covers pos member
        exact fitting i row
      · unfold raw NativeGoldBatchSelectedWord.selected
        rw [root]
        intro lane
        exact groups (group, lane)
    · exact Or.inl (Nat.lt_of_not_ge enough)

/-- Identify the common word at the batch's first positive field read.
The split and parser witness are derived from the accepted calls. -/
theorem shared_first_field_word {BatchMemory SingleMemory : Type}
    (dummy : NativeRootMessage.Digest) (world : World)
    (batch : NativeGoldBatchPcsProgram.Context) (single : NativeGoldPcsExecution.Context)
    (parameters : batch.parameters = single.parameters) (root : batch.root = single.root)
    (batchWork : NativeGoldBatchPcsProgram.Prepared) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single)
    (batchScheduler : NativeGoldBatchPcsProgram.Scheduler BatchMemory)
    (singleScheduler : NativeGoldPcsProgram.Scheduler SingleMemory)
    (batchFuel singleFuel : ℕ) (batchMemory : BatchMemory) (singleMemory : SingleMemory)
    (history : List NativeTranscript.Observation)
    (batchAccept : NativeGoldBatchAnySourceRisk.Accepted world history batch batchScheduler batchFuel batchMemory batchWork)
    (singleAccept : SingleOpeningAvailability.Accepted world history single singleScheduler singleFuel singleMemory singleWork)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    (∃ (field : NativeGoldBatchFieldInputView.View) (before : List NativeTranscript.Observation)
      (offset : ℕ) (values : InputIndexedOracle.Input) (after : List NativeTranscript.Observation)
      (view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin),
      NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase batchWork).pending.input = some field ∧
      CausalStreamExposure.seen before (NativeGoldBatchRandomLaw.phase batchWork).pending.input = false ∧
      values ≠ [] ∧ history = before ++ .output (NativeGoldBatchRandomLaw.phase batchWork).pending.input offset values :: after ∧
      HEq (NativeGoldBatchSelectedWord.word dummy field.data.context batch.root batch
        (NativeGoldBatchSelectedSource.log dummy before field))
        (SingleOpeningRectangularChecks.source single world singleWork view.prepared
          (SingleOpeningRectangularChecks.Frozen dummy view.context singleWork view.log))) ∨
    NativeRootFamilyLifetime.Bad dummy history := by
  obtain ⟨field, before, offset, values, after, parsed, unseen, positive, split⟩ :=
    batch_first_field_read dummy world batch batchWork batchScheduler batchFuel batchMemory history batchAccept
  subst history
  rcases shared_accepted_word dummy world batch single parameters root batchWork singleWork origin
      batchScheduler singleScheduler batchFuel singleFuel batchMemory singleMemory before after field
      parsed offset values positive batchAccept singleAccept truthful safe with ⟨view, common⟩ | bad
  · exact Or.inl ⟨field, before, offset, values, after, view, parsed, unseen, positive, rfl, common⟩
  · exact Or.inr bad

/-- The outcome of the actual paired checks on one common raw word. -/
def CheckedWordAlternative
    (dummy : NativeRootMessage.Digest) (world : World)
    (single : NativeGoldPcsExecution.Context) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single) (history : List NativeTranscript.Observation)
    (view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin)
    (batch : NativeGoldBatchPcsProgram.Context) (batchWork : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram { batch with parameters := single.parameters })
      world).run.1 = .prepared batchWork)
    (draw : Fin single.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize single.parameters.code)) : Prop :=
    let early := { batch with parameters := single.parameters }
    let p := single.parameters
    let domain := NTTButterfly.domain (NativeGoldBlockCode.logSize p.code)
      (NativeFieldRepresentation.goldValue p.code.domainRoot) origin.primitive
    let raw := SingleOpeningRectangularChecks.source single world singleWork view.prepared
      (SingleOpeningRectangularChecks.Frozen dummy view.context singleWork view.log)
    let spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block
      origin.request.blowup p.code origin.constructed
    letI : NeZero p.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
    let C := BlockCode.code domain p.code.messageBlocks.val p.code.blockWidth.val
    let firstWeight := Sum.elim (NativeGoldBatchRecoveredMatrix.random early batchWork.state)
      (RectangularBatchOpeningKernel.weights (NativeGoldBatchRectangularData.left early world batchWork prepared))
    let firstMessages := Sum.elim (NativeGoldBatchRectangularData.testMessages early batchWork)
      (fun test : NativeGoldBatchRectangularData.Group early batchWork × Fin p.width.val =>
        NativeGoldBatchRectangularData.messages early batchWork test.1 test.2)
    let secondWeight := Sum.elim (SingleOpeningRectangularData.Weights single world singleWork view.prepared singleWork.random)
      (RectangularMatrixResponse.weights (SingleOpeningRectangularData.left single world singleWork view.prepared))
    let secondMessages := Sum.elim (SingleOpeningRectangularData.messages single single.opening.test.val)
      (SingleOpeningRectangularData.messages single single.opening.evaluation.val)
    let first := fun test => (⟨BlockEncoder.encode domain (RowLayout.padded (firstMessages test)),
      BlockEncoder.encode_mem_code domain _⟩ : C)
    let second := fun test => (⟨BlockEncoder.encode domain (RowLayout.padded (secondMessages test)),
      BlockEncoder.encode_mem_code domain _⟩ : C)
    let bad₁ := AdaptiveTwoOpeningColumns.disagreementColumns C (fun r j => raw j r) firstWeight first
    let bad₂ := AdaptiveTwoOpeningColumns.disagreementColumns C (fun r j => raw j r) secondWeight second
    (∀ i, draw i ∉ bad₁) ∧ (∀ i, view.draw i ∉ bad₂) ∧
    ((∃ candidate : SingleOpeningRectangularData.Row single → C,
      (∀ i, (∑ r, firstWeight i r • candidate r) = first i) ∧
      (∀ i, (∑ r, secondWeight i r • candidate r) = second i) ∧
      (∀ query : NativeGoldBatchRectangularData.Query batchWork,
        NativeGoldBatchRectangularData.claimed early batchWork query =
          matrixEvaluation (NativeGoldBatchRectangularData.left early world batchWork prepared
            (NativeGoldBatchRectangularData.groupOf early batchWork query))
            (NativeGoldBatchRectangularData.right early world batchWork prepared query)
            (RectangularMatrixResponse.extractTable domain origin.capacity (fun pos row => (candidate row).val pos))) ∧
      SingleOpeningRectangularData.claimed single =
        matrixEvaluation (SingleOpeningRectangularData.left single world singleWork view.prepared)
          (SingleOpeningRectangularData.right single world singleWork view.prepared)
          (RectangularMatrixResponse.extractTable domain origin.capacity (fun pos row => (candidate row).val pos))) ∨
      Code.minDist (C : Set (Fin (2 ^ NativeGoldBlockCode.logSize p.code) →
        Fin p.code.blockWidth.val → NativeFields.Goldilocks)) ≤ (bad₁ ∪ bad₂).card)

/-- Realize the joint code alternative on the actual checked response
families once they are expressed on the extraction word. -/
theorem checked_word_alternative
    (dummy : NativeRootMessage.Digest) (world : World)
    (single : NativeGoldPcsExecution.Context) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single) (history : List NativeTranscript.Observation)
    (view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin)
    (batch : NativeGoldBatchPcsProgram.Context) (batchWork : NativeGoldBatchPcsProgram.Prepared) :
    let early := { batch with parameters := single.parameters }
    let p := single.parameters
    let domain := NTTButterfly.domain (NativeGoldBlockCode.logSize p.code)
      (NativeFieldRepresentation.goldValue p.code.domainRoot) origin.primitive
    let raw := SingleOpeningRectangularChecks.source single world singleWork view.prepared
      (SingleOpeningRectangularChecks.Frozen dummy view.context singleWork view.log)
    ∀ (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram early) world).run.1 = .prepared batchWork)
      (draw : Fin p.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize p.code)),
      RectangularMatrixOpeningKernel.Checks (m := p.code.messageBlocks.val) domain raw
        (NativeGoldBatchRecoveredMatrix.random early batchWork.state)
        (NativeGoldBatchRectangularData.testMessages early batchWork) draw →
      (∀ test : NativeGoldBatchRectangularData.Group early batchWork × Fin p.width.val,
        ColumnOpening.Agrees (StructuredOpening.combine
          (RectangularBatchOpeningKernel.weights (NativeGoldBatchRectangularData.left early world batchWork prepared) test) raw)
          (BlockEncoder.encode domain (RowLayout.padded (m := p.code.messageBlocks.val) (b := p.code.blockWidth.val)
            (NativeGoldBatchRectangularData.messages early batchWork test.1 test.2))) draw) →
      (∀ query : NativeGoldBatchRectangularData.Query batchWork,
        NativeGoldBatchRectangularData.claimed early batchWork query =
          RectangularBatchOpeningKernel.finishMessage (NativeGoldBatchRectangularData.groupOf early batchWork)
            (NativeGoldBatchRectangularData.right early world batchWork prepared)
            (NativeGoldBatchRectangularData.messages early batchWork) query) →
      CheckedWordAlternative dummy world single singleWork origin history view batch batchWork prepared draw := by
  dsimp only [CheckedWordAlternative]
  intro prepared draw random groups finishes
  let spec := NativeGoldBlockCode.build_spec origin.tables origin.request.message origin.request.block
    origin.request.blowup single.parameters.code origin.constructed
  let : NeZero single.parameters.code.blockWidth.val := ⟨by rw [spec.blockEq]; exact spec.dimensions.2.1⟩
  refine ⟨NativeGoldBatchSelectedChecks.avoids_disagreements _ world batchWork prepared origin.primitive _ draw random groups,
    view.avoids_disagreements, ?_⟩
  refine (AdaptiveTwoOpeningColumns.paired_source_or_distance _ _ _ _ _ _).imp ?_ id
  rintro ⟨candidate, first, second⟩
  refine ⟨candidate, first, second, ?_, ?_⟩
  · let domain := NTTButterfly.domain (NativeGoldBlockCode.logSize single.parameters.code)
      (NativeFieldRepresentation.goldValue single.parameters.code.domainRoot) origin.primitive
    have dimensions := NativeGoldBlockCodeMeaning.constructor_dimensions origin.tables origin.request.message
      origin.request.block origin.request.blowup single.parameters.code origin.constructed
    let : NeZero single.parameters.code.messageBlocks.val := ⟨Nat.ne_of_gt dimensions.1⟩
    have enough : single.parameters.code.messageBlocks.val ≤
        Fintype.card (Fin (2 ^ NativeGoldBlockCode.logSize single.parameters.code)) := by
      simpa only [Fintype.card_fin] using Nat.le_of_lt dimensions.2.1
    let early := { batch with parameters := single.parameters }
    let left := NativeGoldBatchRectangularData.left early world batchWork prepared
    let right := NativeGoldBatchRectangularData.right early world batchWork prepared
    let group := NativeGoldBatchRectangularData.groupOf early batchWork
    let messages := NativeGoldBatchRectangularData.messages early batchWork
    have realizes (test : NativeGoldBatchRectangularData.Group early batchWork × Fin single.parameters.width.val) :
        StructuredOpening.combine (RectangularBatchOpeningKernel.weights left test)
            (fun pos row => (candidate row).val pos) =
          BlockEncoder.encode domain (RowLayout.padded (m := single.parameters.code.messageBlocks.val)
            (b := single.parameters.code.blockWidth.val) (messages test.1 test.2)) := by
      funext pos
      simpa only [left, messages, domain, Submodule.coe_sum, Submodule.coe_smul, StructuredOpening.combine,
        Sum.elim_inr, Finset.sum_apply, Pi.smul_apply] using
        congrArg (fun row => row.val pos) (first (Sum.inr test))
    intro query
    calc
      _ = RectangularBatchOpeningKernel.finishMessage group right messages query := finishes query
      _ = RectangularBatchOpeningKernel.finishEncoded domain origin.capacity group right
          (fun test => BlockEncoder.encode domain (RowLayout.padded (messages test.1 test.2))) query :=
        (congrFun (RectangularBatchOpeningKernel.finishEncoded_padded domain enough origin.capacity
          group right messages) query).symm
      _ = _ := by
        rw [← funext realizes]
        exact congrFun (RectangularBatchOpeningKernel.finish_structured domain enough origin.capacity
          group left right (fun pos row => (candidate row).val pos) (fun row => (candidate row).property)) query
  · apply view.claim_eq_coded _ (fun row => (candidate row).property)
    intro lane
    funext pos
    simpa only [Submodule.coe_sum, Submodule.coe_smul, StructuredOpening.combine,
      RectangularMatrixOpeningKernel.encodeMessages, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply] using
      congrArg (fun row => row.val pos) (second (Sum.inr lane))



/-- Transport the original batch checks using the full parameter equality
and shared authenticated word. The ordered draw is preserved by transport. -/
theorem checked_word_alternative_of_pair
    (dummy : NativeRootMessage.Digest) (world : World)
    (single : NativeGoldPcsExecution.Context) (singleWork : NativeGoldPcsWorkers.Prepared)
    (origin : CacheBackedSingleOpening.Origin single) (history : List NativeTranscript.Observation)
    (view : SingleOpeningRectangularAcceptance.View dummy single world singleWork history origin)
    (batch : NativeGoldBatchPcsProgram.Context) (batchWork : NativeGoldBatchPcsProgram.Prepared)
    (parameters : batch.parameters = single.parameters)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue batch.parameters.code.domainRoot)
      (2 ^ (NativeGoldBlockCode.logSize batch.parameters.code + 1)))
    (raw : Fin (2 ^ NativeGoldBlockCode.logSize batch.parameters.code) →
      NativeGoldBatchRectangularWeights.Row batch →
      Fin batch.parameters.code.blockWidth.val → NativeFields.Goldilocks)
    (shared : HEq raw (SingleOpeningRectangularChecks.source single world singleWork view.prepared
      (SingleOpeningRectangularChecks.Frozen dummy view.context singleWork view.log)))
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram batch) world).run.1 = .prepared batchWork)
    (draw : Fin batch.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize batch.parameters.code))
    (random : RectangularMatrixOpeningKernel.Checks (m := batch.parameters.code.messageBlocks.val)
      (NativeGoldBatchResponseMeaning.Domain batch primitive) raw
      (NativeGoldBatchRecoveredMatrix.random batch batchWork.state)
      (NativeGoldBatchRectangularData.testMessages batch batchWork) draw)
    (groups : ∀ test : NativeGoldBatchRectangularData.Group batch batchWork × Fin batch.parameters.width.val,
      ColumnOpening.Agrees (StructuredOpening.combine
        (RectangularBatchOpeningKernel.weights (NativeGoldBatchRectangularData.left batch world batchWork prepared) test) raw)
        (BlockEncoder.encode (NativeGoldBatchResponseMeaning.Domain batch primitive)
          (RowLayout.padded (m := batch.parameters.code.messageBlocks.val) (b := batch.parameters.code.blockWidth.val)
            (NativeGoldBatchRectangularData.messages batch batchWork test.1 test.2))) draw)
    (finishes : (∀ query : NativeGoldBatchRectangularData.Query batchWork,
        NativeGoldBatchRectangularData.claimed batch batchWork query =
          RectangularBatchOpeningKernel.finishMessage (NativeGoldBatchRectangularData.groupOf batch batchWork)
            (NativeGoldBatchRectangularData.right batch world batchWork prepared)
            (NativeGoldBatchRectangularData.messages batch batchWork) query)) :
    ∃ (latePrepared : (run (NativeGoldBatchPcsProgram.prepareProgram { batch with parameters := single.parameters })
        world).run.1 = .prepared batchWork)
      (lateDraw : Fin single.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize single.parameters.code)),
      HEq draw lateDraw ∧ CheckedWordAlternative dummy world single singleWork origin history view batch batchWork
        latePrepared lateDraw := by
  cases batch
  cases single
  simp only at parameters
  subst_vars
  exact ⟨prepared, draw, HEq.rfl,
    checked_word_alternative dummy world _ singleWork origin history view _ batchWork prepared draw random groups finishes⟩

/-- A completed key switch exposes its paired source in one truthful
enclosing history, with a single inherited authentication exception. -/
theorem initialized_first_field_word {Memory : Type}
    (dummy : NativeRootMessage.Digest) (ctx : NativeGoldKeySwitchProgram.Context)
    [NeZero ctx.front.input.key.config.n.val]
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work (.done progress)))
    (frontFramed : NativeTranscriptFraming.Framed ctx.front.parent)
    (bits : ctx.front.input.key.config.bits.val ≤ 20)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (constructed : NativeGoldPcsExecution.Context)
    (origin : CacheBackedSingleOpening.Origin constructed)
    (code : constructed.parameters.code = work.terminal.source.parameters.code)
    (history : List NativeTranscript.Observation)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist history)
    (truthful : ObservationReplay.Agrees world history) :
    NativeRootFamilyLifetime.Bad dummy history ∨
    ∃ (coefficient : NativeGoldNttRelationOpenings.Receipt Memory)
      (extraction : NativeGoldRelationOpenings.Receipt Memory),
      coefficient.call.source = extraction.call.source ∧
      extraction.call.source = work.terminal.source ∧
      let early := coefficient.call.context ctx.front.tables ctx.front.fieldFuel coefficient.before
      let late := extraction.call.context ctx.front.tables ctx.front.fieldFuel extraction.before
      NativeGoldBatchAnySourceRisk.Accepted world history early batch ctx.front.workerFuel coefficient.memory coefficient.work ∧
      SingleOpeningAvailability.Accepted world history late single ctx.front.workerFuel extraction.memory extraction.work ∧
      ∃ (field : NativeGoldBatchFieldInputView.View) (before : List NativeTranscript.Observation)
        (offset : ℕ) (values : InputIndexedOracle.Input) (after : List NativeTranscript.Observation)
        (lateOrigin : CacheBackedSingleOpening.Origin late)
        (view : SingleOpeningRectangularAcceptance.View dummy late world extraction.work history lateOrigin),
        NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase coefficient.work).pending.input = some field ∧
        CausalStreamExposure.seen before (NativeGoldBatchRandomLaw.phase coefficient.work).pending.input = false ∧
        values ≠ [] ∧ history = before ++ .output (NativeGoldBatchRandomLaw.phase coefficient.work).pending.input offset values :: after ∧
        HEq (NativeGoldBatchSelectedWord.word dummy field.data.context early.root early
          (NativeGoldBatchSelectedSource.log dummy before field))
          (SingleOpeningRectangularChecks.source late world extraction.work view.prepared
            (SingleOpeningRectangularChecks.Frozen dummy view.context extraction.work view.log)) ∧
        ∃ (batchOrigin : CacheBackedSingleOpening.Origin constructed)
          (earlyCode : constructed.parameters.code = early.parameters.code)
          (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram early) world).run.1 = .prepared coefficient.work)
          (draw : Fin early.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize early.parameters.code)),
          let primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue early.parameters.code.domainRoot)
              (2 ^ (NativeGoldBlockCode.logSize early.parameters.code + 1)) := earlyCode ▸ batchOrigin.primitive
          let domain := NativeGoldBatchResponseMeaning.Domain early primitive
          let raw := NativeGoldBatchSelectedWord.word dummy field.data.context early.root early
            (NativeGoldBatchSelectedSource.log dummy before field)
          NativeGoldPcsDraws.typed (NativeGoldBlockCode.logSize early.parameters.code) early.parameters.queries.val
            coefficient.work.sample.draws = some draw ∧
          RectangularMatrixOpeningKernel.Checks (m := early.parameters.code.messageBlocks.val)
            domain raw (NativeGoldBatchRecoveredMatrix.random early coefficient.work.state)
            (NativeGoldBatchRectangularData.testMessages early coefficient.work) draw ∧
          (∀ test : NativeGoldBatchRectangularData.Group early coefficient.work × Fin early.parameters.width.val,
            ColumnOpening.Agrees (StructuredOpening.combine
              (RectangularBatchOpeningKernel.weights (NativeGoldBatchRectangularData.left early world coefficient.work prepared) test) raw)
              (BlockEncoder.encode domain (RowLayout.padded (m := early.parameters.code.messageBlocks.val)
                (b := early.parameters.code.blockWidth.val)
                (NativeGoldBatchRectangularData.messages early coefficient.work test.1 test.2))) draw) ∧
          ∃ (latePrepared : (run (NativeGoldBatchPcsProgram.prepareProgram { early with parameters := late.parameters })
              world).run.1 = .prepared coefficient.work)
            (lateDraw : Fin late.parameters.queries.val → Fin (2 ^ NativeGoldBlockCode.logSize late.parameters.code)),
            HEq draw lateDraw ∧ CheckedWordAlternative dummy world late extraction.work lateOrigin history view early
              coefficient.work latePrepared lateDraw ∧
            ∀ (table : Fin (2 ^ late.parameters.leftVariables.val) → Fin late.parameters.code.messageLength.val →
                Fin late.parameters.width.val → NativeFields.Goldilocks),
              SingleOpeningRectangularData.claimed late =
                matrixEvaluation (SingleOpeningRectangularData.left late world extraction.work view.prepared)
                  (SingleOpeningRectangularData.right late world extraction.work view.prepared) table →
              ∀ (shape : ctx.front.input.key.config.lwe.val ≤ ctx.front.input.key.config.n.val),
                2 ≤ ctx.front.input.key.config.n.val →
                ∀ (radix levels : ℕ)
                  (key : NativeKeySwitch.Key NativeFields.goldilocksModulus ctx.front.input.key.config.n.val levels),
                  letI : NeZero (NativeGoldKeySwitchProgram.extractionContext ctx reached).input.key.config.n.val :=
                    (inferInstance : NeZero ctx.front.input.key.config.n.val)
                  NativeGoldExtractionCandidateCipher.TableCoverage (NativeGoldKeySwitchProgram.extractionContext ctx reached)
                    world work shape (NativeGoldSingleSourceMeaning.View.tableCube view table) radix key := by
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inl bad
  have safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy history) := by
    intro different
    apply bad
    have decisions : pairDigestDecisions =
        (fun left right : NativeRootMessage.Digest => Fintype.decidablePiFintype left right) := Subsingleton.elim _ _
    rw [decisions] at different
    exact NativeRootFamilyAudit.disagreement_implies_bad dummy world history truthful different
  obtain ⟨coefficient, extraction, shared, terminal, exQuery, exValue, earlyAccept, lateAccept⟩ :=
    framed_pair ctx single batch memory world reached work progress computed frontFramed bits accumulator output small history observed
  let early := coefficient.call.context ctx.front.tables ctx.front.fieldFuel coefficient.before
  let late := extraction.call.context ctx.front.tables ctx.front.fieldFuel extraction.before
  let lateOrigin : CacheBackedSingleOpening.Origin late :=
    ⟨origin.request, origin.config, origin.reachable, origin.result, origin.finished,
      origin.retained.trans (code.trans (congrArg (fun source => source.parameters.code) terminal.symm))⟩
  have common := shared_first_field_word dummy world early late
    (congrArg NativeSharedLookupParent.Oracle.parameters shared)
    (congrArg NativeSharedLookupParent.Oracle.root shared)
    coefficient.work extraction.work lateOrigin batch single ctx.front.workerFuel ctx.front.workerFuel
    coefficient.memory extraction.memory history earlyAccept lateAccept truthful safe
  rcases common with ⟨field, before, offset, values, after, view, parsed, unseen, positive, split, word⟩ | bad
  · have earlyCode : constructed.parameters.code = early.parameters.code :=
      code.trans (congrArg (fun source => source.parameters.code) (shared.trans terminal).symm)
    have built : NativeGoldBlockCode.build origin.tables origin.request.message origin.request.block
        origin.request.blowup = .ok early.parameters.code := by rw [← earlyCode]; exact origin.constructed
    have batchChecks := NativeGoldBatchSelectedChecks.accepted_checks dummy early world coefficient.work
      origin.tables origin.request.message origin.request.block origin.request.blowup built (earlyCode ▸ origin.primitive)
      batch ctx.front.workerFuel coefficient.memory before after field parsed offset values positive
      (split ▸ earlyAccept) (split ▸ truthful) (split ▸ safe)
    obtain ⟨prepared, draw, typed, _, random, groups, finishes⟩ := batchChecks
    have joint := checked_word_alternative_of_pair dummy world late extraction.work lateOrigin history view
      early coefficient.work (congrArg NativeSharedLookupParent.Oracle.parameters shared)
      (earlyCode ▸ origin.primitive) _ word prepared draw random groups finishes
    obtain ⟨latePrepared, lateDraw, sameDraw, alternative⟩ := joint
    refine Or.inr ⟨coefficient, extraction, shared, terminal, earlyAccept, lateAccept,
      field, before, offset, values, after, lateOrigin, view, parsed, unseen, positive, split, word,
      origin, earlyCode, prepared, draw, typed, random, groups, latePrepared, lateDraw, sameDraw, alternative, ?_⟩
    intro table agrees shape large radix levels key
    let native := NativeGoldKeySwitchProgram.extractionContext ctx reached
    let : NeZero native.input.key.config.n.val := (inferInstance : NeZero ctx.front.input.key.config.n.val)
    have execution := (NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ computed).extraction
    have original := NativeGoldKeySwitchExtraction.program_origin native single reached.completed.batches.memory
      world work (.done progress) execution
    have preparedTerminal := NativeGoldKeySwitchExtraction.prepare_spec native work.tables work.claim work.terminal original.terminal
    have width : late.parameters.width.val = (native.input.parameters 0).width.val :=
      (congrArg (fun source => source.parameters.width.val) terminal).trans
        (congrArg (fun p => p.width.val) preparedTerminal.2.2.2.2.1)
    have models : late.query.models = work.claim.query :=
      (congrArg NativeGoldPcsWire.Query.models exQuery).trans preparedTerminal.2.2.2.1
    exact NativeGoldExtractionCandidateCipher.table_coverage native single reached.completed.batches.memory
      world work progress execution shape large late extraction.work dummy history lateOrigin view width models exValue table agrees radix key
  · exact Or.inl bad


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputPair
