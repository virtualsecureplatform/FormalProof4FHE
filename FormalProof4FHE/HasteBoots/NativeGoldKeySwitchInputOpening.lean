module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputNearDecoder
@[expose] public section

/-! The known-input opening is the original receipt of the successful native
input stage. The decoder uses the bound context and root associated with it. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputOpening
open NativeGoldKeySwitchInput (Context Work)
open NativeGoldRelationOpenings (Receipt Progress Result)
open InputIndexedOracle (World)
open OracleProgram (Program run)
open NativeGoldSingleCandidateSeparation (knownAt)
open NativeGoldKeySwitchInputNearDecoder (Subset subsetDecoder subsetWord)
open NativeRootMessage (Digest)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

def openingContext {Memory : Type} (ctx : Context) (receipt : Receipt Memory) :=
  receipt.call.context ctx.tables ctx.fieldFuel receipt.before

theorem bound_context (ctx : Context) (world : World) (work : Work)
    (computed : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some work.bound) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) world).run.1 =
      some work.bound.context := by
  simp only [NativeGoldKeySwitchInput.binding, OracleProgram.run_bind, ObservationReplay.run_bind] at computed
  cases hashed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) world).run.1 with
  | none => simp only [hashed, run, CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some context =>
    simp only [hashed, run, CanonicalTranscriptSampler.run_pure] at computed
    obtain ⟨_, _, bound⟩ := Option.map_eq_some_iff.mp computed
    exact congrArg (fun value : NativeGoldKeySwitchInput.Bound => some value.context) bound

/-- The exact PCS work and its observations are obtained from receipt zero
in the original enclosing program. -/
theorem original_receipt {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2) :
    ∃ receipt : Receipt Memory,
      receipt ∈ progress.receipts ∧ receipt.call.index = 0 ∧
      receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩ ∧
      receipt.call.query = work.query ∧
      NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (openingContext ctx receipt) single ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run program world).run.2 := by
  obtain ⟨receipt, member, index, source, query, evaluated, checked⟩ :=
    NativeGoldKeySwitchInput.known_input_receipt ctx single memory world work progress computed
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchInput.items ctx work) ⟨work.sampled.parent, memory, []⟩ world
  have included := ((trace.receipts progress origin.2.2.2 receipt member).resolve_left List.not_mem_nil).2
  have openings : (run (NativeGoldKeySwitchInput.openings ctx work single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2 := by
    simp only [NativeGoldKeySwitchInput.program, OracleProgram.run_bind, ObservationReplay.run_bind, origin.1,
      origin.2.1, NativeGoldKeySwitchInput.afterSampling, origin.2.2.1, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  exact ⟨receipt, member, index, source, query, evaluated, checked, included.trans (openings.trans observed)⟩

/-- Receipt zero starts at the unchanged end of the original compression
transcript, with the original PCS scheduling memory. -/
theorem receipt_parent {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.openings ctx work single memory) world).run.1 = .done progress)
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
    receipt.before = work.sampled.parent ∧ receipt.memory = memory ∧ receipt.after = progress.parent := by
  let initial : Progress Memory := ⟨work.sampled.parent, memory, []⟩
  let call : NativeGoldRelationOpenings.Call :=
    ⟨0, ⟨ctx.input.parameters 3, ctx.input.proof.input⟩, work.query, work.value, ctx.input.proof.inputOpening⟩
  let outcome := (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel initial.parent)
    single ctx.workerFuel initial.memory) world).run.1
  have done := computed
  simp only [NativeGoldKeySwitchInput.openings, NativeGoldKeySwitchInput.items,
    NativeGoldRelationOpenings.loop, OracleProgram.run_bind, ObservationReplay.run_bind] at done
  change (run (match NativeGoldRelationOpenings.advance initial call outcome with
    | none => Program.pure (Result.stopped initial call outcome)
    | some after => Program.pure (Result.done after)) world).run.1 = Result.done progress at done
  cases advanced : NativeGoldRelationOpenings.advance initial call outcome with
  | none =>
    rw [advanced] at done
    cases done
  | some after =>
    rw [advanced] at done
    have updated : after = progress := NativeGoldRelationOpenings.Result.done.inj done
    obtain ⟨_, _, _, _, _, state⟩ := NativeGoldRelationOpenings.advance_spec initial call outcome after advanced
    rw [←updated, state] at member
    have same := List.mem_singleton.mp member
    rw [same]
    refine ⟨rfl, rfl, ?_⟩
    rw [←updated, state]

/-- Actual execution proves framing of the original receipt before recovering
its rectangular view. The only alternate outcome is the shared hash event. -/
theorem original_view_or_bad {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : Progress Memory) (dummy : Digest)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (small : (ctx.input.parameters 3).width.val ≤ 4 ∧ (ctx.input.parameters 3).numVariables.val ≤ 21)
    (originAt : ∀ receipt : Receipt Memory, receipt ∈ progress.receipts → CacheBackedSingleOpening.Origin (openingContext ctx receipt)) :
    (∃ (receipt : Receipt Memory) (member : receipt ∈ progress.receipts),
      receipt.call.index = 0 ∧ receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩ ∧
      receipt.call.query = work.query ∧
      NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val ∧
      SingleOpeningAvailability.Accepted world (run program world).run.2 (openingContext ctx receipt)
        single ctx.workerFuel receipt.memory receipt.work ∧
      Nonempty (SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work
        (run program world).run.2 (originAt receipt member))) ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  obtain ⟨receipt, member, index, source, query, evaluated, checked, included⟩ :=
    original_receipt program ctx single memory world work progress computed observed
  let pcs := openingContext ctx receipt
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have bound := NativeGoldKeySwitchInputFrames.binding ctx world work.bound origin.1 size
  have sampled := NativeGoldKeySwitchInputFrames.compression (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world work.sampled origin.2.1
  have parent := (receipt_parent ctx single memory world work progress origin.2.2.2 receipt member).1
  have framedPcs : NativeTranscriptFraming.Framed pcs.transcript := by
    change NativeTranscriptFraming.Framed receipt.before
    rw [parent]
    exact NativeTranscriptFraming.of_extension framed (bound.trans sampled)
  have prepared := (NativeGoldPcsProgram.completed_origin pcs single ctx.workerFuel receipt.memory
    world receipt.work receipt.completion checked.1).prepared
  have params : pcs.parameters = ctx.input.parameters 3 := congrArg (fun key => key.parameters) source
  have domain := NativeGoldPcsCheckedFrames.prepared_domain pcs world receipt.work prepared
    (by rw [params]; exact small.1) (by rw [params]; exact small.2)
  obtain ⟨frames, bytes, valid⟩ := framedPcs
  have accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 pcs
      single ctx.workerFuel receipt.memory receipt.work :=
    ⟨⟨frames, bytes, valid, domain.1⟩, receipt.completion, receipt.after, checked.1, checked.2, included⟩
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy pcs world receipt.work
    (originAt receipt member) (run program world).run.2 single ctx.workerFuel receipt.memory accepted
    ((OracleProgram.run_replay program).truthful world) with view | bad
  · exact Or.inl ⟨receipt, member, index, source, query, evaluated, accepted, view⟩
  · exact Or.inr bad

/-- Source labels in the original input binding and the actual accepted PCS
view select the same frozen log, independently of the sampled query. -/
theorem view_source {Memory : Type} (ctx : Context) (world : World) (work : Work) (receipt : Receipt Memory)
    (binding : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some work.bound)
    (source : receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩)
    (history : List NativeTranscript.Observation) (dummy : Digest)
    (origin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (view : SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work history origin) :
    view.context = work.bound.context ∧
      (openingContext ctx receipt).root = ctx.input.proof.input ∧
      SourceHistoryOwnerLog.selected history work.bound.context ctx.input.proof.input = view.log := by
  have hashed := view.hashed
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row receipt.call.source.parameters) world).run.1 =
    some view.context at hashed
  rw [source] at hashed
  have equal := Option.some.inj (hashed.symm.trans (bound_context ctx world work binding))
  have root : (openingContext ctx receipt).root = ctx.input.proof.input :=
    congrArg (fun key => key.root) source
  have workRoot := (NativeGoldPcsOpeningChecks.prepared_parameters (openingContext ctx receipt).tables
    (openingContext ctx receipt).parameters (openingContext ctx receipt).transcript (openingContext ctx receipt).root
    (openingContext ctx receipt).query (openingContext ctx receipt).claimed (openingContext ctx receipt).opening
    (openingContext ctx receipt).fieldFuel world receipt.work view.prepared).2.2
  have selected := SourceHistoryOwnerLog.of_snapshot dummy history view.context receipt.work.root 0 view.log (view.snapshots 0)
  rw [equal, workRoot, root] at selected
  exact ⟨equal, root, selected⟩

/-- Receipt zero evaluates a subset decoder at the matrices originally
sampled by the known-input stage, using the bound context and root. -/
theorem receipt_subset_fold {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : Progress Memory) (receipt : Receipt Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (receiptSource : receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩)
    (receiptQuery : receipt.call.query = work.query)
    (history : List NativeTranscript.Observation) (dummy : Digest)
    (origin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (view : SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work history origin)
    (accepted : SingleOpeningAvailability.Accepted world history (openingContext ctx receipt) single ctx.workerFuel
      receipt.memory receipt.work)
    (truthful : ObservationReplay.Agrees world history)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy history)) :
    let pcs := openingContext ctx receipt
    let width := pcs.parameters.width.val
    let arity := pcs.parameters.numVariables.val
    let back := arity - pcs.parameters.leftVariables.val
    let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
    (pcs.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card) →
    (¬ NativeGoldSingleCandidateSeparation.matrixBad pcs origin.primitive
      (knownAt dummy view.context pcs.root pcs.parameters.code view.log)
      (SingleOpeningRectangularChecks.source pcs world receipt.work view.prepared
        (SingleOpeningRectangularChecks.Frozen dummy view.context receipt.work view.log))
      (SingleOpeningRectangularData.Weights pcs world receipt.work view.prepared receipt.work.random)) →
    ∃ (actual : ExtensionQuery.Broadcast NativeFields.Goldilocks width arity) (index : Subset pcs.parameters),
      actual.query.toList = work.sampled.pairs.map (NativeGoldPackedMeaning.pairValue width) ∧
      (∀ i row, subsetWord pcs.parameters origin.primitive dummy work.bound.context ctx.input.proof.input view.log index (view.draw i) row =
        GoldCommonSourceTable.word pcs.parameters dummy work.bound.context ctx.input.proof.input view.log (view.draw i) row) ∧
      receipt.call.value.val.map NativeFieldRepresentation.goldValue =
        List.ofFn (actual.query.fold (NativeGoldKeySwitchInputCandidate.source
          (subsetDecoder pcs.parameters origin.primitive origin.capacity dummy arity back geom.2 geom.1 index)
          work.bound.context ctx.input.proof.input history)) := by
  dsimp only
  intro enough separated
  let pcs := openingContext ctx receipt
  have executed := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  obtain ⟨context, root, _⟩ := view_source ctx world work receipt executed.1 receiptSource history dummy origin view
  obtain ⟨actual, read⟩ := QueryNativeInterpretationComplete.prepared pcs world receipt.work view.prepared
  have geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
  obtain ⟨index, fits, claim⟩ := NativeGoldKeySwitchInputNearDecoder.view_matches_subset view single ctx.workerFuel receipt.memory
    accepted truthful safe _ _ geom.2 geom.1 actual read enough separated
  have matrices := QueryRectangularNativeMeaning.interpreted_list pcs.parameters.width.val pcs.parameters.numVariables.val _ actual read
  change actual.query.toList = receipt.call.query.models.map (NativeGoldPackedMeaning.pairValue pcs.parameters.width.val) at matrices
  rw [receiptQuery, (NativeGoldKeySwitchInput.prepare_spec ctx work.bound work.sampled work executed.2.2.1).2.2.1] at matrices
  refine ⟨actual, index, matrices, ?_, ?_⟩
  · rw [context, root] at fits
    exact fits
  · rw [context, root] at claim
    exact claim


/-- An accepted receipt with enough sampled columns and separated weights
supplies a subset decoder equal to the public table, or an original
compression erasure for that very decoder. -/
theorem receipt_subset_reference_or_erasure {A Memory : Type} (program : Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : Progress Memory) (receipt : Receipt Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (constructed : NativeGoldKeySwitchTables.input ctx.input = some ctx.table)
    (positive : (ctx.input.parameters 3).width.val ≠ 0)
    (receiptSource : receipt.call.source = ⟨ctx.input.parameters 3, ctx.input.proof.input⟩)
    (receiptQuery : receipt.call.query = work.query)
    (evaluated : NativeGoldPackedFold.evaluate ctx.table work.sampled.pairs = some receipt.call.value.val)
    (dummy : Digest) (origin : CacheBackedSingleOpening.Origin (openingContext ctx receipt))
    (view : SingleOpeningRectangularAcceptance.View dummy (openingContext ctx receipt) world receipt.work (run program world).run.2 origin)
    (accepted : SingleOpeningAvailability.Accepted world (run program world).run.2 (openingContext ctx receipt)
      single ctx.workerFuel receipt.memory receipt.work)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (coverage : ¬ ProgramReceiptCoverage.Bad program world)
    (collision : ¬ ProgramReceiptCollision.Bad program world) :
    let pcs := openingContext ctx receipt
    let width := pcs.parameters.width
    let arity := pcs.parameters.numVariables.val
    let back := arity - pcs.parameters.leftVariables.val
    let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
    (pcs.parameters.code.messageBlocks.val ≤ (Finset.univ.image view.draw).card) →
    (¬ NativeGoldSingleCandidateSeparation.matrixBad pcs origin.primitive
      (knownAt dummy view.context pcs.root pcs.parameters.code view.log)
      (SingleOpeningRectangularChecks.source pcs world receipt.work view.prepared
        (SingleOpeningRectangularChecks.Frozen dummy view.context receipt.work view.log))
      (SingleOpeningRectangularData.Weights pcs world receipt.work view.prepared receipt.work.random)) →
    ∃ index : Subset pcs.parameters,
      (∀ i row, subsetWord pcs.parameters origin.primitive dummy work.bound.context ctx.input.proof.input view.log index (view.draw i) row =
        GoldCommonSourceTable.word pcs.parameters dummy work.bound.context ctx.input.proof.input view.log (view.draw i) row) ∧
      let decoder := subsetDecoder pcs.parameters origin.primitive origin.capacity dummy arity back geom.2 geom.1 index
      NativeGoldKeySwitchInputCandidate.difference decoder work.bound.context ctx.input.proof.input (run program world).run.2
        ctx.table.values = 0 ∨
      ∃ position, NativeGoldKeySwitchInputLifetime.Event (Memory := Memory) program width decoder dummy position world := by
  classical
  dsimp only
  intro enough separated
  let pcs := openingContext ctx receipt
  have params : pcs.parameters = ctx.input.parameters 3 := congrArg (fun key => key.parameters) receiptSource
  have widthEq := congrArg (fun value => value.width) params
  have shape := NativeGoldKeySwitchTables.input_spec ctx.input ctx.table constructed
  have table : ctx.table = ⟨pcs.parameters.numVariables.val, pcs.parameters.width.val, ctx.table.values⟩ := by
    rw [params, ←shape.2.2.1, ←shape.2.2.2.1]
  rw [table] at evaluated
  obtain ⟨actual, index, matrices, fits, claim⟩ := receipt_subset_fold ctx single memory world work progress receipt computed
    receiptSource receiptQuery (run program world).run.2 dummy origin view accepted
    ((OracleProgram.run_replay program).truthful world) safe enough separated
  obtain ⟨publicQuery, publicMatrices, publicClaim⟩ :=
    NativeGoldKeySwitchInputLifetime.reference_evaluation _ _ _ _ _ evaluated
  have queryEq := NativeGoldKeySwitchInputLifetime.query_eq_of_list actual.query publicQuery (matrices.trans publicMatrices.symm)
  rw [←queryEq] at publicClaim
  have agrees := List.ofFn_injective (claim.symm.trans publicClaim)
  refine ⟨index, fits, ?_⟩
  let geom := SingleOpeningExtractedTableMeaning.prepared_dimensions pcs world receipt.work view.prepared
  let decoder := subsetDecoder pcs.parameters origin.primitive origin.capacity dummy pcs.parameters.numVariables.val
    (pcs.parameters.numVariables.val - pcs.parameters.leftVariables.val) geom.2 geom.1 index
  by_cases difference : NativeGoldKeySwitchInputCandidate.difference decoder work.bound.context ctx.input.proof.input
      (run program world).run.2 ctx.table.values = 0
  · exact Or.inl difference
  · exact Or.inr (NativeGoldKeySwitchInputLifetime.witness_of_agreement_at_width program ctx single memory world work progress
      computed observed framed size pcs.parameters.width widthEq (by rw [widthEq]; exact positive)
      _ dummy actual.query matrices difference agrees coverage collision)


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputOpening
