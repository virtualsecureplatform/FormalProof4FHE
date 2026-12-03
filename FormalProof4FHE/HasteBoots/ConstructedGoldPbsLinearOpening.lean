module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductOpeningWork
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames
@[expose] public section

/-! The single-PCS openings of the linear check of the final key-switch radix
stage of the calibrated native Goldilocks PBS verifier. The linear sources are
the known input, the coefficient digit sources and the borrow sources, in this
order; each is opened by one single-PCS call at the common query of the linear
check, with the corresponding row of the linear proof as claimed value.

Claimed: every linear source of an accepted key-switch entry run uses the
final-coefficient parameter object (`source_parameters`); there are
`2*digits+2` openings (`count`); every opening is an accepted framed run in
any history containing the run (`accepted`) and has a source view in any
truthful such history unless the shared hash state of that history fails
(`opened_or_bad`); an opening whose claimed row is not the evaluation of its
view table (`Error`) is a `SingleOpeningLifetimeSoundness.Witness` (`witness`)
and the machine-history event `LinearCase` is included in
`OriginalHelperAnyProfile.Failure` of the target of
`ConstructedGoldPbsOpeningWork` (`linearCase_failure`); without `Error` the
claimed row is the native packed fold, at the common query, of the history
candidate table `ConstructedGoldPbsRadixSplit.source` of the opened root
(`claim`); with thirteen digits the opened roots are the input root, the
coefficient roots and the borrow roots of the proof (`roots`).

Not claimed: any probability bound (the caller composes `linearCase_failure`
with the bound of the common target); any statement about the linear identity
checked on the claimed rows; any statement about the comparison lookup. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearOpening
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsOpeningWork (target)
open ConstructedGoldPbsRadixSplit (source)
open ConstructedGoldPbsNttLinks (table_view)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ConstructedGoldClassicalExtractionOrigin (entry)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress Receipt)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeTranscriptFraming (Framed)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- The native linear context of the radix stage of the final key switch. -/
abbrev linear {Memory : Type} (reached : Reached Memory) : NativeGoldLinearProgram.Context :=
  NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations

/-- Every linear source of the accepted radix stage uses the final-coefficient
parameter object. -/
theorem source_parameters {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (value : Oracle Stored) (member : value ∈ reached.radix.assembly.linear.val) :
    value.parameters = (entry ctx).initialized.parameters := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have facts := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  rw [facts.2.2.1,facts.2.1] at member
  rcases List.mem_cons.mp member with same | member
  · rw [same]
    exact context.2.1
  · rcases List.mem_append.mp member with digit | borrow
    · rw [context.2.2.2.2.2.1] at digit
      have inside := List.mem_of_mem_take digit
      simp only [NativeGoldKeySwitchWire.sources,NativeGoldPbsParameters.publicSources,List.mem_map] at inside
      obtain ⟨root,_,rfl⟩ := inside
      rfl
    · simp only [NativeGoldPbsParameters.publicSources,List.mem_map] at borrow
      obtain ⟨root,_,rfl⟩ := borrow
      exact context.2.2.2.1

/-- The linear check has `2*digits+2` sources and as many openings, for the
digit count of the key-switch binding. -/
theorem count {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    reached.context.input.digits.val.length = reached.product.front.bound.digits.val ∧
      reached.radix.assembly.linear.val.length = 2*reached.product.front.bound.digits.val+2 ∧
      reached.radix.linear.receipts.length = 2*reached.product.front.bound.digits.val+2 := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ world reached.product.front.bound front.bound
  have origin := NativeGoldRadixProgram.program_origin reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have facts := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have geometry := NativeGoldRadixBinding.geometry_spec reached.context.input reached.radix.bound.geometry facts.1
  have digits : reached.context.input.digits.val.length = reached.product.front.bound.digits.val := by
    rw [context.2.2.2.2.2.1,List.length_take]
    simp only [NativeGoldKeySwitchWire.sources,NativeGoldPbsParameters.publicSources,List.length_map,counts.2.2.2.1]
    omega
  have same : reached.radix.bound.geometry.digits.val = reached.product.front.bound.digits.val := geometry.2.1.symm.trans digits
  have receipts := facts.2.2.2.2.2
  have sources := NativeGoldLinearProgram.initialized_count (linear reached) single reached.product.progress.memory world
    reached.radix.linearWork reached.radix.linear origin.2.2.2.1
  rw [same] at receipts
  exact ⟨digits,sources.symm.trans receipts,receipts⟩

/-- Every opening of the accepted linear check is an accepted framed
single-PCS run in every history containing the verifier's observations. -/
theorem accepted {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (observed : (run (program ctx memory) world).run.2.Sublist history)
    (receipt : Receipt Memory) (member : receipt ∈ reached.radix.linear.receipts) :
    SingleOpeningAvailability.Accepted world history
      (receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before)
      ctx.monomial.accumulator.radix.ntt.single reached.context.runtime.workerFuel receipt.memory receipt.work := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have origin := NativeGoldRadixProgram.program_origin reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have actual := NativeGoldLinearProgram.program_origin (linear reached) single reached.product.progress.memory world
    reached.radix.linearWork (.done reached.radix.linear) origin.2.2.2.1
  have trace := NativeGoldRelationOpenings.loop_trace (linear reached).tables reached.radix.linearWork.query (linear reached).fieldFuel
    single (linear reached).workerFuel 0 (NativeGoldLinearProgram.items (linear reached))
    ⟨reached.radix.linearWork.compression.parent,reached.product.progress.memory,[]⟩ world
  have parent : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product ctx memory world prior reached work progress computed
  have small : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients,
      ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients⟩
  have valid := NativeGoldLinearReceiptFrames.radix reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix parent small
  have inSwitch : (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) single batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have inHistory := (((NativeGoldLinearReceipts.openings_log (linear reached) single reached.product.progress.memory world
      reached.radix.linearWork reached.radix.linear origin.2.2.2.1).trans
    (NativeGoldLinearReceipts.radix_log reached.context single batch reached.product.progress.memory world reached.radix
      reached.lookup native.radix)).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed)
  rcases trace.receipts reached.radix.linear actual.2.2.2.2.2 receipt member with impossible | included
  · cases impossible
  · exact ⟨(valid.2 receipt member).1,receipt.completion,receipt.after,included.1.1,included.1.2,included.2.trans inHistory⟩

/-- A source view, in `history`, of the single-PCS opening of linear source
`slot` of the radix stage of an accepted run. -/
structure Opened {Memory : Type} (dummy : Digest) (ctx : Context Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (history : List Observation) (slot : ℕ) where
  receipt : Receipt Memory
  member : receipt ∈ reached.radix.linear.receipts
  index : receipt.call.index = slot
  source : reached.radix.assembly.linear.val[slot]? = some receipt.call.source
  parameters : receipt.call.source.parameters = (entry ctx).initialized.parameters
  query : receipt.call.query = reached.radix.linearWork.query
  value : reached.context.proof.linear.values.val[slot]? = some receipt.call.value
  view : SingleOpeningRectangularAcceptance.View dummy
    (receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before) world receipt.work history
    (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
      (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
      (receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel receipt.before) parameters)

/-- An accepted linear opening has a source view in every truthful history
containing the verifier's observations, unless the shared hash state of that
history fails. -/
theorem opened_or_bad {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    (slot : ℕ) (inside : slot < reached.radix.linear.receipts.length) :
    Nonempty (Opened dummy ctx world prior reached history slot) ∨ NativeRootFamilyLifetime.Bad dummy history := by
  classical
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have origin := NativeGoldRadixProgram.program_origin reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have sources := NativeGoldLinearProgram.initialized_count (linear reached) single reached.product.progress.memory world
    reached.radix.linearWork reached.radix.linear origin.2.2.2.1
  obtain ⟨record⟩ := NativeGoldLinearReceipts.record (linear reached) single reached.product.progress.memory world
    reached.radix.linearWork reached.radix.linear origin.2.2.2.1 ⟨slot,by rw [← sources]; exact inside⟩
  have same : record.receipt.call.source.parameters = (entry ctx).initialized.parameters :=
    source_parameters ctx memory world prior reached work progress computed _ (List.mem_of_getElem? record.source)
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy
      (record.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel record.receipt.before) world
      record.receipt.work
      (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
        (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
        _ same) history single reached.context.runtime.workerFuel record.receipt.memory
      (accepted ctx memory world prior reached work progress computed history observed record.receipt record.member) truthful with view | bad
  · obtain ⟨view⟩ := view
    exact Or.inl ⟨⟨record.receipt,record.member,record.ordinal,record.source,same,record.query,record.value,view⟩⟩
  · exact Or.inr bad

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory} {history : List Observation}

/-- The claimed row of a linear opening is not the evaluation of the table of
its view. -/
def Error {slot : ℕ} (opened : Opened dummy ctx world prior reached history slot) : Prop :=
  SingleOpeningRectangularData.claimed
      (opened.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel opened.receipt.before) ≠
    matrixEvaluation
      (SingleOpeningRectangularData.left
        (opened.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel opened.receipt.before)
        world opened.receipt.work opened.view.prepared)
      (SingleOpeningRectangularData.right
        (opened.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel opened.receipt.before)
        world opened.receipt.work opened.view.prepared)
      (opened.view.table radius)

/-- An accepted linear opening with an error against the table of its view in
`history` is a lifetime-soundness witness on `history`, for any goal context
with the same parameters and profile. -/
theorem witness (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    {slot : ℕ} (opened : Opened dummy ctx world prior reached history slot) (error : Error opened)
    (goal : NativeGoldPcsExecution.Context)
    (parameters : opened.receipt.call.source.parameters = goal.parameters)
    (profile : opened.receipt.before.profile = goal.transcript.profile) :
    Nonempty (SingleOpeningLifetimeSoundness.Witness Memory dummy goal radius world history) := by
  let candidate := opened.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel opened.receipt.before
  have run := accepted ctx memory world prior reached work progress computed history observed opened.receipt opened.member
  have framed := run.1
  have width : candidate.parameters.width.val ≤ 4 := by
    change opened.receipt.call.source.parameters.width.val ≤ 4
    rw [opened.parameters]
    exact ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have arity : candidate.parameters.numVariables.val ≤ 21 := by
    change opened.receipt.call.source.parameters.numVariables.val ≤ 21
    rw [opened.parameters]
    exact ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have domain := NativeGoldPcsCheckedFrames.prepared_domain candidate world opened.receipt.work opened.view.prepared width arity
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation candidate world opened.receipt.work opened.view.prepared
  obtain ⟨before,parent,valid,fits⟩ := id framed
  obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler opened.view.prepared before parent valid fits domain.2
  exact ⟨{
    candidate := candidate
    sameParameters := parameters
    sameProfile := profile
    origin := _
    choose := ctx.monomial.accumulator.radix.ntt.single
    verifierFuel := reached.context.runtime.workerFuel
    memory := opened.receipt.memory
    work := opened.receipt.work
    sample := sample
    receipt := sampler
    decoded := SingleOpeningPreparedChallenge.recovered sampler before digest
    parsed := parsed
    responseFits := domain.2
    accepted := run
    falseClaim := SingleOpeningViewFalseClaim.false_claim opened.view sampler framed domain.2 _ parsed radius error }⟩

/-- At some horizon the machine history contains an accepted calibrated run
and a view of one of its linear openings whose claimed row is not the
evaluation of the table frozen there. -/
def LinearCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (ConstructedGoldClassicalStandardEntry.program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (slot : ℕ)
      (opened : Opened dummy (original witness.ctx) execution.2 prior reached
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 slot),
      Error opened

/-- The linear opening case is a calibrated single-opening failure of the
machine history, for the target of the extraction opening. -/
theorem linearCase_failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : LinearCase Memory bundle code publicData privateData dummy execution) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle) radius execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,slot,opened,error⟩ := failed
  subst calibrated
  obtain ⟨native⟩ := witness memory work progress computed observed opened error
    (OriginalHelperAnyProfile.retarget (target ctx.bundle) opened.receipt.before.profile) opened.parameters rfl
  refine ⟨opened.receipt.before.profile,fuel,?_⟩
  rw [PrivateCoinByteLineage.history_run]
  exact ⟨native⟩

/-- Without an opening error, the claimed row of a linear opening is the
native packed fold, at the common query of the linear check, of the history
candidate table of the opened root. -/
theorem claim (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {slot : ℕ} (opened : Opened dummy ctx world prior reached history slot) (right : ¬Error opened) :
    opened.receipt.call.value.val.map goldValue =
      List.ofFn (NativeGoldTailSource.fold 4 reached.radix.linearWork.compression.pairs
        (source ctx.monomial.accumulator.radix.ntt.bundle dummy world history opened.receipt.call.source.root) 0) := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  let bundle := ctx.monomial.accumulator.radix.ntt.bundle
  let candidate := opened.receipt.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel opened.receipt.before
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have facts := (NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix).2.2.2.2.1
  have models : opened.receipt.call.query.models = reached.radix.linearWork.compression.pairs :=
    (congrArg (·.models) opened.query).trans facts.query
  have width : candidate.parameters.width.val = 4 := by
    change opened.receipt.call.source.parameters.width.val = 4
    rw [opened.parameters]
    exact (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.1
  have words := NativeGoldSingleSourceMeaning.View.claim_words_eq_fold opened.view (opened.view.table radius) (Classical.not_not.mp right)
  have folded := NativeGoldKeySwitchProductCandidates.natural_fold width _ _ models
    (NativeGoldSingleSourceMeaning.View.cube opened.view radius)
  have hashed := opened.view.hashed
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row opened.receipt.call.source.parameters) world).run.1 = _ at hashed
  rw [opened.parameters,GoldContextCollision.context_run] at hashed
  have digest : InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle)) = opened.view.context :=
    Option.some.inj hashed
  have reading := table_view bundle opened.view opened.parameters 4
  unfold source
  rw [digest]
  exact words.trans (folded.symm.trans (congrArg
    (fun flat => List.ofFn (NativeGoldTailSource.fold 4 reached.radix.linearWork.compression.pairs flat 0)) reading))

/-- With thirteen digits, linear source 0 is opened at the input root, source
`1+i` at coefficient root `i` and source `14+j` at borrow root `j` of the proof. -/
theorem roots (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (digits : reached.product.front.bound.digits.val = 13) :
    (∀ opened : Opened dummy ctx world prior reached history 0,
      opened.receipt.call.source.root = (nativeContext ctx prior).front.input.proof.input) ∧
    (∀ i < 13, ∀ opened : Opened dummy ctx world prior reached history (1+i),
      opened.receipt.call.source.root = (nativeContext ctx prior).front.input.proof.coefficients.val.getD i dummy) ∧
    (∀ j < 14, ∀ opened : Opened dummy ctx world prior reached history (14+j),
      opened.receipt.call.source.root =
        (nativeContext ctx prior).front.input.proof.decomposition.borrowRoots.val.getD j dummy) := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have facts := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have length := (count ctx memory world prior reached work progress computed).1
  rw [digits] at length
  have listed := facts.2.2.1
  rw [facts.2.1] at listed
  refine ⟨?_,?_,?_⟩
  · intro opened
    have found := opened.source
    rw [listed,List.getElem?_cons_zero] at found
    rw [← Option.some.inj found]
    exact context.2.2.1
  · intro i small opened
    have found : reached.radix.assembly.linear.val[i+1]? = some opened.receipt.call.source := by
      rw [Nat.add_comm i 1]
      exact opened.source
    rw [listed,List.getElem?_cons_succ,List.getElem?_append_left (by rw [length]; exact small),
      context.2.2.2.2.2.1,List.getElem?_take,ite_eq_left (by rw [digits]; exact small)] at found
    simp only [NativeGoldKeySwitchWire.sources,NativeGoldPbsParameters.publicSources,List.getElem?_map,Option.map_eq_some_iff] at found
    obtain ⟨root,rootAt,same⟩ := found
    rw [← same,List.getD_eq_getElem?_getD,rootAt]
    rfl
  · intro j _ opened
    have found : reached.radix.assembly.linear.val[13+j+1]? = some opened.receipt.call.source := by
      rw [show 13+j+1 = 14+j by omega]
      exact opened.source
    rw [listed,List.getElem?_cons_succ,List.getElem?_append_right (by rw [length]; omega),length,
      Nat.add_sub_cancel_left] at found
    simp only [NativeGoldPbsParameters.publicSources,List.getElem?_map,Option.map_eq_some_iff] at found
    obtain ⟨root,rootAt,same⟩ := found
    rw [context.2.2.2.2.2.2.2] at rootAt
    rw [← same,List.getD_eq_getElem?_getD,rootAt]
    rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLinearOpening
