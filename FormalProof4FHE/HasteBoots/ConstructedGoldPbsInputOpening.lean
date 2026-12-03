module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductOpeningWork
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixQuote
@[expose] public section

/-! The single PCS opening of the known-input source of the final key switch
of the calibrated native Goldilocks PBS verifier, on an ambient history. The
source uses the final-coefficient parameter object (role `finalInput` has the
role index of `finalCoefficients`), so the opening is charged to the same
calibrated single-opening event as the final extraction opening and the 27
key-product factor openings.

Claimed: for an accepted key-switch entry run observed in a truthful history,
the known-input receipt has a source view in that history or the shared hash
`Bad` holds (`known_or_bad`; framing is proved, not assumed); an accepted
opening whose claimed value is not the evaluation of its view table (`Error`)
is a `SingleOpeningLifetimeSoundness.Witness` (`witness`); the input opening
case is an `OriginalHelperAnyProfile.Failure` of the extraction target
(`inputCase_failure`); one bound at the unchanged rate
`OriginalHelperJointProbability.rate` for the union of the extraction, product
and input opening cases outside the shared hash event (`joint_bound`); without
`Error`, the claimed row is the native packed fold, at the sampled pairs, of
the history candidate table `ConstructedGoldPbsRadixSplit.source` of the
known-input root (`claim`).

Not claimed: that the candidate table is the public negated-mask table
(`ConstructedGoldPbsRadixSplit.WrongInput` is not bounded here); any bound for
the compression challenges of the known-input stage. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputOpening
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsOpeningWork (OpeningCase target targetOrigin target_matches target_width)
open ConstructedGoldPbsProductOpeningWork (ProductCase productCase_failure)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ConstructedGoldClassicalExtractionOrigin (entry)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchInputOpening (openingContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress Receipt)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open OracleProgram (run)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- Native context of the known-input stage of the key switch of a run. -/
abbrev stage {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (reached : Reached Memory) :
    NativeGoldKeySwitchInput.Context :=
  NativeGoldKeySwitchPrefix.inputContext (nativeContext ctx prior).front reached.product.front.bound reached.product.front.table

/-- A source view, in `history`, of the single-PCS opening of the known-input
source of the key switch of an accepted run. -/
structure Known {Memory : Type} (dummy : Digest) (ctx : Context Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (history : List Observation) where
  receipt : Receipt Memory
  member : receipt ∈ reached.product.front.input.receipts
  source : receipt.call.source =
    ⟨(nativeContext ctx prior).front.input.parameters 3,(nativeContext ctx prior).front.input.proof.input⟩
  parameters : receipt.call.source.parameters = (entry ctx).initialized.parameters
  query : receipt.call.query = reached.product.front.work.query
  evaluated : NativeGoldPackedFold.evaluate reached.product.front.table reached.product.front.work.sampled.pairs =
    some receipt.call.value.val
  view : SingleOpeningRectangularAcceptance.View dummy (openingContext (stage ctx prior reached) receipt) world receipt.work history
    (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
      (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
      (openingContext (stage ctx prior reached) receipt) parameters)

/-- The known-input parameter object is the final-coefficient parameter object. -/
theorem input_parameters {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) :
    (nativeContext ctx prior).front.input.parameters 3 = (entry ctx).initialized.parameters := rfl

/-- A receipt of the known-input stage of an accepted run, on the
final-coefficient parameter object, is an accepted framed single opening in
every history containing the verifier's observations. -/
theorem accepted {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (observed : (run (program ctx memory) world).run.2.Sublist history)
    (receipt : Receipt Memory) (member : receipt ∈ reached.product.front.input.receipts)
    (same : receipt.call.source.parameters = (entry ctx).initialized.parameters) :
    SingleOpeningAvailability.Accepted world history (openingContext (stage ctx prior reached) receipt)
      ctx.monomial.accumulator.radix.ntt.single (nativeContext ctx prior).front.workerFuel receipt.memory receipt.work := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨checked,log⟩ := NativeGoldKeySwitchInputRadixQuote.known_input_log (program ctx memory) (nativeContext ctx prior) single batch
    prior.progress.memory world reached _ outer.2
    (ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed)
    receipt member
  have bound := NativeGoldKeySwitchBindingFrames.binding (nativeContext ctx prior).front.parent (nativeContext ctx prior).front.input world
    reached.product.front.bound front.bound dimensions.2.2.1.le dimensions.2.2.2.le
  have tableAt := NativeGoldKeySwitchTables.input_spec (nativeContext ctx prior).front.input reached.product.front.table front.table
  have tableSize : reached.product.front.table.values.length ≤ 2048 := by
    rw [tableAt.2.1,List.length_append,List.length_map,List.length_take]
    have := dimensions.2.2.1
    omega
  have origin := NativeGoldKeySwitchInput.program_origin (stage ctx prior reached) single prior.progress.memory world
    reached.product.front.work (.done reached.product.front.input) front.input
  have bindingStep := NativeGoldKeySwitchInputFrames.binding (stage ctx prior reached) world reached.product.front.work.bound origin.1 tableSize
  have sampled := NativeGoldKeySwitchInputFrames.compression ((stage ctx prior reached).input.parameters 3).width
    (stage ctx prior reached).fieldFuel ((stage ctx prior reached).input.parameters 3).numVariables.val
    ⟨reached.product.front.work.bound.parent,[]⟩ world reached.product.front.work.sampled origin.2.1
  have parent := (NativeGoldKeySwitchInputOpening.receipt_parent (stage ctx prior reached) single prior.progress.memory world
    reached.product.front.work reached.product.front.input origin.2.2.2 receipt member).1
  have framedBefore : NativeTranscriptFraming.Framed receipt.before := by
    rw [parent]
    exact NativeTranscriptFraming.of_extension frames (bound.trans (bindingStep.trans sampled))
  have framed := ConstructedGoldPbsProductFrames.receipt_framed (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel
    single (nativeContext ctx prior).front.workerFuel world receipt checked
    (by rw [same]; exact ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients)
    (by rw [same]; exact ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients)
    framedBefore
  exact ⟨framed,receipt.completion,receipt.after,checked.1,checked.2,log.trans observed⟩

/-- The accepted known-input opening has a source view in every truthful
history containing the verifier's observations, unless the shared hash state
of that history fails. -/
theorem known_or_bad {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history) :
    Nonempty (Known dummy ctx world prior reached history) ∨ NativeRootFamilyLifetime.Bad dummy history := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨receipt,member,_,source,query,evaluated,_⟩ := NativeGoldKeySwitchInput.known_input_receipt (stage ctx prior reached) single
    prior.progress.memory world reached.product.front.work reached.product.front.input front.input
  have same : receipt.call.source.parameters = (entry ctx).initialized.parameters := by
    rw [source]
    exact input_parameters ctx prior
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy (openingContext (stage ctx prior reached) receipt) world receipt.work
      (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
        (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
        _ same) history single (nativeContext ctx prior).front.workerFuel receipt.memory
      (accepted ctx memory world prior reached work progress computed history observed receipt member same) truthful with view | bad
  · obtain ⟨view⟩ := view
    exact Or.inl ⟨⟨receipt,member,source,same,query,evaluated,view⟩⟩
  · exact Or.inr bad

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory} {history : List Observation}

/-- The claimed value of the known-input opening is not the evaluation of the
table of its view. -/
def Error (known : Known dummy ctx world prior reached history) : Prop :=
  SingleOpeningRectangularData.claimed (openingContext (stage ctx prior reached) known.receipt) ≠
    matrixEvaluation
      (SingleOpeningRectangularData.left (openingContext (stage ctx prior reached) known.receipt) world known.receipt.work
        known.view.prepared)
      (SingleOpeningRectangularData.right (openingContext (stage ctx prior reached) known.receipt) world known.receipt.work
        known.view.prepared)
      (known.view.table radius)

/-- An accepted known-input opening with an opening error against the table
of its view in `history` is a lifetime-soundness witness on `history`, for any
goal context with the same parameters and profile. -/
theorem witness (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    (known : Known dummy ctx world prior reached history) (error : Error known)
    (goal : NativeGoldPcsExecution.Context)
    (parameters : known.receipt.call.source.parameters = goal.parameters)
    (profile : known.receipt.before.profile = goal.transcript.profile) :
    Nonempty (SingleOpeningLifetimeSoundness.Witness Memory dummy goal radius world history) := by
  let candidate := openingContext (stage ctx prior reached) known.receipt
  have accepted := accepted ctx memory world prior reached work progress computed history observed known.receipt known.member
    known.parameters
  have framed := accepted.1
  have width : candidate.parameters.width.val ≤ 4 := by
    change known.receipt.call.source.parameters.width.val ≤ 4
    rw [known.parameters]
    exact ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have arity : candidate.parameters.numVariables.val ≤ 21 := by
    change known.receipt.call.source.parameters.numVariables.val ≤ 21
    rw [known.parameters]
    exact ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have domain := NativeGoldPcsCheckedFrames.prepared_domain candidate world known.receipt.work known.view.prepared width arity
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation candidate world known.receipt.work known.view.prepared
  obtain ⟨before,parent,valid,fits⟩ := id framed
  obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler known.view.prepared before parent valid fits domain.2
  exact ⟨{
    candidate := candidate
    sameParameters := parameters
    sameProfile := profile
    origin := _
    choose := ctx.monomial.accumulator.radix.ntt.single
    verifierFuel := (nativeContext ctx prior).front.workerFuel
    memory := known.receipt.memory
    work := known.receipt.work
    sample := sample
    receipt := sampler
    decoded := SingleOpeningPreparedChallenge.recovered sampler before digest
    parsed := parsed
    responseFits := domain.2
    accepted := accepted
    falseClaim := SingleOpeningViewFalseClaim.false_claim known.view sampler framed domain.2 _ parsed radius error }⟩

/-- At some horizon the machine history contains an accepted calibrated run
and a view of its known-input opening whose claim is not the evaluation of the
table frozen there. -/
def InputCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (ConstructedGoldClassicalStandardEntry.program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (known : Known dummy (original witness.ctx) execution.2 prior reached
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
      Error known

/-- The input opening case is a calibrated single-opening failure of the
machine history, for the target of the extraction opening. -/
theorem inputCase_failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : InputCase Memory bundle code publicData privateData dummy execution) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle) radius execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,known,error⟩ := failed
  subst calibrated
  obtain ⟨native⟩ := witness (ctx := original ctx) memory work progress computed observed known error
    (OriginalHelperAnyProfile.retarget (target ctx.bundle) known.receipt.before.profile) known.parameters rfl
  refine ⟨known.receipt.before.profile,fuel,?_⟩
  rw [PrivateCoinByteLineage.history_run]
  exact ⟨native⟩

/-- Outside the shared hash event, the extraction, product and input opening
cases are charged together, once, to expected specified work. -/
theorem joint_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution ∨
        InputCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate := by
  have included : {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution ∨
        InputCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ⊆
      {execution | OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle)
          (NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients)) execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} :=
    fun execution failed => ⟨failed.1.elim
      (ConstructedGoldPbsOpeningWork.openingCase_failure Memory bundle code publicData privateData dummy execution)
      (fun rest => rest.elim (productCase_failure Memory bundle code publicData privateData dummy execution)
        (inputCase_failure Memory bundle code publicData privateData dummy execution)),failed.2⟩
  exact (measure_mono included).trans
    (OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (target bundle) (targetOrigin bundle)
      (ConstructedGoldArithmeticCalibration.role .finalCoefficients) (target_matches bundle) (target_width bundle))

/-- Without an opening error, the claimed row of the known-input opening is
the native packed fold, at the sampled pairs, of the history candidate table
of the known-input root. -/
theorem claim (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (known : Known dummy ctx world prior reached history) (right : ¬Error known) :
    known.receipt.call.value.val.map NativeFieldRepresentation.goldValue =
      List.ofFn (NativeGoldTailSource.fold 4 reached.product.front.work.sampled.pairs
        (ConstructedGoldPbsRadixSplit.source ctx.monomial.accumulator.radix.ntt.bundle dummy world history
          (nativeContext ctx prior).front.input.proof.input) 0) := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have pairs := (NativeGoldKeySwitchInput.initialized (stage ctx prior reached) single prior.progress.memory world
    reached.product.front.work reached.product.front.input front.input).2.2.1
  have models : (openingContext (stage ctx prior reached) known.receipt).query.models = reached.product.front.work.sampled.pairs :=
    (congrArg (·.models) known.query).trans pairs
  have width : (openingContext (stage ctx prior reached) known.receipt).parameters.width.val = 4 := by
    change known.receipt.call.source.parameters.width.val = 4
    rw [known.parameters]
    exact (ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients).2.1
  have hashed := known.view.hashed
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row known.receipt.call.source.parameters) world).run.1 = _ at hashed
  rw [known.parameters] at hashed
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row
    (parameters ctx.monomial.accumulator.radix.ntt.bundle)) world).run.1 = _ at hashed
  rw [GoldContextCollision.context_run] at hashed
  have digest : known.view.context =
      InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx.monomial.accumulator.radix.ntt.bundle)) :=
    (Option.some.inj hashed).symm
  have root : (openingContext (stage ctx prior reached) known.receipt).root = (nativeContext ctx prior).front.input.proof.input :=
    congrArg (fun key => key.root) known.source
  have table := ConstructedGoldPbsNttLinks.table_view ctx.monomial.accumulator.radix.ntt.bundle known.view known.parameters 4
  rw [digest,root] at table
  unfold ConstructedGoldPbsRadixSplit.source
  rw [← table]
  exact (NativeGoldSingleSourceMeaning.View.claim_words_eq_fold known.view (known.view.table radius) (Classical.not_not.mp right)).trans
    (NativeGoldKeySwitchProductCandidates.natural_fold width _ _ models
      (NativeGoldSingleSourceMeaning.View.cube known.view radius)).symm

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsInputOpening
