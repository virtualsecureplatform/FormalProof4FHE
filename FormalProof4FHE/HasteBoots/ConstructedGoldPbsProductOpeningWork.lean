module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductExposure
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsOpeningWork
@[expose] public section

/-! The opening errors of the 27 factor openings of the key-product relation
are charged to the same calibrated single-opening event as the final
extraction opening. Every factor source uses the final-coefficient parameter
object, so an accepted factor opening whose claimed value is not the
evaluation of its view table is a `SingleOpeningLifetimeSoundness.Witness`
for the parameter-only target of `ConstructedGoldPbsOpeningWork`.

Claimed: the witness (`witness`), the inclusion of the product opening case
in `OriginalHelperAnyProfile.Failure` of that target (`productCase_failure`),
and one bound, at the unchanged rate `OriginalHelperJointProbability.rate`,
for the union of the extraction opening case and the product opening case
outside the shared hash event (`joint_bound`). The rate is not multiplied by
the number of openings.

Not claimed: any bound for the ZeroCheck events of the product relation. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductOpeningWork
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsIncrementSplit (Factor)
open ConstructedGoldPbsProductExposure (OpeningError)
open ConstructedGoldPbsOpeningWork (OpeningCase target targetOrigin target_matches target_width)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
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

/-- An accepted factor opening with an opening error against the table of its
view in `history` is a lifetime-soundness witness on `history`, for any goal
context with the same parameters and profile. -/
theorem witness {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (observed : (run (program ctx memory) world).run.2.Sublist history)
    {slot : ℕ} (factor : Factor dummy ctx world prior reached history slot) (error : OpeningError factor)
    (goal : NativeGoldPcsExecution.Context)
    (parameters : factor.receipt.call.source.parameters = goal.parameters)
    (profile : factor.receipt.before.profile = goal.transcript.profile) :
    Nonempty (SingleOpeningLifetimeSoundness.Witness Memory dummy goal radius world history) := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  let candidate := factor.receipt.call.context reached.product.context.tables reached.product.context.fieldFuel factor.receipt.before
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨checked,log⟩ := NativeGoldRelationAccepted.receipts reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified factor.receipt factor.member
  have inPrefix : (run (NativeGoldRelationVerification.program reached.product.context single reached.product.ntt.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front single batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchNttHistory.observations (nativeContext ctx prior).front single batch prior.progress.memory world
      reached.product.front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have inSwitch : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front single batch prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) single batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2]
    exact List.sublist_append_left _ _
  have inHistory := ((log.trans inPrefix).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed)
  have framed := ConstructedGoldPbsProductFrames.framed ctx memory world prior reached work progress computed factor.receipt factor.member
  have width : candidate.parameters.width.val ≤ 4 := by
    change factor.receipt.call.source.parameters.width.val ≤ 4
    rw [factor.parameters]
    exact ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have arity : candidate.parameters.numVariables.val ≤ 21 := by
    change factor.receipt.call.source.parameters.numVariables.val ≤ 21
    rw [factor.parameters]
    exact ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have domain := NativeGoldPcsCheckedFrames.prepared_domain candidate world factor.receipt.work factor.view.prepared width arity
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation candidate world factor.receipt.work factor.view.prepared
  obtain ⟨before,parent,valid,fits⟩ := id framed
  obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler factor.view.prepared before parent valid fits domain.2
  exact ⟨{
    candidate := candidate
    sameParameters := parameters
    sameProfile := profile
    origin := _
    choose := single
    verifierFuel := reached.product.context.workerFuel
    memory := factor.receipt.memory
    work := factor.receipt.work
    sample := sample
    receipt := sampler
    decoded := SingleOpeningPreparedChallenge.recovered sampler before digest
    parsed := parsed
    responseFits := domain.2
    accepted := ⟨framed,factor.receipt.completion,factor.receipt.after,checked.1,checked.2,inHistory⟩
    falseClaim := SingleOpeningViewFalseClaim.false_claim factor.view sampler framed domain.2 _ parsed radius error }⟩

/-- At some horizon the machine history contains an accepted calibrated run
and a view of one of its factor openings whose claim is not the evaluation of
the table frozen there. -/
def ProductCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (ConstructedGoldClassicalStandardEntry.program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (slot : ℕ)
      (factor : Factor dummy (original witness.ctx) execution.2 prior reached
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 slot),
      OpeningError factor

/-- The product opening case is a calibrated single-opening failure of the
machine history, for the target of the extraction opening. -/
theorem productCase_failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ProductCase Memory bundle code publicData privateData dummy execution) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle) radius execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,slot,factor,error⟩ := failed
  subst calibrated
  obtain ⟨native⟩ := witness dummy (original ctx) memory execution.2 prior reached work progress computed _ observed factor error
    (OriginalHelperAnyProfile.retarget (target ctx.bundle) factor.receipt.before.profile) factor.parameters rfl
  refine ⟨factor.receipt.before.profile,fuel,?_⟩
  rw [PrivateCoinByteLineage.history_run]
  exact ⟨native⟩

/-- Outside the shared hash event, the extraction opening case and the
product opening case are charged together, once, to expected specified work. -/
theorem joint_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate := by
  have included : {execution | (OpeningCase Memory bundle code publicData privateData dummy execution ∨
        ProductCase Memory bundle code publicData privateData dummy execution) ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ⊆
      {execution | OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle)
          (NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients)) execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} :=
    fun execution failed => ⟨failed.1.elim
      (ConstructedGoldPbsOpeningWork.openingCase_failure Memory bundle code publicData privateData dummy execution)
      (productCase_failure Memory bundle code publicData privateData dummy execution),failed.2⟩
  exact (measure_mono included).trans
    (OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (target bundle) (targetOrigin bundle)
      (ConstructedGoldArithmeticCalibration.role .finalCoefficients) (target_matches bundle) (target_width bundle))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductOpeningWork
