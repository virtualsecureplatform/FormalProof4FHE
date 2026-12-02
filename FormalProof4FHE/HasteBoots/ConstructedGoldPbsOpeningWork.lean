module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsFramedResidual
public import FormalProof4FHE.HasteBoots.OriginalHelperAnyProfile
public import FormalProof4FHE.HasteBoots.SingleOpeningViewFalseClaim
@[expose] public section

/-! The opening case of the wrong-output residual of the calibrated native
Goldilocks PBS verifier is charged to specified work. An accepted final
single-PCS call whose claimed value is not the evaluation of the table frozen
in the machine history is a `SingleOpeningLifetimeSoundness.Witness` on that
history; outside the shared hash event it is covered by the calibrated
single-opening hazards of `OriginalHelperAnyProfile`, for every transcript
profile identifier.

Claimed: the witness, the bound for the opening case and the resulting
partial union bound with `Residual''`. Not claimed: any bound for `Residual''`
(wrong claimed accumulator, and the increment and ZeroCheck events of the
source frozen in the machine history). `decoding` remains a free parameter. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsOpeningWork
open ConstructedGoldPbsExperiment (Run Decoding WrongOutput publicFields claimedOutput)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldPbsAmbientSplit (View OpeningError IncrementResidual AlgebraicResidual)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle roleIndex)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldClassicalExtractionOrigin (context origin)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPcsWorkers (Prepared)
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

/-- Parameter-only representative of the final-coefficients single opening.
Only its parameters enter the hazard events. -/
def target (bundle : Bundle) : NativeGoldPcsExecution.Context where
  tables := ⟨fun _ => false, fun _ => false, fun _ => none⟩
  parameters := ClassicalGoldRoleBundle.parameters bundle .finalCoefficients
  transcript := ⟨[], fun _ => 0⟩
  root := fun _ => 0
  query := ⟨[], by decide⟩
  claimed := ⟨[], by decide⟩
  opening := ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
  fieldFuel := 0

def targetOrigin (bundle : Bundle) : CacheBackedSingleOpening.Origin (target bundle) :=
  AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry bundle (roleIndex .finalCoefficients))
    (ClassicalGoldRoleBundle.entry_good bundle (roleIndex .finalCoefficients)) (target bundle) rfl

theorem target_matches (bundle : Bundle) :
    SingleOpeningCalibration.Matches (target bundle) (ConstructedGoldArithmeticCalibration.role .finalCoefficients) :=
  ⟨(ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)).compatible.width,
    (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)).compatible.height,
    (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)).compatible.message,
    (ClassicalGoldRoleBundle.target bundle (roleIndex .finalCoefficients)).compatible.queries⟩

theorem target_width (bundle : Bundle) : 3 ≤ (target bundle).parameters.width.val := by
  rw [(target_matches bundle).width]
  decide +kernel

/-- An accepted final single-PCS call with an opening error against the table
of a view in `history` is a lifetime-soundness witness on `history`, for any
goal context with the same parameters and profile. -/
theorem witness {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20)
    (history : List Observation)
    (observed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2.Sublist history)
    {prepared : Prepared} (view : View dummy ctx world prior reached work prepared history)
    (error : OpeningError dummy ctx world prior reached work view)
    (goal : NativeGoldPcsExecution.Context) (parameters : (context ctx prior reached work).parameters = goal.parameters)
    (profile : (context ctx prior reached work).transcript.profile = goal.transcript.profile) :
    Nonempty (SingleOpeningLifetimeSoundness.Witness Memory dummy goal radius world history) := by
  obtain ⟨accepted,completion,executed,status,_,called,_⟩ :=
    ConstructedGoldClassicalExtractionOrigin.initialized ctx memory world prior reached work progress computed
  have original := NativeGoldPcsProgram.completed_origin (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
    (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory world accepted completion executed
  have same : accepted = prepared := NativeGoldPcsWorkers.Outcome.prepared.inj (original.prepared.symm.trans view.prepared)
  subst same
  have framed := ConstructedGoldClassicalExtractionZeroFrames.initialized_single ctx memory world prior reached work progress computed bits
  have domain := NativeGoldPcsCheckedFrames.prepared_domain (context ctx prior reached work) world accepted view.prepared
    (ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients)
    (ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients)
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation (context ctx prior reached work) world accepted view.prepared
  obtain ⟨before,parent,valid,fits⟩ := id framed
  obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler view.prepared before parent valid fits domain.2
  exact ⟨{
    candidate := context ctx prior reached work
    sameParameters := parameters
    sameProfile := profile
    origin := origin ctx prior reached work
    choose := ctx.monomial.accumulator.radix.ntt.single
    verifierFuel := (nativeContext ctx prior reached).workerFuel
    memory := reached.completed.batches.memory
    work := accepted
    sample := sample
    receipt := sampler
    decoded := SingleOpeningPreparedChallenge.recovered sampler before digest
    parsed := parsed
    responseFits := domain.2
    accepted := ⟨framed,completion,progress.parent,executed,status,called.trans observed⟩
    falseClaim := SingleOpeningViewFalseClaim.false_claim view sampler framed domain.2 _ parsed radius error }⟩

/-- At some horizon the machine history contains an accepted calibrated run
whose final single-PCS claim is not the evaluation of the table frozen there. -/
def OpeningCase (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run Memory bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
      (_ : (run (program witness.ctx witness.memory) execution.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))))
      (prepared : Prepared)
      (view : View dummy (original witness.ctx) execution.2 prior reached work prepared
        (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2),
      OpeningError dummy (original witness.ctx) execution.2 prior reached work view

/-- The opening case is a calibrated single-opening failure of the machine history. -/
theorem openingCase_failure (Memory : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : OpeningCase Memory bundle code publicData privateData dummy execution) :
    OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle) radius execution := by
  obtain ⟨fuel,⟨ctx,calibrated,memory,_,observed⟩,prior,reached,work,progress,computed,prepared,view,error⟩ := failed
  subst calibrated
  obtain ⟨native⟩ := witness dummy (original ctx) memory execution.2 prior reached work progress computed
    (by change 5 ≤ 20; decide +kernel) _ observed view error
    (OriginalHelperAnyProfile.retarget (target ctx.bundle) (context (original ctx) prior reached work).transcript.profile) rfl rfl
  refine ⟨(context (original ctx) prior reached work).transcript.profile,fuel,?_⟩
  rw [PrivateCoinByteLineage.history_run]
  exact ⟨native⟩

/-- Outside the shared hash event, the opening case is charged to expected specified work. -/
theorem openingCase_bound (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | OpeningCase Memory bundle code publicData privateData dummy execution ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * OriginalHelperJointProbability.rate := by
  have included : {execution | OpeningCase Memory bundle code publicData privateData dummy execution ∧
      ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ⊆
      {execution | OriginalHelperAnyProfile.Failure Memory code publicData privateData dummy (target bundle)
          (NativeBrakedownCalibration.radius .goldilocks (ConstructedGoldArithmeticCalibration.role .finalCoefficients)) execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} :=
    fun execution failed =>
      ⟨openingCase_failure Memory bundle code publicData privateData dummy execution failed.1,failed.2⟩
  exact (measure_mono included).trans
    (OriginalHelperAnyProfile.joint_bound Memory coins code publicData privateData dummy (target bundle) (targetOrigin bundle)
      (ConstructedGoldArithmeticCalibration.role .finalCoefficients) (target_matches bundle) (target_width bundle))

/-- Everything not yet bounded: a wrong-output witness at a horizon with a
wrong claimed accumulator, or an increment or ZeroCheck event of the source
frozen in the machine history. -/
def Residual'' (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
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
            (IncrementResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view reference ∨
              AlgebraicResidual dummy witness.ctx witness.memory execution.2 prior reached work progress computed view)

/-- Every wrong-output execution is a machine-history hash failure, an
opening case outside it, or residual. -/
theorem wrongOutput_cases (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : WrongOutput Memory bundle decoding code publicData privateData execution) :
    (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      (OpeningCase Memory bundle code publicData privateData dummy execution ∧
        ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution) ∨
      Residual'' Memory bundle decoding code publicData privateData dummy execution := by
  rcases ConstructedGoldPbsResidualWork.wrongOutput_cases Memory bundle decoding code publicData privateData dummy execution failed with
    bad | rest
  · exact Or.inl (ConstructedGoldPbsResidualWork.rootBad_root Memory bundle decoding code publicData privateData dummy execution bad)
  · obtain ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,blind | source⟩ :=
      ConstructedGoldPbsFramedResidual.residual_subset Memory bundle decoding code publicData privateData dummy execution rest
    · exact Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,Or.inl blind⟩)
    · obtain ⟨prepared,view,selected,increment | algebraic | opening⟩ := source
      · exact Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,Or.inl increment⟩⟩)
      · exact Or.inr (Or.inr ⟨fuel,witness,reference,decoded,wrong,prior,reached,work,progress,computed,
          Or.inr ⟨prepared,view,selected,Or.inr algebraic⟩⟩)
      · by_cases root : ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution
        · exact Or.inl root
        · exact Or.inr (Or.inl ⟨⟨fuel,witness,prior,reached,work,progress,computed,prepared,view,opening⟩,root⟩)

/-- Shared-hash rate plus the calibrated single-opening rate:
`1/2^159 + (17/2^141 + 1/2^255)`. -/
def rate : ENNReal := ConstructedGoldPbsResidualWork.rate + OriginalHelperJointProbability.rate

theorem rate_eq : rate = 1/(2 : ENNReal)^159 + ((17 : ENNReal)/2^141 + 1/(2 : ENNReal)^255) := rfl

theorem rate_le : rate ≤ 1/(2 : ENNReal)^136 := by
  have finite : (1 : NNReal)/2^159 + ((17 : NNReal)/2^141 + 1/2^255) ≤ 1/2^136 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr finite
  rw [rate_eq]
  simpa only [ENNReal.coe_add,ENNReal.coe_div (by positivity : (2 : NNReal)^159 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^141 ≠ 0),ENNReal.coe_div (by positivity : (2 : NNReal)^255 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^136 ≠ 0),ENNReal.coe_pow,ENNReal.coe_ofNat,ENNReal.coe_one] using cast

/-- Partial union bound: the hash and opening terms are charged to expected
specified work; no bound is claimed for the residual term. -/
theorem wrongOutput_bound'' (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution} := by
  have cover : {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ⊆
      {execution | ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
        ({execution | OpeningCase Memory bundle code publicData privateData dummy execution ∧
            ¬∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel execution} ∪
          {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution}) :=
    fun execution failed => wrongOutput_cases Memory bundle decoding code publicData privateData dummy execution failed
  apply (measure_mono cover).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    ((measure_union_le _ _).trans (add_le_add (openingCase_bound coins Memory bundle code publicData privateData dummy) le_rfl))).trans
  exact le_of_eq (by simp only [rate,ConstructedGoldPbsResidualWork.rate]; ring)

/-- The same statement at the `2^128` scale of the neighbouring work theorems. -/
theorem wrongOutput_work_128'' (coins : Measure Tape) (Memory : Type) (bundle : Bundle) (decoding : Decoding)
    (code : List Instruction) (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (2 : ENNReal)^128 * (coins.prod law) {execution | WrongOutput Memory bundle decoding code publicData privateData execution} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData / 2^8 +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution} := by
  have scale : (2 : ENNReal)^128 * rate ≤ (2^8 : ENNReal)⁻¹ := by
    have split : (2 : ENNReal)^136 = 2^128 * 2^8 := by rw [← pow_add]
    apply (mul_le_mul' le_rfl rate_le).trans
    rw [one_div,split,ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  calc
    _ ≤ (2 : ENNReal)^128 * (rate * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (coins.prod law) {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution}) :=
      mul_le_mul' le_rfl (wrongOutput_bound'' coins Memory bundle decoding code publicData privateData dummy)
    _ = ((2 : ENNReal)^128 * rate) * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution} := by
      rw [mul_add,← mul_assoc]
    _ ≤ (2^8 : ENNReal)⁻¹ * PrivateCoinByteWork.expectedWork coins code publicData privateData +
        (2 : ENNReal)^128 * (coins.prod law) {execution | Residual'' Memory bundle decoding code publicData privateData dummy execution} :=
      add_le_add (mul_le_mul' scale le_rfl) le_rfl
    _ = _ := by rw [div_eq_mul_inv,mul_comm (2^8 : ENNReal)⁻¹]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsOpeningWork
