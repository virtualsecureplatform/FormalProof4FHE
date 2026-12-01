module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
@[expose] public section

/-! Initialized native linear checks close the semantic reconstruction branch
of canonical-digit failure. The remaining error is an actual original query
compression miss or one of the existing actual PCS/lookup events. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearCompression
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized_checked {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      OriginalGoldLinearCompression.Checked ctx.bundle .coefficients
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        receipt.reached) ∧
    OriginalGoldLinearCompression.Checked ctx.bundle .finalCoefficients reached.context reached.radix := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have roles := ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have facts := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  refine ⟨?_,OriginalGoldLinearCompression.checked ctx.bundle .finalCoefficients reached.context world reached.radix
    radix.ntt.single radix.ntt.batch reached.product.progress.memory reached.lookup native.radix roles.2⟩
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact OriginalGoldLinearCompression.checked ctx.bundle .coefficients
    (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before) world receipt.reached
    radix.ntt.single radix.ntt.batch receipt.memory receipt.lookup checked.2.1 (roles.1 receipt member)

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLinearValues.RadixModels bundle sourceStage helperStage original helper program ctx single world reached after ∧
  OriginalGoldLinearCompression.Checked bundle sourceStage ctx reached

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts,
        RadixModels ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single world receipt.reached receipt.completed) ∧
        RadixModels ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          reached.context (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single world reached.radix reached.completed) ∨
      ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have checks := initialized_checked ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLinearValues.initialized_models ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,checks.1 receipt member⟩,⟨models.2,checks.2⟩⟩
  · exact Or.inr bad

theorem digit_detected {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (models : RadixModels bundle sourceStage helperStage original helper program ctx single world reached after)
    (common : OriginalGoldLinearValues.Common bundle sourceStage program (fun _ => 0)
      (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single world reached.linearWork reached.linear)
    (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (ClassicalGoldRoleBundle.parameters bundle sourceStage))
    (sameHelper : (NativeGoldRadixProgram.lookupContext ctx reached).helper = ClassicalGoldRoleBundle.parameters bundle helperStage)
    (cell : MatrixFold.Cube after.prepared.body.sourceVariables) (lane : Fin (3+origin.padding))
    (active : lane.val+(3+origin.padding)*(FlatMatrixFold.index _ cell).val < ctx.input.config.logicalLength.val)
    (digit : Fin reached.bound.geometry.digits.val)
    (wrong : (OriginalGoldRadixSources.tables bundle sourceStage ctx origin roles models.1.1.2.1.1 (fun _ => 0)
        (run program world).run.2 (DecompositionLinear.digit digit) cell lane).val ≠
      (OriginalGoldRadixSources.tables bundle sourceStage ctx origin roles models.1.1.2.1.1 (fun _ => 0)
        (run program world).run.2 DecompositionLinear.input cell lane).val /
        (NativeGoldPbsDigits.radix ctx.input.config.bits)^digit.val % NativeGoldPbsDigits.radix ctx.input.config.bits) :
    OriginalGoldLinearCompression.Miss bundle sourceStage ctx world reached models.1.1.2.1.1 program (fun _ => 0) single common ∨
    OriginalGoldLinearCompression.Covered bundle sourceStage ctx world reached program (fun _ => 0) single ∨
    ∃ index, ∃ job : LookupExecutionJob.Job origin index,
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      ConstructedGoldClassicalRadixSources.LookupFailure program after
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helper
          (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body) := by
  rcases ConstructedGoldClassicalRadixSources.digit_detected bundle sourceStage helperStage original helper program ctx world reached after
    models.1.1 origin roles sameHelper cell lane active digit wrong with linear | lookup
  · rcases OriginalGoldLinearCompression.relation_failure_body bundle sourceStage ctx world reached models.1.1.2.1.1 program (fun _ => 0) single
        common models.2 origin roles linear with miss | covered
    · exact Or.inl miss
    · exact Or.inr (Or.inl covered)
  · exact Or.inr (Or.inr lookup)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearCompression
