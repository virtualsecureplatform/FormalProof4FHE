module
public import FormalProof4FHE.HasteBoots.OriginalGoldRadixSources
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison
@[expose] public section

/-! Initialized radix sources retain the original input as well as every
comparison source, with full original parameter-object identities. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources
open ClassicalGoldRoleBundle (Bundle Stage roleIndex parameters)
open ConstructedGoldClassicalLookupSourceRoles (Uniform)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem linear_uniform {Memory : Type} {ctx : NativeGoldRadixProgram.Context} {reached : NativeGoldRadixProgram.Reached Memory}
    (spec : NativeGoldRadixLayout.Spec ctx reached) (pp : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (registry : Uniform reached.assembly.registry pp) (input : ctx.input.source.parameters = pp) :
    Uniform reached.assembly.linear pp := by
  intro source member
  rw [spec.linear,List.mem_cons] at member
  rcases member with same | present
  · subst source
    exact input
  · exact registry source present

theorem initialized_roles {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      Uniform receipt.reached.assembly.linear (parameters ctx.bundle .coefficients)) ∧
    Uniform reached.radix.assembly.linear (parameters ctx.bundle .finalCoefficients) := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have layouts := NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have sources := ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    reached.product reached.context native.context
  refine ⟨?_,linear_uniform layouts.2.1 _ roles.2 context.2.1⟩
  intro receipt member
  exact linear_uniform (layouts.1 receipt member).1 _ (roles.1 receipt member) (sources receipt member).1

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalRadixComparison.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  NativeGoldRadixLayout.Facts ctx reached ∧ Uniform reached.assembly.linear (parameters bundle sourceStage)

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts,
        RadixModels ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          world receipt.reached receipt.completed) ∧
        RadixModels ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          reached.context world reached.radix reached.completed) ∨
      ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have layouts := NativeGoldRadixLayout.initialized_standard ctx memory world prior reached work progress computed
  have roles := initialized_roles ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalRadixComparison.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,layouts.1 receipt member,roles.1 receipt member⟩,
      ⟨models.2,layouts.2,roles.2⟩⟩
  · exact Or.inr bad

def LookupFailure {A Memory : Type} {bundle : Bundle} {sourceStage helperStage : Stage}
    {helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3}
    (program : OracleProgram.Program A) {ctx : NativeGoldRadixProgram.Context} {world : World}
    {reached : NativeGoldRadixProgram.Reached Memory} (after : NativeGoldRadixProgram.Completed Memory)
    (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helper
      (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body) : Prop :=
  OriginalGoldLookupMembership.Healing data (fun _ => 0) (run program world).run.2 ∨
  OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage (NativeGoldRadixProgram.lookupContext ctx reached) world
    after.prepared after.batches data.origin data.index data.job program (fun _ => 0) ∨
  OriginalGoldLookupInitial.EqualityMiss data (fun _ => 0) (run program world).run.2 ∨
  OriginalGoldLookupMembership.CompressionMiss data (fun _ => 0) (run program world).run.2 ∨
  OriginalGoldLookupMembership.ReciprocalMiss data (fun _ => 0) (run program world).run.2

theorem digit_detected {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (models : RadixModels bundle sourceStage helperStage original helper program ctx world reached after)
    (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body)
    (roles : Uniform reached.assembly.registry (parameters bundle sourceStage))
    (sameHelper : (NativeGoldRadixProgram.lookupContext ctx reached).helper = parameters bundle helperStage)
    (cell : MatrixFold.Cube after.prepared.body.sourceVariables) (lane : Fin (3+origin.padding))
    (active : lane.val+(3+origin.padding)*(FlatMatrixFold.index _ cell).val < ctx.input.config.logicalLength.val)
    (digit : Fin reached.bound.geometry.digits.val)
    (wrong : (OriginalGoldRadixSources.tables bundle sourceStage ctx origin roles models.2.1.1 (fun _ => 0)
        (run program world).run.2 (DecompositionLinear.digit digit) cell lane).val ≠
      (OriginalGoldRadixSources.tables bundle sourceStage ctx origin roles models.2.1.1 (fun _ => 0)
        (run program world).run.2 DecompositionLinear.input cell lane).val /
        (NativeGoldPbsDigits.radix ctx.input.config.bits)^digit.val % NativeGoldPbsDigits.radix ctx.input.config.bits) :
    ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : NativeFields.Goldilocks)
      (OriginalGoldRadixSources.tables bundle sourceStage ctx origin roles models.2.1.1 (fun _ => 0) (run program world).run.2) ∨
    ∃ index, ∃ job : LookupExecutionJob.Job origin index,
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      LookupFailure program after (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helper
        (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body) := by
  rcases OriginalGoldRadixSources.digit_failure bundle sourceStage ctx origin roles models.2.1.1 helper sameHelper models.1.2
      (fun _ => 0) (run program world).run.2 cell lane active digit wrong with linear | bad
  · exact Or.inl linear
  · obtain ⟨index,job,repetition,nonmember⟩ := bad
    exact Or.inr ⟨index,job,repetition,models.1.1.2.2 ⟨origin,roles,sameHelper,index,job⟩ nonmember⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources
