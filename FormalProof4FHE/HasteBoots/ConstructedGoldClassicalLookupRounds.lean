module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupFactors
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots
@[expose] public section

/-! Original factor models and actual producing scalar prefixes for every
lookup in the accepted initialized execution. The existing exception is shared. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLookupFactors.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  OriginalGoldLookupRoundPrefix.Rounds (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body

theorem initialized_rounds {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      OriginalGoldLookupRoundPrefix.Rounds
        (NativeGoldRadixProgram.lookupContext
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          receipt.reached) world receipt.completed.prepared.body) ∧
    OriginalGoldLookupRoundPrefix.Rounds (NativeGoldRadixProgram.lookupContext reached.context reached.radix) world reached.completed.prepared.body := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have facts := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  refine ⟨?_,OriginalGoldLookupRoundPrefix.radix reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup reached.completed native.radix native.completed⟩
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact OriginalGoldLookupRoundPrefix.radix
    (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before)
    radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed checked.2.1 checked.2.2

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
  have rounds := initialized_rounds ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLookupFactors.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,rounds.1 receipt member⟩,⟨models.2,rounds.2⟩⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds
