module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupMembership
@[expose] public section

/-! Initialized original lookup membership models retain the native radix
comparison dictionary and actual job coverage for every limb. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLookupMembership.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  NativeGoldRadixComparisonOrigin.Covered ctx world reached after.prepared.body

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
  have dictionaries := NativeGoldRadixComparisonOrigin.initialized_standard ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLookupMembership.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,dictionaries.1 receipt member⟩,
      ⟨models.2,dictionaries.2⟩⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison
