module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues
@[expose] public section

/-! Actual initialized contexts supply original factor factories and their
native grammar degree bounds. One whole-program exception is shared across
all lookups. Public metadata measurability and probability/work composition
remain separate; these are same-world decoder-history identities. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupFactors
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  OriginalGoldLookupFactorCuts.Models bundle sourceStage helperStage original helper (NativeGoldRadixProgram.lookupContext ctx reached)
    world after.prepared after.batches program (fun _ => 0)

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
  have sources := ConstructedGoldClassicalScalarValuesAtFirst.initialized_standard ctx memory world prior reached work progress computed budget
  have helpers := ConstructedGoldClassicalHelperValues.initialized_standard_at_first ctx memory world prior reached work progress computed budget
  have roles := ConstructedGoldClassicalLookupSourceRoles.initialized_standard ctx memory world prior reached work progress computed
  rcases sources with sourceValues | bad
  · rcases helpers with helperValues | bad
    · exact Or.inl ⟨fun receipt member => OriginalGoldLookupFactorCuts.models ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl)
        _ world _ _ _ _ (roles.1 receipt member) (sourceValues.1 receipt member) (helperValues.1 receipt member),
        OriginalGoldLookupFactorCuts.models ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl)
          _ world _ _ _ _ roles.2 sourceValues.2 helperValues.2⟩
    · exact Or.inr (Or.inr bad)
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupFactors
