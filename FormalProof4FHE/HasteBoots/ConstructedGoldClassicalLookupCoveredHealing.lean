module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupHealing
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing
@[expose] public section

/-! Accepted initialized original lookups supply healing agreements or their
original source/helper PCS coverage. One existing whole-program exception is shared. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLookupHealing.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  ∀ (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform (NativeGoldRadixProgram.lookupContext ctx reached).registry (ClassicalGoldRoleBundle.parameters bundle sourceStage))
    (sameHelper : (NativeGoldRadixProgram.lookupContext ctx reached).helper = ClassicalGoldRoleBundle.parameters bundle helperStage)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index),
      OriginalGoldLookupCoveredHealing.Consequences bundle sourceStage helperStage helper
        (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared after.batches origin roles sameHelper index job (fun _ => 0) program

theorem upgrade {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (models : ConstructedGoldClassicalLookupHealing.RadixModels bundle sourceStage helperStage original helper program ctx world reached after) :
    RadixModels bundle sourceStage helperStage original helper program ctx world reached after := by
  refine ⟨models,?_⟩
  intro origin roles sameHelper index job
  exact OriginalGoldLookupCoveredHealing.consequences bundle sourceStage helperStage original helper
    (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared after.batches origin roles sameHelper index job (fun _ => 0) program models.1.2.1 models.1.1.1 models.1.1.2.1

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
  rcases ConstructedGoldClassicalLookupHealing.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => upgrade ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl)
      (ConstructedGoldClassicalStandardEntry.program ctx memory) _ world receipt.reached receipt.completed (models.1 receipt member),
      upgrade ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl)
        (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix reached.completed models.2⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing
