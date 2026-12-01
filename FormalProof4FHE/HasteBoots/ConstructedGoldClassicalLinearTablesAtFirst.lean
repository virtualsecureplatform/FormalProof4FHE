module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearCompression
@[expose] public section

/-! Both initialized linear source families retain the full original allocated
PP, cached parameter preimage, original slots and original decoder tables at
every actual reader cut. The preceding models retain exactly their existing
one whole-program bad event; no new security certificate is supplied. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def RadixCuts {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : Program A)
    (ctx : NativeGoldRadixProgram.Context) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) : Prop :=
  OriginalGoldLinearContextCuts.AtFirst program bundle stage
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (((∀ receipt ∈ prior.prior.radix.receipts,
      RadixCuts ctx.bundle .coefficients (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached) ∧
      RadixCuts ctx.bundle .finalCoefficients (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix) ∨
      ConstructedGoldClassicalScalarValuesAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  have roles := ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLinearContextCuts.initialized_standard ctx memory world prior reached work progress computed with cuts | bad
  · exact Or.inl ⟨fun receipt member => OriginalGoldLinearContextCuts.upgrade _ _ _ _ _ _ (cuts.1 receipt member) (roles.1 receipt member),
      OriginalGoldLinearContextCuts.upgrade _ _ _ _ _ _ cuts.2 roles.2⟩
  · exact Or.inr (Or.inr (Or.inr bad))

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLinearCompression.RadixModels bundle sourceStage helperStage original helper program ctx single world reached after ∧
  RadixCuts bundle sourceStage program ctx world reached

theorem initialized_models {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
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
  rcases initialized_standard ctx memory world prior reached work progress computed with cuts | bad
  · rcases ConstructedGoldClassicalLinearCompression.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
    · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,cuts.1 receipt member⟩,⟨models.2,cuts.2⟩⟩
    · exact Or.inr bad
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst
