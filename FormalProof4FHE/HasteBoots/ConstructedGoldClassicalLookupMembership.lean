module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
@[expose] public section

/-! Original active-tuple nonmembership in accepted initialized lookups is
covered by native healing agreement, actual PCS coverage, or actual original
EQ/compression/reciprocal misses. All public configuration checks are derived
from native request construction; no requests or contexts are rebuilt. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupMembership
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLookupCoveredHealing.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  NativeSharedLookupConfig.Valid (reached.requests.val.map NativeLookupRequestWire.Request.toModel) ∧
  ∀ data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helper (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared.body,
    OriginalGoldLookupMembership.Nonmember data (fun _ => 0) (run program world).run.2 →
      OriginalGoldLookupMembership.Healing data (fun _ => 0) (run program world).run.2 ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage (NativeGoldRadixProgram.lookupContext ctx reached) world
        after.prepared after.batches data.origin data.index data.job program (fun _ => 0) ∨
      OriginalGoldLookupInitial.EqualityMiss data (fun _ => 0) (run program world).run.2 ∨
      OriginalGoldLookupMembership.CompressionMiss data (fun _ => 0) (run program world).run.2 ∨
      OriginalGoldLookupMembership.ReciprocalMiss data (fun _ => 0) (run program world).run.2

theorem upgrade {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (models : ConstructedGoldClassicalLookupCoveredHealing.RadixModels bundle sourceStage helperStage original helper program ctx world reached after)
    (valid : NativeSharedLookupConfig.Valid (reached.requests.val.map NativeLookupRequestWire.Request.toModel)) :
    RadixModels bundle sourceStage helperStage original helper program ctx world reached after := by
  refine ⟨models,valid,?_⟩
  intro data bad
  exact OriginalGoldLookupMembership.detected after.prepared after.batches program data valid (fun _ => 0)
    (models.2 data.origin data.roles data.sameHelper data.index data.job) bad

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
  have valid := NativeGoldRadixRequestValidity.initialized_standard ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLookupCoveredHealing.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => upgrade ctx.bundle .coefficients .helper (Or.inl rfl) (Or.inl rfl)
      (ConstructedGoldClassicalStandardEntry.program ctx memory) _ world receipt.reached receipt.completed (models.1 receipt member) (valid.1 receipt member),
      upgrade ctx.bundle .finalCoefficients .finalHelper (Or.inr rfl) (Or.inr rfl)
        (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix reached.completed models.2 valid.2⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupMembership
