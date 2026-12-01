module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues
@[expose] public section

/-! Initialized terminal values use original sources at their actual causal
first-read histories. Only the existing whole-program bad events are combined. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst
open NativeGoldRadixProgram (lookupContext)
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeScalarSource (Original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Bad {A : Type} (program : Program A) (world : World) : Prop :=
  NativeRootFamilyLifetime.Bad (fun _ => 0) (run program world).run.2 ∨ NativeLookupContextAtFirst.Bad program world

def RadixValuesAtFirst {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : Original stage)
    (program : Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst bundle stage original program world (fun _ => 0)
    (lookupContext ctx reached) after.prepared after.batches

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts,
          RadixValuesAtFirst ctx.bundle .coefficients (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
            (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
            world receipt.reached receipt.completed) ∧
        RadixValuesAtFirst ctx.bundle .finalCoefficients (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          reached.context world reached.radix reached.completed) ∨
      Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have values := ConstructedGoldClassicalScalarValues.initialized_standard ctx memory world prior reached work progress computed
  have selected := ConstructedGoldClassicalLookupDecoderCut.initialized_standard ctx memory world prior reached work progress computed budget
  rcases values with values | hashBad
  · rcases selected with cuts | orderBad
    · left
      constructor
      · intro receipt member
        exact OriginalGoldLookupScalarValuesAtFirst.upgrade ctx.bundle .coefficients (Or.inl rfl)
          (ConstructedGoldClassicalStandardEntry.program ctx memory) world (fun _ => 0)
          (lookupContext (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
            (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before) receipt.reached)
          receipt.completed.prepared receipt.completed.batches (cuts.1 receipt member) (values.1 receipt member)
      · exact OriginalGoldLookupScalarValuesAtFirst.upgrade ctx.bundle .finalCoefficients (Or.inr rfl)
          (ConstructedGoldClassicalStandardEntry.program ctx memory) world (fun _ => 0)
          (lookupContext reached.context reached.radix) reached.completed.prepared reached.completed.batches cuts.2 values.2
    · exact Or.inr (Or.inr orderBad)
  · exact Or.inr (Or.inl hashBad)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst
