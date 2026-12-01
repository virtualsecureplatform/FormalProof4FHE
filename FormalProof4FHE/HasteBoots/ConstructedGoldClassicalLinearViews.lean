module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst
@[expose] public section

/-! Both initialized radix families derive literal current linear bindings
and original phase ordinals from every native pending input. These views
join the preceding original PP/decoder models under the same global event;
no framing, parsing, sampler-order or source-view certificate is supplied. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptFraming (Framed)
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def RadixViews {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldRadixProgram.Context) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) : Prop :=
  NativeGoldLinearProgramViews.Views program
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      RadixViews (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached) ∧
    RadixViews (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have frames := ConstructedGoldClassicalRadixFullFrames.initialized_full original memory world prior reached _ computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext original prior) radix.ntt.single radix.ntt.batch prior.progress.memory
    world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext original prior) reached.product reached.context native.context
  have parent : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product original memory world prior reached work progress computed
  refine ⟨?_,NativeGoldLinearProgramViews.radix
    (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix parent⟩
  intro receipt member
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · exact NativeGoldLinearProgramViews.radix (ConstructedGoldClassicalStandardEntry.program ctx memory)
      (receipt.call.context input.runtime receipt.before) radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup
      checked.1.2.1 (frames.2 receipt member).1

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLinearTablesAtFirst.RadixModels bundle sourceStage helperStage original helper program ctx single world reached after ∧
  RadixViews program ctx world reached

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
  have views := initialized_standard ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalLinearTablesAtFirst.initialized_models ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,views.1 receipt member⟩,⟨models.2,views.2⟩⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews
