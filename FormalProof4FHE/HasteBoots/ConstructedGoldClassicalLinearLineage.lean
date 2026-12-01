module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews
@[expose] public section

/-! Both actual initialized original radix families inherit chronological
linear receipt coverage. The existing receipt event is tested at every
original later-phase first read; no assumed first-read ordering is used. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptFraming (Framed)
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open InputIndexedOracle (World)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

def RadixLineage {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldRadixProgram.Context) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) : Prop :=
  NativeGoldLinearProgramLineage.Facts program
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) world reached.linearWork

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      RadixLineage (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
          (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached) ∧
    RadixLineage (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context world reached.radix := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have views := ConstructedGoldClassicalLinearViews.initialized_standard ctx memory world prior reached work progress computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext original prior) radix.ntt.single radix.ntt.batch prior.progress.memory
    world reached _ keySwitch.2
  refine ⟨?_,NativeGoldLinearProgramLineage.radix
    (ConstructedGoldClassicalStandardEntry.program ctx memory) reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix views.2⟩
  intro receipt member
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · exact NativeGoldLinearProgramLineage.radix (ConstructedGoldClassicalStandardEntry.program ctx memory)
      (receipt.call.context input.runtime receipt.before) radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup
      checked.1.2.1 (views.1 receipt member)

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalLinearViews.RadixModels bundle sourceStage helperStage original helper program ctx single world reached after ∧
  RadixLineage program ctx world reached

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
  rcases ConstructedGoldClassicalLinearViews.initialized_models ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,views.1 receipt member⟩,⟨models.2,views.2⟩⟩
  · exact Or.inr bad


def Unnamed {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World) : Prop :=
  ∃ (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory),
    (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))) ∧
    ((∃ receipt ∈ prior.prior.radix.receipts,
      NativeGoldLinearProgramLineage.Unnamed (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (NativeGoldRadixProgram.linearContext
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput
            (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          receipt.reached.assembly receipt.reached.relations) world receipt.reached.linearWork) ∨
      NativeGoldLinearProgramLineage.Unnamed (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations) world reached.radix.linearWork)

theorem unnamed_subset {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) :
    {world | Unnamed ctx memory world} ⊆ {world | ProgramReceiptCoverage.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world} := by
  rintro world ⟨prior,reached,work,progress,computed,missing⟩
  have facts := initialized_standard ctx memory world prior reached work progress computed
  rcases missing with ⟨receipt,member,missing⟩ | missing
  · exact NativeGoldLinearProgramLineage.covers _ _ world _ (facts.1 receipt member) missing
  · exact NativeGoldLinearProgramLineage.covers _ _ world _ facts.2 missing

theorem unnamed_le {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) :
    InputIndexedOracle.law {world | Unnamed ctx memory world} ≤
      ∫⁻ world, ProgramReceiptCoverage.totalCharge (ConstructedGoldClassicalStandardEntry.program ctx memory) world ∂InputIndexedOracle.law :=
  (MeasureTheory.measure_mono (unnamed_subset ctx memory)).trans (ProgramReceiptCoverage.bad_le _)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage
