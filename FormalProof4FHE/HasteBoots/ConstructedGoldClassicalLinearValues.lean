module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources
@[expose] public section

/-! Both initialized radix families derive original source-fold values and
actual PCS alternatives from their accepted linear calls, without supplied
framing, history, receipt, query or source-identity certificates. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem radix_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) :
    (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
  have first : (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2 := by
    simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have second : (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 := by
    simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have third : (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
    simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact first.trans (second.trans third)

private theorem key_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

private theorem native_radix_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldRadixProgram.program reached.context ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch
      reached.product.progress.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) original.single original.batch
    prior.progress.memory world reached _ actual.2
  have included : (run (NativeGoldRadixProgram.program reached.context original.single original.batch reached.product.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) original.single original.batch prior.progress.memory) world).run.2 := by
    rw [native]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  exact included.trans (key_observed ctx memory world prior reached work progress computed)

def RadixValues {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : OracleProgram.Program A)
    (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) : Prop :=
  OriginalGoldLinearValues.Values bundle stage program (fun _ => 0)
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single world reached.linearWork reached.linear ∧
  Nonempty (OriginalGoldLinearValues.Common bundle stage program (fun _ => 0)
    (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single world reached.linearWork reached.linear)

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      RadixValues ctx.bundle .coefficients (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single world receipt.reached) ∧
    RadixValues ctx.bundle .finalCoefficients (ConstructedGoldClassicalStandardEntry.program ctx memory)
      reached.context (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix.ntt.single world reached.radix := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have roles := ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed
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
  refine ⟨?_,OriginalGoldLinearValues.radix ctx.bundle .finalCoefficients (Or.inr rfl)
    (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0) reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix roles.2 parent (native_radix_observed original memory world prior reached work progress computed)⟩
  intro receipt member
  have loopLog : (run (ConstructedGoldClassicalRadixEntry.tailProgram radix prior.prior.ntt) world).run.2.Sublist
      (run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.2 := by
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
      ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · exact OriginalGoldLinearValues.radix ctx.bundle .coefficients (Or.inl rfl)
      (ConstructedGoldClassicalStandardEntry.program ctx memory) (fun _ => 0) (receipt.call.context input.runtime receipt.before)
      radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.1.2.1 (roles.1 receipt member)
      (frames.2 receipt member).1 (checked.2.trans (loopLog.trans (radix_observed original memory world)))

def RadixModels {A Memory : Type} (bundle : Bundle) (sourceStage helperStage : Stage)
    (original : ConstructedGoldNativeScalarSource.Original sourceStage) (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  ConstructedGoldClassicalRadixSources.RadixModels bundle sourceStage helperStage original helper program ctx world reached after ∧
  RadixValues bundle sourceStage program ctx single world reached

theorem initialized_models {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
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
  have values := initialized_standard ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalRadixSources.initialized_standard ctx memory world prior reached work progress computed budget with models | bad
  · exact Or.inl ⟨fun receipt member => ⟨models.1 receipt member,values.1 receipt member⟩,⟨models.2,values.2⟩⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues
