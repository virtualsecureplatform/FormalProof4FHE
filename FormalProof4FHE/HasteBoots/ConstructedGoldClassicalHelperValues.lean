module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst
@[expose] public section

/-! Initialized original helper sums have actual terminal-value or PCS-event
witnesses. Full parameters, native receipts and all scheduler histories come
from the accepted initialized run, without supplied framing certificates. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldRadixProgram (lookupContext)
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

def RadixValues {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  OriginalGoldLookupHelperValues.Values bundle stage helper (lookupContext ctx reached) world after.prepared program (fun _ => 0)

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∀ receipt ∈ prior.prior.radix.receipts,
      RadixValues ctx.monomial.accumulator.radix.ntt.bundle .helper (Or.inl rfl) (program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput ctx.monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached receipt.completed := by
  intro receipt member
  let radix := ctx.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have frames := ConstructedGoldClassicalRadixFullFrames.initialized_full ctx memory world prior reached _ computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have loopLog : (run (ConstructedGoldClassicalRadixEntry.tailProgram radix prior.prior.ntt) world).run.2.Sublist
      (run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.2 := by
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
      ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,same⟩ := NativeGoldPbsRadixLoop.prepare_spec input receipt.call.half receipt.call checked.1.1
    have bits : receipt.call.input.config.bits.val ≤ 20 := by rw [same]; exact (by decide +kernel : 8 ≤ 20)
    have source : receipt.call.input.source.parameters.width.val ≤ 4 ∧ receipt.call.input.source.parameters.numVariables.val ≤ 21 := by
      rw [same]
      exact ⟨ClassicalGoldParameterBounds.stage_width radix.ntt.bundle .inputs,ClassicalGoldParameterBounds.stage_arity radix.ntt.bundle .inputs⟩
    exact OriginalGoldLookupHelperValues.radix radix.ntt.bundle .helper (Or.inl rfl) (fun _ => 0) (program ctx memory)
      (receipt.call.context input.runtime receipt.before) radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed
      checked.1.2.1 checked.1.2.2 (checked.2.trans (loopLog.trans (radix_observed ctx memory world)))
      (by rw [same]; rfl) (frames.2 receipt member).1 bits source

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 →
      RadixValues ctx.monomial.accumulator.radix.ntt.bundle .finalHelper (Or.inr rfl) (program ctx memory)
        reached.context world reached.radix reached.completed := by
  intro bound
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have config := NativeGoldKeySwitchLookupFrames.original_config (nativeContext ctx prior) reached.product reached.context native.context
  have parent : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product ctx memory world prior reached work progress computed
  have bits : reached.context.input.config.bits.val ≤ 20 := by rw [config.1]; exact bound
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle (NativeGoldPbsParameters.stages 14),
      ClassicalGoldParameterBounds.stage_arity original.bundle (NativeGoldPbsParameters.stages 14)⟩
  exact OriginalGoldLookupHelperValues.radix original.bundle .finalHelper (Or.inr rfl) (fun _ => 0) (program ctx memory)
    reached.context original.single original.batch reached.product.progress.memory world reached.radix reached.lookup reached.completed
    native.radix native.completed (native_radix_observed ctx memory world prior reached work progress computed)
    (by rw [context.2.2.2.2.1]; rfl) parent bits source

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      RadixValues ctx.bundle .helper (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached receipt.completed) ∧
    RadixValues ctx.bundle .finalHelper (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
      reached.context world reached.radix reached.completed := by
  exact ⟨initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed,
    initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed (by change 5 ≤ 20; decide +kernel)⟩

def RadixValuesAtFirst {A Memory : Type} (bundle : Bundle) (stage : Stage) (helper : roleIndex stage = 1 ∨ roleIndex stage = 3)
    (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (after : NativeGoldRadixProgram.Completed Memory) : Prop :=
  OriginalGoldLookupHelperValues.ValuesAtFirst bundle stage helper (lookupContext ctx reached) world after.prepared program (fun _ => 0)

theorem initialized_standard_at_first {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts,
        RadixValuesAtFirst ctx.bundle .helper (Or.inl rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
          world receipt.reached receipt.completed) ∧
        RadixValuesAtFirst ctx.bundle .finalHelper (Or.inr rfl) (ConstructedGoldClassicalStandardEntry.program ctx memory)
          reached.context world reached.radix reached.completed) ∨
      NativeLookupContextAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have values := initialized_standard ctx memory world prior reached work progress computed
  rcases ConstructedGoldClassicalHelperAtFirst.initialized_standard ctx memory world prior reached work progress computed budget with cuts | bad
  · exact Or.inl ⟨fun receipt member => OriginalGoldLookupHelperValues.upgrade ctx.bundle .helper (Or.inl rfl) _ world _ _ _
        (cuts.1 receipt member) (values.1 receipt member),
      OriginalGoldLookupHelperValues.upgrade ctx.bundle .finalHelper (Or.inr rfl) _ world _ _ _ cuts.2 values.2⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues
