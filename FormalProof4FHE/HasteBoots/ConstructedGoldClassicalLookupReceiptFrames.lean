module
public import FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames
public import FormalProof4FHE.HasteBoots.SourceOpeningObligationLifetime
@[expose] public section

/-! Actual initialized lookups derive every accepted source receipt's framing
and response domain. Unused packets and stopped calls need no certificates. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Receipts {Memory : Type} (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (after : NativeDeferredBatchVerification.Progress Memory) : Prop :=
  NativeDeferredBatchFraming.ValidProgress ctx.tables ctx.fieldFuel after ∧ NativeDeferredBatchReceiptDomains.Domains after

private theorem lookup_completed {Memory : Type} (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (framed : Framed ctx.parent) (requests : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (registry : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21) : Receipts ctx after := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources
    (.verification (.done after)) executed
  have body := NativeGoldLookupParentExtension.prepared_body ctx single memory world prepared actual.1 requests count
  have helpers := NativeGoldHelperCheckedExtension.prepared_extension ctx single memory world prepared actual.1 helper.1 helper.2
  have small : AllocatedSourceClaimFraming.RegistrySmall ctx.registry := by
    intro slot
    exact ⟨(registry slot).1,lt_of_le_of_lt (registry slot).2 (by decide +kernel)⟩
  have claims := AllocatedSourceClaimFraming.program NativeGoldBlockCode.description.row ctx.registry small ctx.requests prepared.query
    ctx.proof.sources (NativeGoldLookupVerification.initial prepared) world
  change NativeTranscriptExtension.Extends prepared.helpers.lastAccepted
    (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1.progress.state.parent at claims
  rw [actual.2.1] at claims
  have counts := fun group => (SourceClaimGroupCardinality.collected_group_le_one ctx single batch memory world prepared sources after executed group).trans
    (by decide +kernel : 1 ≤ 2^21)
  have batches := NativeDeferredBatchCheckedFrames.program (NativeGoldLookupVerification.batchContext ctx sources)
    batch prepared.helpers.memory world (.done after) actual.2.2.1 registry counts
  exact ⟨batches.2 (NativeTranscriptFraming.of_extension framed (body.trans (helpers.trans claims))),
    NativeDeferredBatchReceiptDomains.program (NativeGoldLookupVerification.batchContext ctx sources)
      batch prepared.helpers.memory world (.done after) actual.2.2.1 registry counts⟩

private theorem radix {Memory : Type} (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (framed : Framed ctx.parent) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21) :
    Receipts (NativeGoldRadixProgram.lookupContext ctx reached) after.batches := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result executed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 129 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have registry : ∀ slot : Fin reached.assembly.registry.val.length,
      (reached.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (reached.assembly.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
    intro slot
    let value := reached.assembly.registry.val.get slot
    have member : value ∈ reached.assembly.registry.val := List.get_mem reached.assembly.registry.val slot
    change value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21
    rw [assembled.2.2.2.1] at member
    rcases List.mem_append.mp member with digit | borrow
    · have same := geometry.2.2.2.2.2 _ digit
      rw [same.1,same.2]
      exact source
    · rw [assembled.2.1] at borrow
      obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
      rw [← same]
      change ctx.input.borrow.width.val ≤ 4 ∧ ctx.input.borrow.numVariables.val ≤ 21
      rw [geometry.2.2.2.1,geometry.2.2.2.2.1]
      exact source
  have requests := NativeGoldRadixFullExtension.requests_small_bounded ctx.input.config reached.requests original.2.2.2.2.1 bits
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  have linear := NativeGoldRadixPrefixExtension.linear ctx single batch memory world reached result executed source
  have parent := NativeTranscriptFraming.of_extension framed linear
  exact lookup_completed (NativeGoldRadixProgram.lookupContext ctx reached)
    single batch reached.linear.memory world after.prepared after.sources after.batches phase parent requests
    (count.trans (by decide +kernel)) helper registry

open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∀ receipt ∈ prior.prior.radix.receipts,
      Receipts (NativeGoldRadixProgram.lookupContext
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput ctx.monomial.accumulator.radix).runtime receipt.before)
        receipt.reached) receipt.completed.batches := by
  let input := ConstructedGoldClassicalRadixEntry.loopInput ctx.monomial.accumulator.radix
  have frames := ConstructedGoldClassicalRadixFullFrames.initialized_full ctx memory world prior reached _ computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.initialized ctx.monomial.accumulator.radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix accumulator.1
  intro receipt member
  have checked := actual.2.2.2.2 receipt member
  obtain ⟨_,_,_,_,_,_,_,_,_,_,same⟩ := NativeGoldPbsRadixLoop.prepare_spec input receipt.call.half receipt.call checked.1
  have bits : receipt.call.input.config.bits.val ≤ 20 := by rw [same]; exact (by decide +kernel : 8 ≤ 20)
  have source : receipt.call.input.source.parameters.width.val ≤ 4 ∧ receipt.call.input.source.parameters.numVariables.val ≤ 21 := by
    rw [same]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .inputs,
      ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .inputs⟩
  have helper : receipt.call.input.helper.width.val ≤ 4 ∧ receipt.call.input.helper.numVariables.val ≤ 21 := by
    rw [same]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .helper,
      ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .helper⟩
  exact radix (receipt.call.context input.runtime receipt.before) ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed
    checked.2.1 checked.2.2 (frames.2 receipt member).1 bits source helper

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 →
      Receipts (NativeGoldRadixProgram.lookupContext reached.context reached.radix) reached.completed.batches := by
  intro bits
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have config := NativeGoldKeySwitchLookupFrames.original_config (nativeContext ctx prior) reached.product reached.context native.context
  have framed : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product ctx memory world prior reached work progress computed
  have smallBits : reached.context.input.config.bits.val ≤ 20 := by rw [config.1]; exact bits
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle (NativeGoldPbsParameters.stages 14),
      ClassicalGoldParameterBounds.stage_arity original.bundle (NativeGoldPbsParameters.stages 14)⟩
  have helper : reached.context.input.helper.width.val ≤ 4 ∧ reached.context.input.helper.numVariables.val ≤ 21 := by
    rw [context.2.2.2.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle (NativeGoldPbsParameters.stages 16),
      ClassicalGoldParameterBounds.stage_arity original.bundle (NativeGoldPbsParameters.stages 16)⟩
  exact radix reached.context original.single original.batch reached.product.progress.memory world reached.radix reached.lookup reached.completed
    native.radix native.completed framed smallBits source helper

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      Receipts (NativeGoldRadixProgram.lookupContext
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        receipt.reached) receipt.completed.batches) ∧
      Receipts (NativeGoldRadixProgram.lookupContext reached.context reached.radix) reached.completed.batches := by
  exact ⟨initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed,
    initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed (by change 5 ≤ 20; decide +kernel)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
