module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
@[expose] public section

/-! All three original shared lookup children inherit checked framing from
complete initialized PBS execution. Numeric conditions remain explicit for
the original trusted repetition fields; the native one-repetition instance
lies within these bounds. No source, proof-byte or framing certificate enters. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeLookupChildCheckedFraming (FramedBody)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.repetitions.val ≤ 2^14 →
      ∀ receipt ∈ prior.prior.radix.receipts, FramedBody receipt.completed.prepared.body := by
  intro budget receipt member
  let radix := ctx.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  rcases (trace.receipts prior.prior.radix actual.2).2 receipt member with old | checked
  · cases old
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,same⟩ := NativeGoldPbsRadixLoop.prepare_spec input receipt.call.half receipt.call checked.1.1
    have repetitions : receipt.call.input.config.repetitions.val ≤ 2^14 := by rw [same]; exact budget
    have width : receipt.call.input.source.parameters.width.val ≤ 4 := by
      rw [same]
      exact ClassicalGoldParameterBounds.stage_width radix.ntt.bundle .inputs
    exact NativeGoldRadixChildFrames.completed (receipt.call.context input.runtime receipt.before)
      radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed
      checked.1.2.1 checked.1.2.2 repetitions width

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.repetitions.val ≤ 2^14 →
      FramedBody reached.completed.prepared.body := by
  intro budget
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have config := NativeGoldKeySwitchLookupFrames.original_config (nativeContext ctx prior) reached.product reached.context native.context
  have repetitions : reached.context.input.config.repetitions.val ≤ 2^14 := by rw [config.2.2]; exact budget
  have width : reached.context.input.source.parameters.width.val ≤ 4 := by
    rw [context.2.1]
    exact ClassicalGoldParameterBounds.stage_width original.bundle (NativeGoldPbsParameters.stages 14)
  exact NativeGoldRadixChildFrames.completed reached.context original.single original.batch reached.product.progress.memory world
    reached.radix reached.lookup reached.completed native.radix native.completed repetitions width

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    NativeTranscriptFraming.Framed progress.parent ∧
      ((ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
        FramedBody reached.completed.prepared.body ∧
          ∀ receipt ∈ prior.prior.radix.receipts, FramedBody receipt.completed.prepared.body) := by
  refine ⟨ConstructedGoldClassicalStandardEntry.initialized_full ctx memory world prior reached work progress computed,?_⟩
  intro budget
  exact ⟨initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed budget.2,
    initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed budget.1⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames
