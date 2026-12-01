module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
@[expose] public section

/-! Original initialized radix calls extend their parents through completed
linear verification. The first call's parent is the actual framed NTT
continuation of a full PBS run reaching final key switch. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixLinearFrames
open ConstructedGoldClassicalRadixEntry (Context loopInput program)
open NativeGoldPbsRadixLoop (Receipt Progress)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    ∀ receipt ∈ progress.receipts, Extends receipt.before receipt.reached.linear.parent ∧
      (Framed receipt.before → Framed receipt.reached.linear.parent) := by
  have facts := ConstructedGoldClassicalRadixEntry.initialized ctx memory world prior shape ntt progress computed
  have sources := ConstructedGoldClassicalRadixEntry.initialized_sources ctx memory world prior shape ntt progress computed
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  have source : receipt.call.input.source.parameters.width.val ≤ 4 ∧ receipt.call.input.source.parameters.numVariables.val ≤ 21 := by
    rw [(sources receipt member).1]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.ntt.bundle .inputs,ClassicalGoldParameterBounds.stage_arity ctx.ntt.bundle .inputs⟩
  have extension := NativeGoldRadixPrefixExtension.linear (receipt.call.context (loopInput ctx).runtime receipt.before)
    ctx.ntt.single ctx.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.2.1 source
  exact ⟨extension,fun framed => NativeTranscriptFraming.of_extension framed extension⟩

private theorem receipt_suffix {Memory : Type} {input : NativeGoldPbsRadixLoop.Input}
    {single : NativeGoldPcsProgram.Scheduler Memory} {batch : NativeGoldBatchPcsProgram.Scheduler Memory}
    {world : World} {half count : ℕ} {before : Progress Memory} {result : NativeGoldPbsRadixLoop.Result Memory}
    {log : List NativeTranscript.Observation} (trace : NativeGoldPbsRadixLoop.Trace input single batch world half count before result log) :
    ∀ after, result = .done after → ∃ suffix, after.receipts = before.receipts++suffix := by
  induction trace with
  | done half before => intro after same; cases same; exact ⟨[],by rw [List.append_nil]⟩
  | unavailable => intro after impossible; cases impossible
  | stopped => intro after impossible; cases impossible
  | passed half count before next call outcome observed result later prepared executed advanced tail ih =>
      intro after done
      obtain ⟨suffix,same⟩ := ih after done
      obtain ⟨_,_,_,_,_,nextAt⟩ := NativeGoldPbsRadixLoop.advance_spec before call outcome next advanced
      rw [nextAt] at same
      exact ⟨_++suffix,by simpa only [List.append_assoc] using same⟩

private theorem first_receipt {Memory : Type} {input : NativeGoldPbsRadixLoop.Input}
    {single : NativeGoldPcsProgram.Scheduler Memory} {batch : NativeGoldBatchPcsProgram.Scheduler Memory}
    {world : World} {half count : ℕ} {before : Progress Memory} {result : NativeGoldPbsRadixLoop.Result Memory}
    {log : List NativeTranscript.Observation} (trace : NativeGoldPbsRadixLoop.Trace input single batch world half (count+1) before result log)
    (after : Progress Memory) (done : result = .done after) :
    ∃ receipt ∈ after.receipts, receipt.before = before.parent ∧ receipt.memory = before.memory := by
  cases trace with
  | unavailable => cases done
  | stopped => cases done
  | passed half count before next call outcome observed result later prepared executed advanced tail =>
      obtain ⟨reached,lookup,completed,_,_,nextAt⟩ := NativeGoldPbsRadixLoop.advance_spec before call outcome next advanced
      obtain ⟨suffix,same⟩ := receipt_suffix tail after done
      refine ⟨⟨call,before.parent,before.memory,reached,lookup,completed⟩,?_,rfl,rfl⟩
      rw [same,nextAt]
      simp

theorem initialized_first {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    ∃ receipt ∈ prior.prior.radix.receipts, Framed receipt.before ∧ Framed receipt.reached.linear.parent := by
  have frames := ConstructedGoldClassicalInitialFrames.initialized ctx memory world prior reached result computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin ctx.monomial.accumulator.radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have trace := NativeGoldPbsRadixLoop.loop_trace (loopInput ctx.monomial.accumulator.radix)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  obtain ⟨receipt,member,parentAt,_⟩ := first_receipt trace prior.prior.radix radix.2
  have before : Framed receipt.before := by rw [parentAt]; exact frames.2.2.2
  have extension := initialized ctx.monomial.accumulator.radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix accumulator.1 receipt member
  exact ⟨receipt,member,before,extension.2 before⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixLinearFrames
