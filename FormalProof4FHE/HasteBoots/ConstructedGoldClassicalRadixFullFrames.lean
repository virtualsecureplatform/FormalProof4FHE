module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalInitialFrames
@[expose] public section

/-! Both original initialized radix halves preserve the retained parent.
Every actual receipt's incoming, linear and completed lookup parents are
framed from the real NTT continuation, including the second call's input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames
open ConstructedGoldClassicalRadixEntry (Context loopInput program)
open NativeGoldPbsRadixLoop (Input Call Progress Result Receipt Trace)
open NativeGoldPbsParameters (retained)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem call_bounds {Memory : Type} (ctx : Context Memory) (half : ℕ) (call : Call)
    (prepared : NativeGoldPbsRadixLoop.prepare (loopInput ctx) half = some call) :
    call.input.config.bits = 8 ∧
      (call.input.source.parameters.width.val ≤ 4 ∧ call.input.source.parameters.numVariables.val ≤ 21) ∧
      (call.input.helper.width.val ≤ 4 ∧ call.input.helper.numVariables.val ≤ 21) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,same⟩ := NativeGoldPbsRadixLoop.prepare_spec (loopInput ctx) half call prepared
  rw [same]
  exact ⟨rfl,⟨ClassicalGoldParameterBounds.stage_width ctx.ntt.bundle .inputs,ClassicalGoldParameterBounds.stage_arity ctx.ntt.bundle .inputs⟩,
    ⟨ClassicalGoldParameterBounds.stage_width ctx.ntt.bundle .helper,ClassicalGoldParameterBounds.stage_arity ctx.ntt.bundle .helper⟩⟩

private theorem trace_extension {Memory : Type} (ctx : Context Memory) {world : World} {half count : ℕ}
    {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace (loopInput ctx) ctx.ntt.single ctx.ntt.batch world half count before result log) :
    ∀ after, result = .done after → Extends before.parent after.parent ∧
      (Framed before.parent → Framed after.parent ∧ ∀ receipt ∈ after.receipts,
        receipt ∈ before.receipts ∨ (Framed receipt.before ∧ Framed receipt.reached.linear.parent ∧ Framed receipt.completed.batches.parent)) := by
  induction trace with
  | done half before =>
      intro after same; cases same
      exact ⟨Extends.refl _,fun framed => ⟨framed,fun _ member => Or.inl member⟩⟩
  | unavailable => intro after impossible; cases impossible
  | stopped => intro after impossible; cases impossible
  | passed half count before next call outcome observed result later prepared executed advanced tail ih =>
      intro after done
      obtain ⟨reached,lookup,completed,sameOutcome,finished,nextAt⟩ := NativeGoldPbsRadixLoop.advance_spec before call outcome next advanced
      have actual := (congrArg Prod.fst executed).trans sameOutcome
      have bounds := call_bounds ctx half call prepared
      have linear := NativeGoldRadixPrefixExtension.linear (call.context (loopInput ctx).runtime before.parent)
        ctx.ntt.single ctx.ntt.batch before.memory world reached lookup actual bounds.2.1
      have whole := NativeGoldRadixFullExtension.completed (call.context (loopInput ctx).runtime before.parent)
        ctx.ntt.single ctx.ntt.batch before.memory world reached lookup completed actual finished bounds.1 bounds.2.1 bounds.2.2
      have first : Extends before.parent next.parent := by rw [nextAt]; exact whole
      have later := ih after done
      refine ⟨first.trans later.1,?_⟩
      intro framed
      have nextFramed := NativeTranscriptFraming.of_extension framed first
      obtain ⟨finalFramed,receipts⟩ := later.2 nextFramed
      refine ⟨finalFramed,?_⟩
      intro receipt member
      rcases receipts receipt member with old | checked
      · rw [nextAt] at old
        rcases List.mem_append.mp old with old | current
        · exact Or.inl old
        · cases List.mem_singleton.mp current
          exact Or.inr ⟨framed,NativeTranscriptFraming.of_extension framed linear,NativeTranscriptFraming.of_extension framed whole⟩
      · exact Or.inr checked

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    Extends ntt.parent progress.parent ∧ (Framed ntt.parent → Framed progress.parent ∧
      ∀ receipt ∈ progress.receipts, Framed receipt.before ∧ Framed receipt.reached.linear.parent ∧ Framed receipt.completed.batches.parent) := by
  have actual := ConstructedGoldClassicalRadixEntry.program_origin ctx memory world prior shape ntt (.done progress) computed
  have trace := NativeGoldPbsRadixLoop.loop_trace (loopInput ctx) ctx.ntt.single ctx.ntt.batch 0 2 ⟨ntt.parent,ntt.memory,[]⟩ world
  have extension := trace_extension ctx trace progress actual.2
  refine ⟨extension.1,fun framed => ?_⟩
  obtain ⟨after,receipts⟩ := extension.2 framed
  exact ⟨after,fun receipt member => (receipts receipt member).resolve_left (by simp)⟩

theorem initialized_full {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    Framed prior.prior.radix.parent ∧ ∀ receipt ∈ prior.prior.radix.receipts,
      Framed receipt.before ∧ Framed receipt.reached.linear.parent ∧ Framed receipt.completed.batches.parent := by
  have frames := ConstructedGoldClassicalInitialFrames.initialized ctx memory world prior reached result computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  exact (initialized ctx.monomial.accumulator.radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1).2
    frames.2.2.2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames
