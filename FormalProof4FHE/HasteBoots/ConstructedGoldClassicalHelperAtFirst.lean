module
public import FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames
@[expose] public section

/-! Original initialized PBS lookups fix their original helper parameters at the
actual whole-program first scalar read. Earlier scheduler/prequery activity
stays in that history. The existing seed-order and late-context events remain explicit. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeLookupHelperAtFirst (Cuts)
open ClassicalGoldRoleBundle (Bundle Stage parameters)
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

/-- The helper uses the original rectangular decoder, radius and raw-word
interpretation, at every low-address logical view of its immutable owner. -/
theorem logical_at_cut {A : Type} {program : OracleProgram.Program A} {world : World} {input : InputIndexedOracle.Input}
    (first : ProgramFirstStreamRead.First program world input) (bundle : Bundle) (stage : Stage)
    (key : NativeCanonicalLookupWire.Source)
    (selected : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage))
    (dummy : NativeRootMessage.Digest) (arity : ℕ) :
    ConstructedGoldNativeSource.logical bundle stage dummy key.1 key.2 (run program world).run.2 arity =
      ConstructedGoldNativeSource.logical bundle stage dummy key.1 key.2 (OracleProgram.runPrefix first.position program world).run.2 arity := by
  unfold ConstructedGoldNativeSource.logical
  rw [selected.2.1]

def DecoderCuts {A : Type} (program : OracleProgram.Program A) (world : World)
    (helper : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (roots : List NativeRootMessage.Digest)
    (result : NativeSharedLookupBody.Bound) (bundle : Bundle) (stage : Stage) : Prop :=
  helper = parameters bundle stage ∧
    ∃ digest, (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.1 = some digest ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.2.Sublist (run program world).run.2 ∧
      ∀ entry ∈ result.machine.completed,
        ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
          ∀ root ∈ roots, NativeLookupCommonFirstCut.AtCut first (digest,root) helper ∧
            ∀ dummy arity, ConstructedGoldNativeSource.logical bundle stage dummy digest root (run program world).run.2 arity =
              ConstructedGoldNativeSource.logical bundle stage dummy digest root (OracleProgram.runPrefix first.position program world).run.2 arity

theorem decoder_upgrade {A : Type} {program : OracleProgram.Program A} {world : World}
    {helper : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored} {roots : List NativeRootMessage.Digest}
    {result : NativeSharedLookupBody.Bound} (bundle : Bundle) (stage : Stage)
    (same : helper = parameters bundle stage) (cuts : Cuts program world helper roots result) :
    DecoderCuts program world helper roots result bundle stage := by
  obtain ⟨digest,computed,logged,entries⟩ := cuts
  refine ⟨same,digest,computed,logged,?_⟩
  intro entry member first root present
  have selected := entries entry member first root present
  refine ⟨selected,?_⟩
  rw [same] at selected
  exact logical_at_cut first bundle stage (digest,root) selected

theorem initialized_blind {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.repetitions.val ≤ 2^14 →
      ((∀ receipt ∈ prior.prior.radix.receipts, DecoderCuts (program ctx memory) world
        receipt.call.input.helper receipt.call.proof.comparisons.roots.val receipt.completed.prepared.body ctx.monomial.accumulator.radix.ntt.bundle .helper) ∨
      NativeLookupContextAtFirst.Bad (program ctx memory) world) := by
  intro budget
  by_cases bad : NativeLookupContextAtFirst.Bad (program ctx memory) world
  · exact Or.inr bad
  left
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
    have repetitions : receipt.call.input.config.repetitions.val ≤ 2^14 := by rw [same]; exact budget
    have source : receipt.call.input.source.parameters.width.val ≤ 4 ∧ receipt.call.input.source.parameters.numVariables.val ≤ 21 := by
      rw [same]
      exact ⟨ClassicalGoldParameterBounds.stage_width radix.ntt.bundle .inputs,ClassicalGoldParameterBounds.stage_arity radix.ntt.bundle .inputs⟩
    rcases NativeLookupHelperAtFirst.radix (fun _ => 0) (program ctx memory) (receipt.call.context input.runtime receipt.before)
        radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed checked.1.2.1 checked.1.2.2
        (checked.2.trans (loopLog.trans (radix_observed ctx memory world))) (frames.2 receipt member).1 bits repetitions source with selected | impossible
    · exact decoder_upgrade radix.ntt.bundle .helper (by rw [same]; rfl) selected
    · exact (bad impossible).elim

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 ∧
      ctx.monomial.accumulator.radix.ntt.switching.config.repetitions.val ≤ 2^14) →
    (DecoderCuts (program ctx memory) world reached.context.input.helper reached.context.proof.comparisons.roots.val reached.completed.prepared.body ctx.monomial.accumulator.radix.ntt.bundle .finalHelper ∨
      NativeLookupContextAtFirst.Bad (program ctx memory) world) := by
  intro budget
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext ctx prior) reached.product reached.context native.context
  have config := NativeGoldKeySwitchLookupFrames.original_config (nativeContext ctx prior) reached.product reached.context native.context
  have parent : Framed reached.context.parent := by
    rw [context.2.2.2.2.2.2.1]
    exact ConstructedGoldClassicalKeySwitchFrames.initialized_product ctx memory world prior reached work progress computed
  have bits : reached.context.input.config.bits.val ≤ 20 := by rw [config.1]; exact budget.1
  have repetitions : reached.context.input.config.repetitions.val ≤ 2^14 := by rw [config.2.2]; exact budget.2
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle (NativeGoldPbsParameters.stages 14),
      ClassicalGoldParameterBounds.stage_arity original.bundle (NativeGoldPbsParameters.stages 14)⟩
  rcases NativeLookupHelperAtFirst.radix (fun _ => 0) (program ctx memory) reached.context original.single original.batch reached.product.progress.memory world
    reached.radix reached.lookup reached.completed native.radix native.completed (native_radix_observed ctx memory world prior reached work progress computed)
    parent bits repetitions source with selected | bad
  · exact Or.inl (decoder_upgrade original.bundle .finalHelper (by rw [context.2.2.2.2.1]; rfl) selected)
  · exact Or.inr bad

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (ctx.repetitions.val ≤ 2^14 ∧ ctx.switchingRepetitions.val ≤ 2^14) →
      (((∀ receipt ∈ prior.prior.radix.receipts, DecoderCuts (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          receipt.call.input.helper receipt.call.proof.comparisons.roots.val receipt.completed.prepared.body ctx.bundle .helper) ∧
        DecoderCuts (ConstructedGoldClassicalStandardEntry.program ctx memory) world
          reached.context.input.helper reached.context.proof.comparisons.roots.val reached.completed.prepared.body ctx.bundle .finalHelper) ∨
      NativeLookupContextAtFirst.Bad (ConstructedGoldClassicalStandardEntry.program ctx memory) world) := by
  intro budget
  have blind := initialized_blind (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed budget.1
  have key := initialized_key (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
    ⟨by change 5 ≤ 20; decide +kernel,budget.2⟩
  rcases blind with selectedBlind | bad
  · rcases key with selectedKey | bad
    · exact Or.inl ⟨selectedBlind,selectedKey⟩
    · exact Or.inr bad
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst
