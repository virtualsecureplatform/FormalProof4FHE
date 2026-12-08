module
public import FormalProof4FHE.HasteBoots.NativeGoldBlindNttMiss
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttHistory
open NativeTranscriptFraming (Framed)
open OracleProgram (run)
noncomputable section

/-- Every NTT receipt in the seventeen-link stage was actually executed
with a framed parent and its observations occur in the standard run. -/
theorem receipt {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached result))
    (r : NativeGoldPbsNttLoop.Receipt M) (mem : r ∈ prior.prior.ntt.receipts) :
    let native := r.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel ctx.runtime.workerFuel r.before
    let child := NativeGoldNttRelationProgram.program native ctx.batch r.memory
    Framed r.before ∧ (run child world).run.1 = .verification r.work (.done r.completion) ∧
      (run child world).run.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  intro native child
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let first := original.monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  let shape := prior.prior.shape
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ actual.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world _ _ _ _ _ _ mono.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin original.monomial.accumulator.radix memory world _ _ _ _ acc.1
  have staged := ConstructedGoldClassicalNttEntry.program_origin first memory world before shape _ radix.1
  have dim := ConstructedGoldClassicalNttEntry.initialized_shape first memory world before shape _ radix.1
  have trace := NativeGoldPbsNttLoop.loop_trace first.runtime.tables shape first.runtime.fieldFuel first.batch first.runtime.workerFuel
    0 (ConstructedGoldClassicalNttEntry.items first) ⟨before.progress.parent,before.progress.memory,[]⟩ world
  have small (item) (inside : item ∈ ConstructedGoldClassicalNttEntry.items first) :
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    have pars := ConstructedGoldClassicalNttFullExtension.item_parameters first item inside
    rw [pars.1,pars.2]
    exact ⟨⟨ClassicalGoldParameterBounds.stage_width first.bundle .coefficients,ClassicalGoldParameterBounds.stage_arity first.bundle .coefficients⟩,
      ⟨ClassicalGoldParameterBounds.stage_width first.bundle .evaluations,ClassicalGoldParameterBounds.stage_arity first.bundle .evaluations⟩⟩
  have ext := (NativeGoldNttFullExtension.trace_parents trace dim.2.1.le dim.1.le small prior.prior.ntt staged.2.2).2 r mem (by simp)
  have start := (ConstructedGoldClassicalInitialFrames.initialized original memory world prior reached result computed).2.2.1
  obtain ⟨checked,inside⟩ := (trace.receipts prior.prior.ntt staged.2.2 r mem).resolve_left (by simp)
  refine ⟨NativeTranscriptFraming.of_extension start ext,checked,?_⟩
  have sub : (run (ConstructedGoldClassicalNttEntry.tailProgram first before shape) world).run.2.Sublist
      (run (ConstructedGoldClassicalNttEntry.program first memory) world).run.2 := by
    simp only [ConstructedGoldClassicalNttEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,
      staged.1,ConstructedGoldClassicalNttEntry.afterPrefix,ConstructedGoldClassicalNttEntry.handoff,
      ConstructedGoldClassicalNttEntry.Prefix.outcome,staged.2.1,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  apply (inside.trans sub).trans
  unfold ConstructedGoldClassicalStandardEntry.program ConstructedGoldClassicalKeySwitchEntry.program
    ConstructedGoldClassicalMonomialEntry.program ConstructedGoldClassicalAccumulatorEntry.program ConstructedGoldClassicalRadixEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  exact (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
    (List.sublist_append_left _ _)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttHistory
