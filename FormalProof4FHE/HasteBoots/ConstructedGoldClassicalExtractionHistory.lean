module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory
@[expose] public section

/-! The actual complete PBS execution contains its final original single-PCS
receipt and all of that call's observations. Parent, memory, root slot and
parameter object are those returned by the preceding native stages. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionHistory
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Receipt Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem keySwitch_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldKeySwitchProgram.program (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
      ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2.Sublist
        (run (program ctx memory) world).run.2 := by
  have origin := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.1,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

theorem extraction_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeGoldKeySwitchExtraction.program (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
      reached.completed.batches.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have observed := NativeGoldKeySwitchProgram.program_observations (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ outer.2
  have within : (run (NativeGoldKeySwitchExtraction.program (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single
      reached.completed.batches.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
        ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2 := by
    rw [observed]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  exact within.trans (keySwitch_observed ctx memory world prior reached work progress computed)

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let context := nativeContext ctx prior reached
    ∃ receipt : Receipt Memory,
      progress.receipts = [receipt] ∧ progress.parent = receipt.after ∧ progress.memory = receipt.completion.pool.memory ∧
      receipt.before = work.machine.inner.state.transcript ∧ receipt.memory = reached.completed.batches.memory ∧ receipt.call.index = 0 ∧
      receipt.call.source = work.terminal.source ∧ receipt.call.source.parameters = context.input.parameters 0 ∧
      ctx.proof.coefficients.val[reached.product.front.bound.digits.val]? = some receipt.call.source.root ∧
      receipt.call.query = work.terminal.query ∧ receipt.call.query.models = work.claim.query ∧
      receipt.call.value = ctx.proof.extraction.value ∧ receipt.call.opening = ctx.proof.extraction.opening ∧
      NativeGoldRelationOpenings.Checked context.tables context.fieldFuel ctx.monomial.accumulator.radix.ntt.single context.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context context.tables context.fieldFuel receipt.before)
        ctx.monomial.accumulator.radix.ntt.single context.workerFuel receipt.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  obtain ⟨receipt,receipts,parent,afterMemory,before,inputMemory,index,source,parameters,root,query,models,value,opening,checked,observed⟩ :=
    NativeGoldExtractionHistory.initialized (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory
      world work progress (initialized_native ctx memory world prior reached work progress computed)
  exact ⟨receipt,receipts,parent,afterMemory,before,inputMemory,index,source,parameters,root,query,models,value,opening,checked,
    observed.trans (extraction_observed ctx memory world prior reached work progress computed)⟩

theorem initialized_call {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let context := NativeGoldExtractionHistory.context (nativeContext ctx prior reached) work
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program context ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (run (NativeGoldPcsProgram.program context ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  obtain ⟨prepared,completion,executed,accepted,afterMemory,observed⟩ := NativeGoldExtractionHistory.initialized_call
    (nativeContext ctx prior reached) ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work progress
    (initialized_native ctx memory world prior reached work progress computed)
  exact ⟨prepared,completion,executed,accepted,afterMemory,observed.trans (extraction_observed ctx memory world prior reached work progress computed)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionHistory
