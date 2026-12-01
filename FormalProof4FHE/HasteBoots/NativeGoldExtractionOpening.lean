module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
@[expose] public section

/-! The extraction obligation belongs to one actual accepted single PCS
call on the original sum-product source. Parent, memory, raw query and value
are derived from the executed loop, never supplied authentication evidence. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
open NativeGoldKeySwitchExtraction (Context Work)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory,
      progress.receipts = [receipt] ∧ progress.parent = receipt.after ∧ progress.memory = receipt.completion.pool.memory ∧
      receipt.before = work.machine.inner.state.transcript ∧ receipt.memory = memory ∧
      receipt.call.index = 0 ∧ receipt.call.source = work.terminal.source ∧
      receipt.call.source.parameters = ctx.input.parameters 0 ∧ ctx.input.proof.coefficients.val[ctx.digits.val]? = some receipt.call.source.root ∧
      receipt.call.query = work.terminal.query ∧ receipt.call.query.models = work.claim.query ∧
      receipt.call.value = ctx.input.proof.extraction.value ∧ receipt.call.opening = ctx.input.proof.extraction.opening ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have prepared := NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have opened : (run (NativeGoldRelationOpenings.loop ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
      (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩) world).run.1 = .done progress := origin.opened
  rw [opened] at trace
  generalize (run (NativeGoldRelationOpenings.loop ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩) world).run.2 = observed at trace
  simp only [NativeGoldKeySwitchExtraction.items] at trace
  cases trace with
  | passed =>
      rename_i after outcome log later executed advanced tail
      cases tail
      let call : NativeGoldRelationOpenings.Call :=
        ⟨0,work.terminal.source,work.terminal.query,ctx.input.proof.extraction.value,ctx.input.proof.extraction.opening⟩
      obtain ⟨pcsWork,completion,parent,outcomeAt,accepted,afterAt⟩ := NativeGoldRelationOpenings.advance_spec
        ⟨work.machine.inner.state.transcript,memory,[]⟩ call outcome progress advanced
      refine ⟨⟨call,work.machine.inner.state.transcript,memory,pcsWork,completion,parent⟩,?_,?_,?_,rfl,rfl,rfl,rfl,
        prepared.2.2.2.2.1,prepared.2.2.2.2.2,rfl,prepared.2.2.2.1,rfl,rfl,?_⟩
      · rw [afterAt]
        rfl
      · rw [afterAt]
      · rw [afterAt]
      · exact ⟨(congrArg Prod.fst executed).trans outcomeAt,accepted⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
