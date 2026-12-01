module
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
@[expose] public section

/-! The actual final single-PCS receipt retains its observations inside the
same native extraction execution. No replay, observed-history or opening
authentication certificate is an initialized input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory
open NativeGoldKeySwitchExtraction (Context Work)
open NativeGoldRelationOpenings (Receipt Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def context (ctx : Context) (work : Work) : NativeGoldPcsExecution.Context :=
  ⟨ctx.tables,ctx.input.parameters 0,work.machine.inner.state.transcript,work.terminal.source.root,work.terminal.query,
    ctx.input.proof.extraction.value,ctx.input.proof.extraction.opening,ctx.fieldFuel⟩

/-- The actual extraction ZeroCheck contributes its entire ordered history
to the enclosing extraction program before the opening. -/
theorem zero_observed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (result : NativeGoldRelationOpenings.Result Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 =
      .verification work result) :
    (NativeGoldSingleZeroVerifier.execute (NativeGoldKeySwitchExtraction.shape ctx)
      ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (NativeGoldKeySwitchExtraction.shape ctx)
        ctx.input.proof.extraction.zero) world).2.Sublist
      (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work result computed
  simp only [NativeGoldKeySwitchExtraction.program, origin.tables, OracleProgram.run_bind,
    ObservationReplay.run_bind, NativeGoldSingleZeroVerifier.run_steps]
  exact List.sublist_append_left _ _

theorem openings_observed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    (run (NativeGoldKeySwitchExtraction.openings ctx work single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  simp only [NativeGoldKeySwitchExtraction.program,origin.tables,OracleProgram.run_bind,ObservationReplay.run_bind,
    NativeGoldSingleZeroVerifier.run_steps]
  rw [←origin.machine]
  simp only [NativeGoldKeySwitchExtraction.afterZero,origin.finished,origin.terminal,OracleProgram.run_bind,
    ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ receipt : Receipt Memory,
      progress.receipts = [receipt] ∧ progress.parent = receipt.after ∧ progress.memory = receipt.completion.pool.memory ∧
      receipt.before = work.machine.inner.state.transcript ∧ receipt.memory = memory ∧ receipt.call.index = 0 ∧
      receipt.call.source = work.terminal.source ∧ receipt.call.source.parameters = ctx.input.parameters 0 ∧
      ctx.input.proof.coefficients.val[ctx.digits.val]? = some receipt.call.source.root ∧
      receipt.call.query = work.terminal.query ∧ receipt.call.query.models = work.claim.query ∧
      receipt.call.value = ctx.input.proof.extraction.value ∧ receipt.call.opening = ctx.input.proof.extraction.opening ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) single ctx.workerFuel receipt.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  obtain ⟨receipt,receipts,parent,afterMemory,before,inputMemory,index,source,parameters,root,query,models,value,opening,checked⟩ :=
    NativeGoldExtractionOpening.initialized ctx single memory world work progress computed
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have member : receipt ∈ progress.receipts := by rw [receipts]; exact List.mem_cons_self
  rcases trace.receipts progress origin.opened receipt member with impossible | observed
  · cases impossible
  · exact ⟨receipt,receipts,parent,afterMemory,before,inputMemory,index,source,parameters,root,query,models,value,opening,checked,
      observed.2.trans (openings_observed ctx single memory world work progress computed)⟩

theorem initialized_call {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx work) single ctx.workerFuel memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (run (NativeGoldPcsProgram.program (context ctx work) single ctx.workerFuel memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.2 := by
  obtain ⟨receipt,_,parent,afterMemory,before,inputMemory,_,source,parameters,_,query,_,value,opening,checked,observed⟩ :=
    initialized ctx single memory world work progress computed
  have contextAt : receipt.call.context ctx.tables ctx.fieldFuel receipt.before = context ctx work := by
    unfold NativeGoldRelationOpenings.Call.context context
    rw [before,parameters,query,value,opening,source]
  refine ⟨receipt.work,receipt.completion,?_,?_,afterMemory.symm,?_⟩
  · rw [←contextAt,←inputMemory]
    exact checked.1
  · rw [parent]
    exact checked.2
  · rw [contextAt,inputMemory] at observed
    exact observed

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionHistory
