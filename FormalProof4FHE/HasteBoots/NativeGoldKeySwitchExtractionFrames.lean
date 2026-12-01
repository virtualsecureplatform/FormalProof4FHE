module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening
public import FormalProof4FHE.HasteBoots.SingleOpeningAvailability
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
@[expose] public section

/-! Original extraction single ZeroCheck and its one actual single PCS call
extend the supplied runtime parent. The native public-table terminal check
adds no frame; no output equation or proof-byte domain is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtractionFrames
open NativeGoldKeySwitchExtraction (Context Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (progress : Progress Memory)
    (executed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress))
    (small : (ctx.input.parameters 0).width.val ≤ 4 ∧ (ctx.input.parameters 0).numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  have original := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) executed
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldKeySwitchExtraction.shape ctx) := by
    refine ⟨small.1,?_,?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  have zero : Extends ctx.parent work.machine.inner.state.transcript := by
    rw [original.machine]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension ctx.parent _ ctx.input.proof.extraction.zero ctx.zeroFuel world shapeSmall
  have terminal := NativeGoldKeySwitchExtraction.prepare_spec ctx work.tables work.claim work.terminal original.terminal
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchExtraction.items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have sources : ∀ item ∈ NativeGoldKeySwitchExtraction.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    cases List.mem_singleton.mp member
    change work.terminal.source.parameters.width.val ≤ 4 ∧ work.terminal.source.parameters.numVariables.val ≤ 21
    rw [terminal.2.2.2.2.1]
    exact small
  exact zero.trans (NativeGoldRelationTranscriptExtension.openings_trace trace sources progress original.opened)

/-- A framed extraction entry gives a framed original PCS call after the
native ZeroCheck and its terminal preparation. -/
theorem opening_framed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (progress : Progress Memory)
    (executed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 =
      .verification work (.done progress))
    (small : (ctx.input.parameters 0).width.val ≤ 4 ∧ (ctx.input.parameters 0).numVariables.val ≤ 21)
    (framed : NativeTranscriptFraming.Framed ctx.parent) :
    ∀ receipt ∈ progress.receipts,
      SingleOpeningAvailability.Framed (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) := by
  have original := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) executed
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldKeySwitchExtraction.shape ctx) := by
    refine ⟨small.1, ?_, ?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  have zero : Extends ctx.parent work.machine.inner.state.transcript := by
    rw [original.machine]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension ctx.parent _ ctx.input.proof.extraction.zero
      ctx.zeroFuel world shapeSmall
  obtain ⟨first, onlyReceipt, _, _, parent, _, _, _, source, _, _, _, _, _, checked⟩ :=
    NativeGoldExtractionOpening.initialized ctx single memory world work progress executed
  intro receipt member
  rw [onlyReceipt] at member
  cases List.mem_singleton.mp member
  let opening := first.call.context ctx.tables ctx.fieldFuel first.before
  obtain ⟨completed, _⟩ := checked
  have prepared := (NativeGoldPcsProgram.completed_origin opening single ctx.workerFuel first.memory
    world first.work first.completion completed).prepared
  have width : opening.parameters.width.val ≤ 4 := by
    change first.call.source.parameters.width.val ≤ 4
    rw [source]
    exact small.1
  have arity : opening.parameters.numVariables.val ≤ 21 := by
    change first.call.source.parameters.numVariables.val ≤ 21
    rw [source]
    exact small.2
  obtain ⟨frames, bytes, valid⟩ := NativeTranscriptFraming.of_extension framed zero
  exact ⟨frames, by change first.before.input = _; rw [parent, bytes], valid,
    (NativeGoldPcsCheckedFrames.prepared_domain opening world first.work prepared width arity).1⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtractionFrames
