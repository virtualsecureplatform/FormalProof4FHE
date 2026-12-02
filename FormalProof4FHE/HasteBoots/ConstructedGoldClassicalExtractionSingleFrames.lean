module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSourceOutput
public import FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
public import FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
@[expose] public section

/-! The original final single-PCS opening derives its message bounds and
transcript extension from actual successful execution and its allocated role.
The incoming ZeroCheck transcript's structural framing is proved in
`ConstructedGoldClassicalExtractionZeroFrames`; no proof-size, metadata or geometry certificate is an initialized input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext)
open ConstructedGoldClassicalExtractionOrigin (context)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      NativeTranscriptExtension.Extends work.machine.inner.state.transcript progress.parent ∧
      (NativeTranscriptFraming.Framed work.machine.inner.state.transcript → SingleOpeningAvailability.Framed (context ctx prior reached work)) := by
  obtain ⟨prepared,completion,executed,accepted,afterMemory,_,_⟩ :=
    ConstructedGoldClassicalExtractionOrigin.initialized ctx memory world prior reached work progress computed
  have width := ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have arity := ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have original := NativeGoldPcsProgram.completed_origin (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
    (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory world prepared completion executed
  have domain := NativeGoldPcsCheckedFrames.prepared_domain (context ctx prior reached work) world prepared original.prepared width arity
  have extension := NativeGoldPcsCheckedFrames.accepted_extension (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
    (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory world prepared completion executed progress.parent accepted width arity
  refine ⟨prepared,completion,executed,accepted,afterMemory,extension,?_⟩
  rintro ⟨frames,bytes,valid⟩
  exact ⟨frames,bytes,valid,domain.1⟩

theorem initialized_output {Memory : Type} (dummy : NativeRootMessage.Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ (prepared : NativeGoldPcsWorkers.Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory prepared.jobs.length),
      (run (NativeGoldPcsProgram.program (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
        (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory) world).run.1 = .completed prepared completion ∧
      completion.status = .accepted progress.parent ∧ completion.pool.memory = progress.memory ∧
      (¬NativeTranscriptFraming.Framed work.machine.inner.state.transcript ∨
        NativeRootFamilyLifetime.Bad dummy (run (program ctx memory) world).run.2 ∨
        ∃ view : ConstructedGoldClassicalExtractionSource.View dummy ctx memory world prior reached work prepared,
          SourceHistoryOwnerLog.selected (run (program ctx memory) world).run.2 view.context work.terminal.source.root = view.log ∧
          ConstructedGoldClassicalExtractionSourceOutput.Coverage dummy ctx memory world prior reached work progress computed view) := by
  classical
  obtain ⟨prepared,completion,executed,accepted,afterMemory,output⟩ :=
    ConstructedGoldClassicalExtractionSourceOutput.initialized dummy ctx memory world prior reached work progress computed
  have width := ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have arity := ClassicalGoldParameterBounds.stage_arity ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have original := NativeGoldPcsProgram.completed_origin (context ctx prior reached work) ctx.monomial.accumulator.radix.ntt.single
    (nativeContext ctx prior reached).workerFuel reached.completed.batches.memory world prepared completion executed
  have domain := NativeGoldPcsCheckedFrames.prepared_domain (context ctx prior reached work) world prepared original.prepared width arity
  refine ⟨prepared,completion,executed,accepted,afterMemory,?_⟩
  rcases output with framing | rest
  · left
    rintro ⟨frames,bytes,valid⟩
    exact framing ⟨frames,bytes,valid,domain.1⟩
  · exact Or.inr rest

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames
