module
public import FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead
@[expose] public section

/-! Original completed radix execution supplies both causal source ownership
and original parameter preimages in the pre-read cache, with explicit events. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixContextAtFirst
open NativeGoldRadixProgram (Context Reached Completed)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

theorem completed {A Memory : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : Completed Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) (bits : ctx.input.config.bits.val ≤ 20) (budget : ctx.input.config.repetitions.val ≤ 2^14)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    NativeLookupContextAtFirst.RegistryCached program world reached.assembly.registry after.prepared.body ∨
      NativeLookupContextAtFirst.Bad program world := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 2^21 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have small := NativeGoldRadixFullExtension.requests_small_bounded ctx.input.config reached.requests original.2.2.2.2.1 bits
  have requests := NativeGoldRadixChildFrames.requests_repetitions ctx.input.config reached.requests original.2.2.2.2.1
  have requestBudget : NativeLookupScalarCheckedFrames.repetitions reached.requests ≤ 2^20 := by omega
  have parent := NativeTranscriptFraming.of_extension framed
    (NativeGoldRadixPrefixExtension.linear ctx single batch memory world reached result computed source)
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  exact NativeLookupContextAtFirst.completed dummy program (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches phase ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed)
    parent small count requestBudget

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixContextAtFirst
