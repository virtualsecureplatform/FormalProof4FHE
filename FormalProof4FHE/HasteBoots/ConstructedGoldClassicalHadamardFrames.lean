module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttFullExtension
@[expose] public section

/-! The original initialized Hadamard relation and its following seventeen
NTT children preserve framing from the real inner-binding parent. All shape,
factor-count and source bounds follow original allocation and execution. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames
open ConstructedGoldClassicalNttEntry (Context Prefix)
open NativeGoldPbsParameters (retained)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem initialized {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory)
    (computed : (run (ConstructedGoldClassicalNttEntry.prefixProgram ctx memory) world).run.1 = prior.outcome) :
    Extends prior.binding.parent prior.progress.parent ∧ (Framed prior.binding.parent → Framed prior.progress.parent) := by
  have construction := ConstructedGoldClassicalPbsEntry.program_origin ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.profile _ computed
  have outer := NativeGoldClassicalPbsEntry.program_origin prior.profile (retained ctx.bundle)
    (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching)
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.parent prior.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained ctx.bundle) _ ctx.statement ctx.proof.payload
    (NativeGoldClassicalPbsEntry.execution ctx.runtime prior.parent) ctx.single memory world prior.binding prior.keys prior.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := inner.2.1
  have matched : NativeGoldPbsHadamardEntry.input (retained ctx.bundle)
      (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching).inner
      ctx.proof.payload.sources length = ConstructedGoldPbsHadamardContext.input ctx.bundle 8 ctx.repetitions
        ctx.proof.payload.sources.evaluations ctx.binary.roots :=
    ConstructedGoldPbsHadamardEntry.original_input ctx.bundle ctx.lutStep ctx.repetitions ctx.binary ctx.switching
      ctx.proof.payload.sources length digits decomposed
  rw [matched] at constructed
  have retainedSources := ConstructedGoldPbsHadamardContext.retained_sources ctx.bundle 8 ctx.repetitions
    ctx.proof.payload.sources.evaluations ctx.binary.roots _ prior.built constructed
  have facts := ConstructedGoldClassicalPbsEntry.initialized ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.profile prior.parent prior.inputs prior.binding prior.keys prior.built
    prior.prepared prior.machine prior.claim prior.query prior.terminal prior.progress computed
  have shape := facts.2.2.2.2.1
  have small : NativeGoldSingleZeroFrameBounds.Small prior.built.context.shape := by
    rw [shape]
    unfold NativeGoldSingleZeroFrameBounds.Small
    decide +kernel
  have factors : prior.built.context.shape.numFactors.val ≤ 2^21 := by
    rw [shape]
    decide +kernel
  have sources : ∀ source ∈ prior.built.context.sources.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [retainedSources source member]
    exact ⟨ClassicalGoldParameterBounds.entry_width ctx.bundle 0,ClassicalGoldParameterBounds.entry_arity ctx.bundle 0⟩
  have extension := NativeGoldRelationTranscriptExtension.program prior.built.context ctx.single memory world prior.prepared prior.machine
    prior.claim prior.query prior.terminal prior.progress inner.2.2.2 small factors sources
  have parent : prior.built.context.parent = prior.binding.parent :=
    (NativeGoldPbsHadamardContext.construct_spec _ _ prior.built constructed).2.2.2.2.2.1
  rw [parent] at extension
  exact ⟨extension,fun framed => NativeTranscriptFraming.of_extension framed extension⟩

theorem initialized_ntt {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (progress : NativeGoldPbsNttLoop.Progress Memory)
    (computed : (run (ConstructedGoldClassicalNttEntry.program ctx memory) world).run.1 = .verification prior shape (.done progress)) :
    Extends prior.binding.parent progress.parent ∧ (Framed prior.binding.parent → Framed progress.parent) := by
  have hadamardRun := (ConstructedGoldClassicalNttEntry.program_origin ctx memory world prior shape (.done progress) computed).1
  have hadamard := initialized ctx memory world prior hadamardRun
  have ntt := ConstructedGoldClassicalNttFullExtension.initialized ctx memory world prior shape progress computed
  exact ⟨hadamard.1.trans ntt.2.1,fun framed => ntt.2.2 (hadamard.2 framed)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHadamardFrames
