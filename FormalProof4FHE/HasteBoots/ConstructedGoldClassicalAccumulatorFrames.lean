module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames
@[expose] public section

/-! Actual accumulator construction derives all source and shape bounds.
The complete initialized PBS run supplies the framed incoming radix parent;
no framing, geometry, source or security certificate is an endpoint input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames
open ConstructedGoldClassicalAccumulatorEntry (Context Built parameters nativeContext program)
open NativeGoldAccumulatorProgram (Prepared)
open NativeGoldNttRelationOpenings (Progress)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem sources {Memory : Type} (ctx : Context Memory) (prior : ConstructedGoldClassicalNttEntry.Prefix Memory)
    (built : Built) (computed : ConstructedGoldClassicalAccumulatorEntry.build ctx prior = some built) :
    ∀ source ∈ built.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
  have original := ConstructedGoldClassicalAccumulatorEntry.build_parameters ctx prior built computed
  have small (index : Fin 17) : (parameters ctx index).width.val ≤ 4 ∧ (parameters ctx index).numVariables.val ≤ 21 :=
    ⟨ClassicalGoldParameterBounds.stage_width ctx.radix.ntt.bundle (NativeGoldPbsParameters.stages index),
      ClassicalGoldParameterBounds.stage_arity ctx.radix.ntt.bundle (NativeGoldPbsParameters.stages index)⟩
  intro source member
  have named : source.parameters ∈ built.sources.val.map NativeSharedLookupParent.Oracle.parameters := List.mem_map_of_mem member
  rw [original] at named
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  rcases named with same | same | same | same | same | same | same <;> rw [same] <;> exact small _

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (radix : NativeGoldPbsRadixLoop.Progress Memory)
    (built : Built) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built (.verification work (.done progress))) :
    Extends radix.parent progress.parent ∧ (Framed radix.parent → Framed progress.parent) := by
  have original := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx memory world prior shape ntt radix built _ computed
  have dimensions := ConstructedGoldClassicalAccumulatorEntry.initialized_shape ctx memory world prior shape ntt radix built _ computed
  have extension := NativeGoldAccumulatorTranscriptExtension.program (nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory world work progress
    original.2.2 dimensions.1.le (by change NativeGoldAccumulatorWire.rowVariables built.shape ≤ 21; rw [dimensions.2.2.2]; decide +kernel)
    (sources ctx prior built original.2.1)
  exact ⟨extension,fun framed => NativeTranscriptFraming.of_extension framed extension⟩

theorem initialized_full {Memory : Type} (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result)) :
    Framed prior.prior.progress.parent := by
  have frames := ConstructedGoldClassicalRadixFullFrames.initialized_full ctx memory world prior reached result computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ keySwitch.1
  exact (initialized ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix
    prior.prior.built prior.prior.work prior.prior.progress monomial.1).2 frames.1

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorFrames
