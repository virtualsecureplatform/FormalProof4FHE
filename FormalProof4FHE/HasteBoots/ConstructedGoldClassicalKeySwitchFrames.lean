module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtractionFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialFrames
@[expose] public section

/-! Actual initialized dimensions and retained final roles frame the full
retained PBS parent for original public-key radix widths up to twenty bits.
The bound is a conclusion about the original trusted runtime configuration;
no independent framing, geometry or source certificate enters this endpoint. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem bounds {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (index : Fin 6) :
    ((nativeContext ctx prior).front.input.parameters index).width.val ≤ 4 ∧
      ((nativeContext ctx prior).front.input.parameters index).numVariables.val ≤ 21 := by
  let role : Fin 17 := ⟨11+index.val,by have := index.isLt; omega⟩
  change (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).width.val ≤ 4 ∧
    (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).numVariables.val ≤ 21
  exact ⟨ClassicalGoldParameterBounds.stage_width _ (NativeGoldPbsParameters.stages role),
    ClassicalGoldParameterBounds.stage_arity _ (NativeGoldPbsParameters.stages role)⟩

theorem initialized_product {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Framed reached.product.progress.parent := by
  let original := ctx.monomial.accumulator.radix.ntt
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have extension := NativeGoldKeySwitchProductFrames.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product native.front dimensions.2.2.1.le dimensions.2.2.2.le (bounds ctx prior)
  exact NativeTranscriptFraming.of_extension frames extension

theorem initialized_extraction {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Extends reached.completed.batches.parent progress.parent ∧
      (Framed reached.completed.batches.parent → Framed progress.parent) := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have extension := NativeGoldKeySwitchExtractionFrames.program (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)
    original.single reached.completed.batches.memory world work progress native.extraction (bounds ctx prior 0)
  exact ⟨extension,fun framed => NativeTranscriptFraming.of_extension framed extension⟩


theorem initialized_lookup {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 →
      Framed reached.completed.batches.parent := by
  intro bits
  let original := ctx.monomial.accumulator.radix.ntt
  have frames := initialized_product ctx memory world prior reached work progress computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have extension := NativeGoldKeySwitchLookupFrames.completed (nativeContext ctx prior) original.single original.batch
    prior.progress.memory world reached _ actual.2 bits (bounds ctx prior 3) (bounds ctx prior 5)
  exact NativeTranscriptFraming.of_extension frames extension

theorem initialized_full {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20 → Framed progress.parent := by
  intro bits
  exact (initialized_extraction ctx memory world prior reached work progress computed).2
    (initialized_lookup ctx memory world prior reached work progress computed bits)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames
