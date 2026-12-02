module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicWork
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTableDecoder
import all Init.Data.String.Defs
@[expose] public section

/-! The concrete decoder `NativeGoldKeySwitchTableDecoder.decodeTables` returns
the two public extraction tables on the input of every equality stream of an
accepted calibrated run: the parent before the final key switch is framed, the
key switch appends its shared-comparison frame and its binding frame, and no
later frame up to the equality request carries the binding label.

Claimed: this deterministic fact, hence `¬Undecoded decodeTables` for accepted
standard-entry runs. Not claimed: any probability bound or any statement about
rejected runs. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableDecoder
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldKeySwitchTableDecoder (decodeTables)
open NativeGoldKeySwitchBindingTail (label)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem bounds {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (index : Fin 6) :
    ((ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input.parameters index).width.val ≤ 4 ∧
      ((ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input.parameters index).numVariables.val ≤ 21 := by
  let role : Fin 17 := ⟨11+index.val,by have := index.isLt; omega⟩
  change (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).width.val ≤ 4 ∧
    (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).numVariables.val ≤ 21
  exact ⟨ClassicalGoldParameterBounds.stage_width _ (NativeGoldPbsParameters.stages role),
    ClassicalGoldParameterBounds.stage_arity _ (NativeGoldPbsParameters.stages role)⟩

/-- The decoder returns the public tables on every equality stream input of an
accepted run with public-key radix width at most twenty bits. -/
theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20)
    (draw : NativeGoldPackedZeroVerifier.Draw) (points : List (List NativeFieldRepresentation.GoldWord))
    (facts : NativeGoldSingleEqualityData.Facts world (nativeContext ctx prior reached).parent
      (shape (nativeContext ctx prior reached)) work.machine.inner draw points) :
    decodeTables (fieldPhase draw.request).pending.input = some (work.tables.1.values,work.tables.2.values) := by
  have framed : Framed (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent :=
    ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBinding.binding_origin _ _ world reached.product.front.bound frontOrigin.bound
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ world reached.product.front.bound frontOrigin.bound
  have size := NativeGoldKeySwitchBindingFrames.payload_length
    (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts
  have accumulator := dimensions.2.2.1
  have output := dimensions.2.2.2
  have valid : TranscriptFrame.Valid ⟨1,label,NativeGoldKeySwitchBinding.payload
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts⟩ := by
    constructor
    · change label.length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldKeySwitchBinding.payload
        (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.input reached.product.front.bound.contexts).length ≤ 38020 by omega)
        (by decide +kernel : 38020 < TranscriptFrame.lengthLimit)
  have shared : Framed (NativeGoldKeySwitchBinding.shared (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent) :=
    NativeTranscriptFraming.of_extension framed (NativeTranscriptExtension.absorb _ 1
      (NativeTranscript.utf8 "canonical shared-comparison final key switch v1") [] (by unfold TranscriptFrame.Valid; decide +kernel))
  have width : ((nativeContext ctx prior reached).input.parameters 0).width.val ≤ 4 :=
    ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small (shape (nativeContext ctx prior reached)) := by
    refine ⟨width,?_,?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  have tables := (NativeGoldKeySwitchExtraction.program_origin (nativeContext ctx prior reached)
    ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory world work (.done progress)
    (initialized_native ctx memory world prior reached work progress computed)).tables
  refine NativeGoldKeySwitchTableDecoder.decodeTables_complete
    (NativeGoldKeySwitchBinding.shared (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.parent)
    (fieldPhase draw.request).pending shared _ reached.product.front.bound.contexts valid ?_ work.tables tables
  intro marker named
  have tail := NativeGoldKeySwitchBindingTail.program_avoiding (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior)
    ctx.monomial.accumulator.radix.ntt.single ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ actual.2
    accumulator.le (bounds ctx prior) bits marker named
  rw [bound.2.2.2.2] at tail
  exact tail.trans (NativeGoldKeySwitchBindingTail.request_avoiding (nativeContext ctx prior reached).parent
    (shape (nativeContext ctx prior reached)) draw.request facts.header shapeSmall marker named)

/-- Standard entry: the public tables of an accepted run are decoded. -/
theorem standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    ¬ConstructedGoldPbsAlgebraicWork.Undecoded decodeTables ctx world prior reached work := by
  rintro ⟨draw,points,facts,wrong⟩
  exact wrong (initialized (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
    (by change 5 ≤ 20; decide +kernel) draw points facts)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableDecoder
