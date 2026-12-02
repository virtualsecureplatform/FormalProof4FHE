module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSingleFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
@[expose] public section

/-! Structural framing of the ZeroCheck transcript that enters the final
single-PCS opening. The retained parent before the extraction is framed by
`ConstructedGoldClassicalKeySwitchFrames.initialized_lookup`; the extraction
ZeroCheck extends it by valid frames. Hence the native framing domain
`SingleOpeningAvailability.Framed` of the final opening holds for every
accepted run with public-key radix width at most twenty bits, in particular
for every accepted standard-entry run.

Claimed: these deterministic framing facts only. Not claimed: any probability
bound, any decoder refinement, or any statement about rejected runs. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionZeroFrames
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open ConstructedGoldClassicalExtractionOrigin (context)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The extraction ZeroCheck extends the retained parent by valid frames. -/
theorem initialized_extension {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Extends reached.completed.batches.parent work.machine.inner.state.transcript := by
  let native := nativeContext ctx prior reached
  have executed := initialized_native ctx memory world prior reached work progress computed
  have original := NativeGoldKeySwitchExtraction.program_origin native ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) executed
  have width : (native.input.parameters 0).width.val ≤ 4 :=
    ClassicalGoldParameterBounds.stage_width ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldKeySwitchExtraction.shape native) := by
    refine ⟨width,?_,?_⟩
    · change 2 ≤ 2^21; decide +kernel
    · change max 2 (max 1 0) ≤ 1024; decide +kernel
  change Extends native.parent work.machine.inner.state.transcript
  rw [original.machine]
  exact NativeGoldSingleZeroTranscriptExtension.execute_extension native.parent _ native.input.proof.extraction.zero
    native.zeroFuel world shapeSmall

/-- The transcript entering the final single-PCS opening is framed. -/
theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20) :
    Framed work.machine.inner.state.transcript :=
  NativeTranscriptFraming.of_extension
    (ConstructedGoldClassicalKeySwitchFrames.initialized_lookup ctx memory world prior reached work progress computed bits)
    (initialized_extension ctx memory world prior reached work progress computed)

/-- The native framing domain of the final single-PCS opening holds. -/
theorem initialized_single {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (bits : ctx.monomial.accumulator.radix.ntt.switching.config.bits.val ≤ 20) :
    SingleOpeningAvailability.Framed (context ctx prior reached work) := by
  obtain ⟨_,_,_,_,_,_,framed⟩ :=
    ConstructedGoldClassicalExtractionSingleFrames.initialized ctx memory world prior reached work progress computed
  exact framed (initialized ctx memory world prior reached work progress computed bits)

/-- Standard entry: the ZeroCheck transcript of an accepted run is framed. -/
theorem standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    Framed work.machine.inner.state.transcript :=
  initialized (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
    (by change 5 ≤ 20; decide +kernel)

/-- Standard entry: the final single-PCS opening of an accepted run is framed. -/
theorem standard_single {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    SingleOpeningAvailability.Framed (context (ConstructedGoldClassicalStandardEntry.original ctx) prior reached work) :=
  initialized_single (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
    (by change 5 ≤ 20; decide +kernel)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionZeroFrames
