module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductExposure
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAlgebraicExposure
@[expose] public section

/-! Deterministic preparation for charging the equality-point event of the
key-product ZeroCheck of the final key switch, mirroring
`ConstructedGoldPbsAlgebraicExposure.ambient`. The equality stream of the
product ZeroCheck starts from the transcript that binds the 27 source keys
(`prepared.parent`).

Claimed: for an accepted key-switch entry run observed by an ambient program,
the equality stream of the product ZeroCheck has a first positive read in the
ambient history, its input retains every source key mentioned by the binding
transcript, and an equality miss for arbitrary candidate tables is an event
of the original base-field collector on that stream. The shape has width 4
and 9 variables, so the stream has 32 coordinates as for the extraction.

Not claimed: any probability or work bound; that the 27 source keys are
mentions of the binding transcript in the sense of `NativeParentLedger.direct`;
a slice family computed from the stream input; anything about the
first-reduction hiding and tail-round root events. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityExposure
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionOrigin (entry)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

/-- The product shape of an accepted run has width 4 and 9 variables. -/
theorem geometry {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    reached.product.context.shape.width.val = 4 ∧ reached.product.context.shape.numVariables.val = 9 := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have preflight := NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified
  have sourceWidths := ((NativeGoldRelationPreflight.sourceCheck_iff _ _).mp preflight.2.1).2.2.2
  obtain ⟨source,found,parameters⟩ := ConstructedGoldPbsIncrementSplit.slot_source ctx memory world prior reached work progress
    computed 0 (by omega)
  have same := sourceWidths source (List.mem_of_getElem? found)
  have shaped := ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  constructor
  · rw [← same.2,parameters]
    exact shaped.2.1
  · rw [← same.1,parameters]
    exact shaped.1

/-- The equality stream of the accepted product ZeroCheck is first read at a
located position of every program whose history contains the verifier's
observations. Its input retains the source keys mentioned by the binding
transcript, and a missed slice is an event of the original collector. -/
theorem ambient {Memory A : Type} (ctx : Context Memory) (memory : Memory) (world : World) (outer : Program A)
    (observed : (run (program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ draw points, ∃ _ : NativeGoldSingleEqualityData.Facts world reached.product.prepared.parent reached.product.context.shape
        reached.product.machine.inner draw points,
      Nonempty (ProgramFirstStreamRead.First outer world (fieldPhase draw.request).pending.input) ∧
        (NativeParentLedger.direct reached.product.prepared.parent.input).Sublist
          (NativeParentLedger.direct (fieldPhase draw.request).pending.input) ∧
        ∀ admitted source received
          (count : received.length = reached.product.context.shape.width.val)
          (widths : ∀ point ∈ received, point.length = reached.product.context.shape.numVariables.val-1),
          reached.product.machine.inner.state.equalities = [received] →
          NativeGoldSingleZeroRecovery.EqualityMiss reached.product.context.shape admitted received count widths source →
          ∃ budget, (NativeGoldEqualityVectorLaw.values reached.product.context.shape.width.val
            (reached.product.context.shape.numVariables.val-1) budget (fieldPhase draw.request) world).elim False
              (NativeGoldEqualityVectorLaw.Miss (NativeGoldSingleEqualityValues.slices reached.product.context.shape admitted source)) := by
  classical
  let original := ctx.monomial.accumulator.radix.ntt
  have shaped := geometry ctx memory world prior reached work progress computed
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have entered := ConstructedGoldPbsProductFrames.product_entry (nativeContext ctx prior).front original.single original.batch
    prior.progress.memory world reached.product native.front dimensions.2.2.1.le dimensions.2.2.2.le
    (ConstructedGoldPbsProductFrames.bounds ctx prior)
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨before,preparedAt,machineAt,finished,_,_,_⟩ := NativeGoldRelationVerification.program_origin reached.product.context
    original.single reached.product.ntt.memory world reached.product.prepared reached.product.machine reached.product.claim
    reached.product.query reached.product.parent _ front.verified
  have preflight := NativeGoldRelationTranscriptExtension.preflight reached.product.context world before reached.product.prepared
    preparedAt entered.2.1 entered.2.2.1
  have framed : NativeTranscriptFraming.Framed reached.product.prepared.parent :=
    NativeTranscriptFraming.of_extension frames (entered.1.trans preflight)
  have complete : (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).1.inner.control =
      .finished [reached.product.claim] := by
    rw [← machineAt]
    exact finished
  obtain ⟨draw,points,facts,source,budget,sampled⟩ := NativeGoldSingleEqualityValues.initialized reached.product.prepared.parent
    reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel world [reached.product.claim] complete
  rw [← machineAt] at facts
  have count : draw.request.count.val = 32 := facts.header.2.2.2.trans (by rw [shaped.1,shaped.2])
  have inRelation : (execute reached.product.context.shape reached.product.context.proof.zero reached.product.context.zeroFuel
      (initial reached.product.prepared.parent reached.product.context.shape reached.product.context.proof.zero) world).2.Sublist
      (run (NativeGoldRelationVerification.program reached.product.context original.single reached.product.ntt.memory) world).run.2 := by
    rw [NativeGoldRelationVerification.program_observations reached.product.context original.single reached.product.ntt.memory world
      reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent _ front.verified]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have inPrefix : (run (NativeGoldRelationVerification.program reached.product.context original.single reached.product.ntt.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchNttHistory.observations (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
      reached.product.front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have inSwitch : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) original.single original.batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2]
    exact List.sublist_append_left _ _
  have inside := NativeFieldCollectorLogs.mono source (((inRelation.trans inPrefix).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed))
  have first := NativeFieldCollectorLogs.first outer inside facts.completed.2.1 (by omega) (by decide +kernel)
  have kept := NativeGoldSingleEqualitySources.parent_sources reached.product.prepared.parent reached.product.context.shape
    draw.request facts.header
    (NativeGoldSingleZeroFrameBounds.shape_fits _ entered.2.1.2.1 (entered.2.1.2.2.trans (by decide +kernel))) framed
  refine ⟨draw,points,facts,first,kept,?_⟩
  intro admitted candidate received count widths stored miss
  have samePoints : received = points := (List.cons.inj (stored.symm.trans facts.stored)).1
  subst received
  refine ⟨budget,?_⟩
  rw [sampled]
  exact NativeGoldSingleEqualityValues.miss_event reached.product.context.shape admitted points facts.count facts.widths candidate miss

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductEqualityExposure
