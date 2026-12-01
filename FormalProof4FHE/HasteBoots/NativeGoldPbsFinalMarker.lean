module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPrefixMarker
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds
import all Init.Data.String.Defs
@[expose] public section

/-! The remaining native v12 verifier stages consume the parent, memory and
public data from the original prefix. The final context borrows the native
role allocation and the original switching key and requested output. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsFinalMarker
open NativeGoldKeySwitchInputAncestor (marker marker_pcs marker_batch marker_ntt marker_zero)
open NativeGoldPbsPrefixMarker (roles role_bounds)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (Memory : Type) where
  prefixContext : NativeGoldPbsPrefixMarker.Context Memory
  accumulator : NativeGoldAccumulatorWire.Proof
  monomial : NativeGoldMonomialWire.Proof
  switching : NativeGoldKeySwitchWire.Proof

structure Ready (Memory : Type) where
  context : NativeGoldKeySwitchProgram.Context
  memory : Memory

def buildAccumulator {Memory : Type} (ctx : Context Memory) (prior : NativeGoldPbsPrefixMarker.Reached Memory) :=
  let original := ctx.prefixContext
  let config := original.setup.inner.config
  ConstructedGoldClassicalAccumulatorEntry.buildFrom (roles original.bundle) original.proof.payload.sources
    config.n config.lwe prior.hadamard.digits prior.inputs

def accumulatorContext {Memory : Type} (ctx : Context Memory) (prior : NativeGoldPbsPrefixMarker.Reached Memory)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built) : NativeGoldAccumulatorProgram.Context :=
  let runtime := ctx.prefixContext.runtime
  ⟨runtime.tables, prior.radix.parent, built.shape, built.initial, built.final, built.sources, ctx.accumulator,
    runtime.fieldFuel, runtime.workerFuel⟩

def monomialContext {Memory : Type} (ctx : Context Memory) (prior : NativeGoldPbsPrefixMarker.Reached Memory)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built) (progress : NativeGoldNttRelationOpenings.Progress Memory) :
    Option NativeGoldMonomialPreparation.Context :=
  let original := ctx.prefixContext
  (NativeGoldNttRelationData.vector (built.accumulators.take 2)).map (fun coefficients =>
    ⟨original.runtime.tables, progress.parent, prior.inputs.plan, roles original.bundle 10, coefficients,
      ctx.monomial, original.runtime.zeroFuel, original.runtime.fieldFuel, original.runtime.workerFuel⟩)

def finalContext {Memory : Type} (ctx : Context Memory) (built : ConstructedGoldClassicalAccumulatorEntry.Built)
    (progress : NativeGoldRelationOpenings.Progress Memory) : NativeGoldKeySwitchProgram.Context :=
  let original := ctx.prefixContext
  ⟨⟨⟨fun index => roles original.bundle ⟨11 + index.val, by have := index.isLt; omega⟩,
      original.setup.inner.ks, built.final, original.statement.outputA, original.statement.outputB, ctx.switching⟩,
    original.runtime.tables, progress.parent, original.runtime.zeroFuel, original.runtime.fieldFuel, original.runtime.workerFuel⟩,
    original.lookupFuel, original.equalityFuel, original.scalarFuel⟩

def afterMonomial {Memory : Type} (ctx : Context Memory) (built : ConstructedGoldClassicalAccumulatorEntry.Built) :
    NativeGoldMonomialProgram.Outcome Memory → Program (Option (Ready Memory))
  | .verification _ (.done progress) => .pure (some ⟨finalContext ctx built progress, progress.memory⟩)
  | _ => .pure none

def afterAccumulator {Memory : Type} (ctx : Context Memory) (prior : NativeGoldPbsPrefixMarker.Reached Memory)
    (built : ConstructedGoldClassicalAccumulatorEntry.Built) :
    NativeGoldAccumulatorProgram.Outcome Memory → Program (Option (Ready Memory))
  | .verification _ (.done progress) =>
    match monomialContext ctx prior built progress with
    | none => .pure none
    | some native => bind (NativeGoldMonomialProgram.program native ctx.prefixContext.batch ctx.prefixContext.single
        progress.memory) (afterMonomial ctx built)
  | _ => .pure none

def afterRadix {Memory : Type} (ctx : Context Memory) :
    Option (NativeGoldPbsPrefixMarker.Reached Memory) → Program (Option (Ready Memory))
  | none => .pure none
  | some prior =>
    match buildAccumulator ctx prior with
    | none => .pure none
    | some built => bind (NativeGoldAccumulatorProgram.program (accumulatorContext ctx prior built)
        ctx.prefixContext.batch prior.radix.memory) (afterAccumulator ctx prior built)

def prepare {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Option (Ready Memory)) :=
  bind (NativeGoldPbsPrefixMarker.program ctx.prefixContext memory) (afterRadix ctx)

def program {Memory : Type} (ctx : Context Memory) (memory : Memory) :
    Program (Option (Ready Memory × NativeGoldKeySwitchProgram.Outcome Memory)) :=
  bind (prepare ctx memory) (fun ready => match ready with
    | none => .pure none
    | some input => bind (NativeGoldKeySwitchProgram.program input.context ctx.prefixContext.single
        ctx.prefixContext.batch input.memory) (fun output => .pure (some (input, output))))

private theorem ready_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (executed : (run (prepare ctx memory) world).run.1 = some ready) :
    ∃ prior built work accumulator native monomial progress,
      (run (NativeGoldPbsPrefixMarker.program ctx.prefixContext memory) world).run.1 = some prior ∧
      buildAccumulator ctx prior = some built ∧
      (run (NativeGoldAccumulatorProgram.program (accumulatorContext ctx prior built)
        ctx.prefixContext.batch prior.radix.memory) world).run.1 = .verification work (.done accumulator) ∧
      monomialContext ctx prior built accumulator = some native ∧
      (run (NativeGoldMonomialProgram.program native ctx.prefixContext.batch ctx.prefixContext.single
        accumulator.memory) world).run.1 = .verification monomial (.done progress) ∧
      ready = ⟨finalContext ctx built progress, progress.memory⟩ := by
  simp only [prepare, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
  cases priorAt : (run (NativeGoldPbsPrefixMarker.program ctx.prefixContext memory) world).run.1 with
  | none => simp only [priorAt, afterRadix, run, CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | some prior =>
    simp only [priorAt, afterRadix] at executed
    cases buildAt : buildAccumulator ctx prior with
    | none => simp only [buildAt, run, CanonicalTranscriptSampler.run_pure] at executed; cases executed
    | some built =>
      simp only [buildAt, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
      generalize accumulatorAt : (run (NativeGoldAccumulatorProgram.program (accumulatorContext ctx prior built)
        ctx.prefixContext.batch prior.radix.memory) world).run.1 = stage at executed
      unfold afterAccumulator at executed
      split at executed
      next work accumulator =>
        cases nativeAt : monomialContext ctx prior built accumulator with
        | none => simp only [nativeAt, run, CanonicalTranscriptSampler.run_pure] at executed; cases executed
        | some native =>
          simp only [nativeAt, OracleProgram.run_bind, ObservationReplay.run_bind] at executed
          generalize monomialAt : (run (NativeGoldMonomialProgram.program native ctx.prefixContext.batch ctx.prefixContext.single
            accumulator.memory) world).run.1 = stage at executed
          unfold afterMonomial at executed
          split at executed
          next monomial progress =>
            cases executed
            exact ⟨prior, built, work, accumulator, native, monomial, progress, rfl, buildAt, accumulatorAt, nativeAt, monomialAt, rfl⟩
          next => cases executed
      next => cases executed

theorem prepare_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (executed : (run (prepare ctx memory) world).run.1 = some ready) :
    ready.context.front.input.key = ctx.prefixContext.setup.inner.ks := by
  obtain ⟨prior, built, work, accumulator, native, monomial, progress, _, _, _, _, _, rfl⟩ :=
    ready_origin ctx memory world ready executed
  rfl

def RoleBounds {Memory : Type} (ctx : Context Memory) : Prop :=
  ∀ index : Fin 4, (ctx.prefixContext.bundle.specification.roles index).width.val ≤ 4 ∧
    (ctx.prefixContext.bundle.specification.roles index).numVariables.val ≤ 21

structure PublicBounds {Memory : Type} (ctx : Context Memory) : Prop where
  n : ctx.prefixContext.setup.inner.config.n.val = 1024
  lwe : ctx.prefixContext.setup.inner.config.lwe.val = 728
  switching : ctx.prefixContext.setup.inner.ks.roots.val.length ≤ 64
  bits : ctx.prefixContext.setup.inner.config.brBits.val ≤ 20

theorem prepare_facts {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (executed : (run (prepare ctx memory) world).run.1 = some ready)
    (small : RoleBounds ctx) (publicBounds : PublicBounds ctx) :
    NativeTranscriptFraming.Avoids marker ready.context.front.parent ∧
    ready.context.front.input.accumulator.val.length = 2048 ∧
    ready.context.front.input.outputA.val.length = 728 ∧
    ∀ index, ready.context.front.input.parameters index =
      roles ctx.prefixContext.bundle ⟨11 + index.val, by have := index.isLt; omega⟩ := by
  obtain ⟨prior, built, work, accumulator, native, monomial, progress, priorAt, buildAt, accumulatorAt, nativeAt, monomialAt, rfl⟩ :=
    ready_origin ctx memory world ready executed
  let original := ctx.prefixContext
  let config := original.setup.inner.config
  have prefixFacts := NativeGoldPbsPrefixMarker.program_facts original memory world prior priorAt small
    publicBounds.n publicBounds.lwe publicBounds.switching publicBounds.bits
  have constructed := ConstructedGoldClassicalAccumulatorEntry.buildFrom_spec (roles original.bundle)
    original.proof.payload.sources config.n config.lwe prior.hadamard.digits prior.inputs built buildAt
  have shape := NativeGoldAccumulatorWire.construct_spec config.n config.lwe built.shape constructed.2.2.1
  have accumulators (sources : List (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
      (indices : List (Fin 4))
      (related : List.Forall₂ (fun index source => ConstructedGoldClassicalAccumulatorEntry.accumulatorFrom
        (roles original.bundle) original.proof.payload.sources index = some source) indices sources) :
      ∀ source ∈ sources, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    induction related with
    | nil => simp
    | cons named rest ih =>
      intro source member
      rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨root, _, rfl⟩ := Option.map_eq_some_iff.mp named
        exact role_bounds original.bundle small _
      · exact ih source member
  have sourceBounds : ∀ source ∈ built.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    obtain ⟨co, a, b, _, _, _, asBuilt⟩ := constructed.2.1
    intro source member
    rw [asBuilt] at member
    rcases List.mem_append.mp member with old | extra
    · exact accumulators _ _ constructed.1 source old
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at extra
      rcases extra with rfl | rfl | rfl
      · exact role_bounds original.bundle small 0
      · exact role_bounds original.bundle small 3
      · exact role_bounds original.bundle small 3
  have acc := NativeGoldAccumulatorTranscriptExtension.program_avoiding (accumulatorContext ctx prior built)
    original.batch prior.radix.memory world work accumulator accumulatorAt
    (by change built.shape.polynomialSize.val ≤ 1024; rw [shape.1, publicBounds.n])
    (by change NativeGoldAccumulatorWire.rowVariables built.shape ≤ 21
        unfold NativeGoldAccumulatorWire.rowVariables
        rw [shape.2.2.1, publicBounds.lwe]
        decide +kernel)
    sourceBounds marker (by decide +kernel) marker_batch
  obtain ⟨coefficients, _, nativeEq⟩ := Option.map_eq_some_iff.mp nativeAt
  rw [← nativeEq] at monomialAt
  let monomialInput : NativeGoldMonomialPreparation.Context :=
    ⟨original.runtime.tables, accumulator.parent, prior.inputs.plan, roles original.bundle 10, coefficients,
      ctx.monomial, original.runtime.zeroFuel, original.runtime.fieldFuel, original.runtime.workerFuel⟩
  have plan := NativeGoldPublicPlanBounds.build config original.statement prior.inputs prefixFacts.2.1
  have mon := NativeGoldMonomialTranscriptExtension.program_avoiding monomialInput original.batch original.single
    accumulator.memory world monomial progress monomialAt
    (by change prior.inputs.plan.n.val ≤ 1024; rw [plan.1, publicBounds.n])
    (by change prior.inputs.plan.rotations.length ≤ 2^21; rw [plan.2, publicBounds.lwe]; decide +kernel)
    (role_bounds original.bundle small 10) marker (by decide +kernel) (by decide +kernel)
    marker_ntt marker_batch marker_zero marker_pcs
  have output := (NativeGoldPbsPublicInputs.build_spec config original.statement prior.inputs prefixFacts.2.1).2.2.1
  refine ⟨(prefixFacts.1.of_extension acc).of_extension mon, ?_, ?_, fun _ => rfl⟩
  · change built.final.val.length = 2048
    rw [constructed.2.2.2.2, prefixFacts.2.2, publicBounds.n]
  · exact output.trans publicBounds.lwe

theorem verification_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (program ctx memory) world).run.1 = some (ready, .verification reached result)) :
    (run (prepare ctx memory) world).run.1 = some ready ∧
    (run (NativeGoldKeySwitchProgram.program ready.context ctx.prefixContext.single ctx.prefixContext.batch ready.memory)
      world).run.1 = .verification reached result ∧
    (run (NativeGoldKeySwitchProgram.program ready.context ctx.prefixContext.single ctx.prefixContext.batch ready.memory)
      world).run.2.Sublist (run (program ctx memory) world).run.2 := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind] at executed ⊢
  cases readyAt : (run (prepare ctx memory) world).run.1 with
  | none => simp only [readyAt, run, CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | some input =>
    simp only [readyAt, OracleProgram.run_bind, ObservationReplay.run_bind, run, CanonicalTranscriptSampler.run_pure] at executed
    have same := Option.some.inj executed
    have sameReady := congrArg Prod.fst same
    have sameOutcome := congrArg Prod.snd same
    change input = ready at sameReady
    subst input
    refine ⟨rfl, sameOutcome, ?_⟩
    simp only [ OracleProgram.run_bind, ObservationReplay.run_bind, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    exact List.sublist_append_right _ _

theorem selected_pair {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (program ctx memory) world).run.1 = some (ready, .verification reached result))
    (small : RoleBounds ctx) (publicBounds : PublicBounds ctx)
    (domain : (roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128) :
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world,
      Nonempty (ProgramFirstStreamRead.First (program ctx memory) world cut.earlier) ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier := by
  have origin := verification_origin ctx memory world ready reached result executed
  have facts := prepare_facts ctx memory world ready origin.1 small publicBounds
  have framed : NativeTranscriptFraming.Framed ready.context.front.parent := by
    obtain ⟨frames, bytes, valid, _⟩ := facts.1
    exact ⟨frames, bytes, valid⟩
  have rolesSmall (index : Fin 6) :
      (ready.context.front.input.parameters index).width.val ≤ 4 ∧
      (ready.context.front.input.parameters index).numVariables.val ≤ 21 := by
    rw [facts.2.2.2 index]
    exact role_bounds ctx.prefixContext.bundle small _
  have domainAt : (ready.context.front.input.parameters 3).code.blocks.val = 32 := by
    rw [facts.2.2.2 3]
    exact domain
  have quotaAt : (ready.context.front.input.parameters 3).queries.val = 128 := by
    rw [facts.2.2.2 3]
    exact NativeGoldPbsPrefixMarker.roles_queries ctx.prefixContext.bundle quota _
  obtain ⟨cut, first, actual, _, selected⟩ := NativeGoldKeySwitchInputAncestor.original_selected_pair (program ctx memory) ready.context
    ctx.prefixContext.single ctx.prefixContext.batch ready.memory world reached result origin.2.1 origin.2.2
    framed facts.2.1.le facts.2.2.1.le rolesSmall domainAt quotaAt
  exact ⟨cut, first, actual, selected facts.1⟩

theorem selected_cut {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (ready : Ready Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (program ctx memory) world).run.1 = some (ready, .verification reached result))
    (small : RoleBounds ctx) (publicBounds : PublicBounds ctx)
    (domain : (roles ctx.prefixContext.bundle 14).code.blocks.val = 32)
    (quota : ∀ index, (ctx.prefixContext.bundle.specification.roles index).queries.val = 128) :
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world,
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier := by
  obtain ⟨cut, _, _, selected⟩ := selected_pair ctx memory world ready reached result executed small publicBounds domain quota
  exact ⟨cut, selected⟩

open MeasureTheory ProbabilityTheory in
/-- Charge each selected large-support failure against the full native
program's observation count, including the prefix and its prequeries. -/
theorem large_support_lifetime {Memory : Type} (ctx : Context Memory) (memory : Memory) :
    InputIndexedOracle.law {world | ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world,
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      25 ≤ (Finset.univ.image cut.firstDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8} ≤
      ∫⁻ world, ((run (program ctx memory) world).run.2.length : ENNReal) *
        ((1 : ENNReal) / 2^133) ∂InputIndexedOracle.law :=
  NativeGoldKeySwitchInputAncestor.marked_lifetime (program ctx memory)

theorem thin_support_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world)
    (read : ProgramFirstStreamRead.First (program ctx memory) world cut.earlier)
    (actual : NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw)
    (thin : (Finset.univ.image cut.firstDraw).card ≤ 13) :
    ∃ position, NativeFinalColumnOverlapLifetime.firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 13)
      (OracleProgram.runPrefix position (program ctx memory) world).run world := by
  refine ⟨read.position, ?_⟩
  simp only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest, read.selected, Option.elim_some, actual]
  exact thin

theorem thin_reconstruction_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world)
    (thin : (Finset.univ.image cut.laterDraw).card ≤ 13) :
    ∃ position, NativeFinalColumnOverlapLifetime.firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 13)
      (OracleProgram.runPrefix position (program ctx memory) world).run world := by
  have actual := NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world
  have same := Option.some.inj (actual.symm.trans cut.draws)
  refine ⟨cut.first.position, ?_⟩
  simp only [NativeFinalColumnOverlapLifetime.firstReadTest, NativeFinalColumnOverlapLifetime.firstReadPacketTest, cut.first.selected, Option.elim_some, same]
  exact thin

open MeasureTheory ProbabilityTheory in
/-- Both thin-support cases use the same per-stream charge, so taking their
union does not require a second copy of the observation budget. -/
theorem thin_support_lifetime {Memory : Type} (ctx : Context Memory) (memory : Memory) :
    InputIndexedOracle.law {world | ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut (program ctx memory) world,
      (Nonempty (ProgramFirstStreamRead.First (program ctx memory) world cut.earlier) ∧
        NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
        (Finset.univ.image cut.firstDraw).card ≤ 13) ∨
      (Finset.univ.image cut.laterDraw).card ≤ 13} ≤
      ∫⁻ world, ((run (program ctx memory) world).run.2.length : ENNReal) *
        ((1 : ENNReal) / 2^137) ∂InputIndexedOracle.law := by
  apply le_trans (measure_mono ?_) (NativeFinalColumnOverlapLifetime.thin_support_lifetime (program ctx memory))
  rintro world ⟨cut, ⟨⟨read⟩, actual, thin⟩ | thin⟩
  · exact thin_support_observed ctx memory world cut read actual thin
  · exact thin_reconstruction_observed ctx memory world cut thin

end
end FormalProof4FHE.HasteBoots.NativeGoldPbsFinalMarker
