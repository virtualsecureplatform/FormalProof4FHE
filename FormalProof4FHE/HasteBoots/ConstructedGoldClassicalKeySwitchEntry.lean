module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
@[expose] public section

/-! Initialized complete-PBS continuation through the final key switch.
The original public output key, bound final accumulator and requested output
are retained. Final roles eleven through sixteen are original borrows. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (Memory : Type) where
  monomial : ConstructedGoldClassicalMonomialEntry.Context Memory
  proof : NativeGoldKeySwitchWire.Proof
structure Prefix (Memory : Type) where
  prior : ConstructedGoldClassicalMonomialEntry.Prefix Memory
  context : NativeGoldMonomialPreparation.Context
  work : NativeGoldMonomialProgram.Work Memory
  progress : Progress Memory
def Prefix.outcome {Memory : Type} (prior : Prefix Memory) : ConstructedGoldClassicalMonomialEntry.Outcome Memory :=
  .verification prior.prior prior.context (.verification prior.work (.done prior.progress))
def nativeContext {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) : NativeGoldKeySwitchProgram.Context :=
  let original := ctx.monomial.accumulator.radix.ntt
  let pp := ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator
  ⟨⟨⟨fun i => pp ⟨11+i.val,by have := i.isLt; omega⟩,original.switching,prior.prior.built.final,
      original.statement.outputA,original.statement.outputB,ctx.proof⟩,original.runtime.tables,prior.progress.parent,
      original.runtime.zeroFuel,original.runtime.fieldFuel,original.runtime.workerFuel⟩,
    ctx.monomial.accumulator.radix.lookupFuel,ctx.monomial.accumulator.radix.equalityFuel,ctx.monomial.accumulator.radix.scalarFuel⟩
inductive Outcome (Memory : Type) where
  | prior (result : ConstructedGoldClassicalMonomialEntry.Outcome Memory)
  | verification (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
def afterMonomial {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalMonomialEntry.Outcome Memory → Program (Outcome Memory)
  | .verification prior context (.verification work (.done progress)) =>
      let before : Prefix Memory := ⟨prior,context,work,progress⟩
      bind (NativeGoldKeySwitchProgram.program (nativeContext ctx before) ctx.monomial.accumulator.radix.ntt.single
        ctx.monomial.accumulator.radix.ntt.batch progress.memory) (fun result => .pure (.verification before result))
  | previous => .pure (.prior previous)
def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) (afterMonomial ctx)
theorem after_origin {Memory : Type} (ctx : Context Memory) (previous : ConstructedGoldClassicalMonomialEntry.Outcome Memory)
    (world : World) (prior : Prefix Memory) (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (afterMonomial ctx previous) world).run.1 = .verification prior result) :
    previous = prior.outcome ∧
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
        ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.1 = result := by
  unfold afterMonomial at computed
  split at computed
  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
    cases computed
    exact ⟨rfl,rfl⟩
  · cases computed
theorem program_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (result : NativeGoldKeySwitchProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.1 = prior.outcome ∧
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
        ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  exact after_origin ctx _ world prior result computed
theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    progress.receipts.length = 1 ∧ reached.product.front.input.receipts.length = 1 ∧
      reached.product.ntt.receipts.length = reached.product.front.bound.digits.val+1 ∧
      prior.progress.receipts.length = 2 ∧ prior.work.ntt.receipts.length = 2 ∧ prior.prior.progress.receipts.length = 7 ∧
      prior.prior.radix.receipts.length = 2 ∧ prior.prior.ntt.receipts.length = 17 ∧ prior.prior.prior.progress.receipts.length = 33 := by
  have origin := program_origin ctx memory world prior _ computed
  have previous := ConstructedGoldClassicalMonomialEntry.initialized ctx.monomial memory world prior.prior prior.context prior.work prior.progress origin.1
  have native := NativeGoldKeySwitchProgram.initialized (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached work progress origin.2
  exact ⟨native.2.2.1,native.1,native.2.1,previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,previous.2.2.2.2.1,previous.2.2.2.2.2.1⟩
theorem initialized_sources {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (nativeContext ctx prior).front.input.accumulator = ctx.monomial.accumulator.radix.ntt.proof.payload.sources.finalAccumulator ∧
      (nativeContext ctx prior).front.input.key = ctx.monomial.accumulator.radix.ntt.switching ∧
      (nativeContext ctx prior).front.input.outputA = ctx.monomial.accumulator.radix.ntt.statement.outputA ∧
      (nativeContext ctx prior).front.input.outputB = ctx.monomial.accumulator.radix.ntt.statement.outputB ∧
      List.ofFn (nativeContext ctx prior).front.input.parameters =
        [ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 11,
         ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 12,
         ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 13,
         ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 14,
         ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 15,
         ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 16] := by
  have origin := program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ origin.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have built := ConstructedGoldClassicalAccumulatorEntry.build_spec ctx.monomial.accumulator prior.prior.prior prior.prior.built accumulator.2.1
  exact ⟨built.2.2.2.2,rfl,rfl,rfl,rfl⟩
theorem initialized_dimensions {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (nativeContext ctx prior).front.input.key.config.n.val = 1024 ∧ (nativeContext ctx prior).front.input.key.config.lwe.val = 728 ∧
      (nativeContext ctx prior).front.input.accumulator.val.length = 2048 ∧ (nativeContext ctx prior).front.input.outputA.val.length = 728 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have origin := program_origin ctx memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin ctx.monomial memory world prior.prior prior.context _ origin.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin ctx.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin ctx.monomial.accumulator.radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt _ accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin original memory world prior.prior.prior prior.prior.shape _ radix.1
  have constructed := ConstructedGoldClassicalPbsEntry.program_origin original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world prior.prior.prior.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin prior.prior.prior.profile (NativeGoldPbsParameters.retained original.bundle)
    (ConstructedGoldClassicalPbsEntry.expected original.id original.lutStep original.repetitions original.binary original.switching)
    original.statement original.proof original.runtime original.single memory world prior.prior.prior.parent prior.prior.prior.inputs _ constructed.2
  have publicInputs := NativeGoldPbsPublicInputs.build_spec _ _ _ outer.2.2.2.2.2.2.1
  have inner := NativeGoldPbsHadamardEntry.program_origin (NativeGoldPbsParameters.retained original.bundle) _ original.statement original.proof.payload
    (NativeGoldClassicalPbsEntry.execution original.runtime prior.prior.prior.parent) original.single memory world
    prior.prior.prior.binding prior.prior.prior.keys prior.prior.prior.built _ outer.2.2.2.2.2.2.2
  have binding := NativeGoldPbsInnerBinding.start_origin (NativeGoldPbsParameters.retained original.bundle) _ original.statement original.proof.payload.sources _ world prior.prior.prior.binding inner.1
  obtain ⟨_,_,_,counts⟩ := binding.2.1
  simp only [NativeGoldPbsInnerBinding.counts,Bool.and_eq_true,decide_eq_true_eq] at counts
  have accumulatorLength : (nativeContext ctx prior).front.input.accumulator.val.length = 2048 := by
    rw [(initialized_sources ctx memory world prior reached work progress computed).1]
    exact counts.2
  have outputLength : (nativeContext ctx prior).front.input.outputA.val.length = 728 := publicInputs.2.2.1
  have native := NativeGoldKeySwitchProgram.program_origin _ original.single original.batch prior.progress.memory world reached _ origin.2
  have front := NativeGoldKeySwitchPrefix.program_origin _ original.single original.batch prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBinding.binding_origin _ _ world reached.product.front.bound front.bound
  obtain ⟨count,preflightAt⟩ := bound.1
  have preflight := NativeGoldKeySwitchBinding.preflight_origin _ world count preflightAt
  have dimensions := preflight.2.2.1
  simp only [NativeGoldKeySwitchWire.dimensions,decide_eq_true_eq] at dimensions
  exact ⟨by omega,by omega,accumulatorLength,outputLength⟩
theorem initialized_sampling {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    reached.product.front.work.sampled.entries.length = 9 ∧
      ∃ draw points, NativeGoldSingleEqualityData.Facts world (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached).parent
        (NativeGoldKeySwitchExtraction.shape (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)) work.machine.inner draw points ∧
        draw.coefficients.values.length = 32 ∧ points.length = 4 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have origin := program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin _ original.single original.batch prior.progress.memory world reached _ origin.2
  have front := NativeGoldKeySwitchPrefix.program_origin _ original.single original.batch prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ native.front
  have input := NativeGoldKeySwitchInput.initialized _ original.single prior.progress.memory world reached.product.front.work reached.product.front.input front.input
  have inputGeometry := ClassicalGoldRoleBundle.stage_geometry original.bundle .finalInput
  have outputGeometry := ClassicalGoldRoleBundle.stage_geometry original.bundle .finalCoefficients
  obtain ⟨draw,points,facts⟩ := NativeGoldKeySwitchExtraction.initialized_equalities _ original.single reached.completed.batches.memory world work progress native.extraction
  have vars : (NativeGoldKeySwitchExtraction.shape (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)).numVariables.val = 9 := outputGeometry.1
  have width : (NativeGoldKeySwitchExtraction.shape (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)).width.val = 4 := outputGeometry.2.1
  exact ⟨input.2.1.trans inputGeometry.1,draw,points,facts,by simpa only [vars,width] using facts.sampleSize,
    by simpa only [width] using facts.count⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry
