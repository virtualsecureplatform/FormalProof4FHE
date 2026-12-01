module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram
@[expose] public section

/-! Initialized PBS continuation through the public monomial product. The
coefficient sources are the first two original accumulator objects and the
rotation plan is the wrapper's computed public input. Neither is a new input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry
open NativeGoldMonomialProgram (Work)
open NativeGoldRelationOpenings (Result Progress)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (Memory : Type) where
  accumulator : ConstructedGoldClassicalAccumulatorEntry.Context Memory
  proof : NativeGoldMonomialWire.Proof
structure Prefix (Memory : Type) where
  prior : ConstructedGoldClassicalNttEntry.Prefix Memory
  shape : NativeGoldNttRelationWire.Shape
  ntt : NativeGoldPbsNttLoop.Progress Memory
  radix : NativeGoldPbsRadixLoop.Progress Memory
  built : ConstructedGoldClassicalAccumulatorEntry.Built
  work : NativeGoldAccumulatorProgram.Prepared
  progress : NativeGoldNttRelationOpenings.Progress Memory
def Prefix.outcome {Memory : Type} (prior : Prefix Memory) : ConstructedGoldClassicalAccumulatorEntry.Outcome Memory :=
  .verification prior.prior prior.shape prior.ntt prior.radix prior.built (.verification prior.work (.done prior.progress))
def nativeContext {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) : Option NativeGoldMonomialPreparation.Context :=
  (NativeGoldNttRelationData.vector (prior.built.accumulators.take 2)).map (fun coefficients =>
    ⟨ctx.accumulator.radix.ntt.runtime.tables,prior.progress.parent,prior.prior.inputs.plan,
      ConstructedGoldClassicalAccumulatorEntry.parameters ctx.accumulator 10,coefficients,ctx.proof,
      ctx.accumulator.radix.ntt.runtime.zeroFuel,ctx.accumulator.radix.ntt.runtime.fieldFuel,ctx.accumulator.radix.ntt.runtime.workerFuel⟩)
inductive Outcome (Memory : Type) where
  | prior (result : ConstructedGoldClassicalAccumulatorEntry.Outcome Memory)
  | constructionUnavailable (prior : Prefix Memory)
  | verification (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (result : NativeGoldMonomialProgram.Outcome Memory)
def afterAccumulator {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalAccumulatorEntry.Outcome Memory → Program (Outcome Memory)
  | .verification prior shape ntt radix built (.verification work (.done progress)) =>
      let before : Prefix Memory := ⟨prior,shape,ntt,radix,built,work,progress⟩
      match nativeContext ctx before with
      | none => .pure (.constructionUnavailable before)
      | some context => bind (NativeGoldMonomialProgram.program context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single progress.memory)
          (fun result => .pure (.verification before context result))
  | previous => .pure (.prior previous)
def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (ConstructedGoldClassicalAccumulatorEntry.program ctx.accumulator memory) (afterAccumulator ctx)

theorem nativeContext_spec {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context)
    (computed : nativeContext ctx prior = some context) :
    context.tables = ctx.accumulator.radix.ntt.runtime.tables ∧ context.parent = prior.progress.parent ∧
      context.plan = prior.prior.inputs.plan ∧ context.evaluations = ConstructedGoldClassicalAccumulatorEntry.parameters ctx.accumulator 10 ∧
      context.coefficients.val = prior.built.accumulators.take 2 ∧ context.proof = ctx.proof ∧
      context.zeroFuel = ctx.accumulator.radix.ntt.runtime.zeroFuel ∧ context.fieldFuel = ctx.accumulator.radix.ntt.runtime.fieldFuel ∧
      context.workerFuel = ctx.accumulator.radix.ntt.runtime.workerFuel := by
  obtain ⟨coefficients,coefficientsAt,same⟩ := Option.map_eq_some_iff.mp computed
  cases same
  exact ⟨rfl,rfl,rfl,rfl,NativeGoldNttRelationData.vector_spec _ _ coefficientsAt,rfl,rfl,rfl,rfl⟩
theorem after_origin {Memory : Type} (ctx : Context Memory) (previous : ConstructedGoldClassicalAccumulatorEntry.Outcome Memory)
    (world : World) (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (result : NativeGoldMonomialProgram.Outcome Memory)
    (computed : (run (afterAccumulator ctx previous) world).run.1 = .verification prior context result) :
    previous = prior.outcome ∧ nativeContext ctx prior = some context ∧
      (run (NativeGoldMonomialProgram.program context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single prior.progress.memory) world).run.1 = result := by
  unfold afterAccumulator at computed
  split at computed
  · rename_i actualPrior shape ntt radix built work progress
    cases contextAt : nativeContext ctx ⟨actualPrior,shape,ntt,radix,built,work,progress⟩ with
    | none => simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some actualContext =>
        simp only [contextAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
        cases computed
        exact ⟨rfl,contextAt,rfl⟩
  · cases computed
theorem program_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (result : NativeGoldMonomialProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior context result) :
    (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.accumulator memory) world).run.1 = prior.outcome ∧
      nativeContext ctx prior = some context ∧
      (run (NativeGoldMonomialProgram.program context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single prior.progress.memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  exact after_origin ctx _ world prior context result computed
theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior context (.verification work (.done progress))) :
    progress.receipts.length = 2 ∧ work.ntt.receipts.length = 2 ∧ prior.progress.receipts.length = 7 ∧
      prior.radix.receipts.length = 2 ∧ prior.ntt.receipts.length = 17 ∧ prior.prior.progress.receipts.length = 33 ∧
      context.plan = prior.prior.inputs.plan ∧ context.coefficients.val = prior.built.accumulators.take 2 ∧
      context.evaluations = ConstructedGoldClassicalAccumulatorEntry.parameters ctx.accumulator 10 := by
  have origin := program_origin ctx memory world prior context _ computed
  have previous := ConstructedGoldClassicalAccumulatorEntry.initialized ctx.accumulator memory world prior.prior prior.shape prior.ntt prior.radix
    prior.built prior.work prior.progress origin.1
  have native := NativeGoldMonomialProgram.initialized context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single prior.progress.memory world work progress origin.2.2
  have sources := nativeContext_spec ctx prior context origin.2.1
  exact ⟨native.2.1,native.1,previous.1,previous.2.1,previous.2.2.1,previous.2.2.2.1,sources.2.2.1,sources.2.2.2.2.1,sources.2.2.2.1⟩
theorem initialized_terminal {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior context (.verification work (.done progress))) :
    NativeGoldMonomialEvaluation.evaluate ctx.accumulator.radix.ntt.runtime.tables prior.prior.inputs.plan
        (ConstructedGoldClassicalAccumulatorEntry.parameters ctx.accumulator 10).width work.claim.query = some work.terminal.publicValue.val ∧
      work.terminal.query.models = work.claim.query ∧
      NativeGoldPackedTerminal.check (NativeGoldMonomialWire.productShape context.evaluations) work.claim
        (NativeGoldMonomialTerminal.factors work.terminal) = true := by
  have origin := program_origin ctx memory world prior context _ computed
  have native := NativeGoldMonomialProgram.program_origin context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single prior.progress.memory world work (.done progress) origin.2.2
  have terminal := NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ native.terminal
  have sources := nativeContext_spec ctx prior context origin.2.1
  exact ⟨by simpa only [sources.1,sources.2.2.1,sources.2.2.2.1] using terminal.1,terminal.2.2.2.2,terminal.2.2.2.1⟩

theorem initialized_equalities {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (context : NativeGoldMonomialPreparation.Context) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior context (.verification work (.done progress))) :
    context.evaluations.numVariables.val = 19 ∧ context.evaluations.width.val = 4 ∧
      ∃ draw points, NativeGoldSingleEqualityData.Facts world work.ntt.parent (NativeGoldMonomialWire.productShape context.evaluations) work.machine.inner draw points ∧
        draw.coefficients.values.length = 72 ∧ points.length = 4 ∧ ∀ point ∈ points, point.length = 18 := by
  have origin := program_origin ctx memory world prior context _ computed
  have sources := nativeContext_spec ctx prior context origin.2.1
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.accumulator.radix.ntt.bundle .monomial
  have vars : context.evaluations.numVariables.val = 19 := by rw [sources.2.2.2.1]; exact geometry.1
  have width : context.evaluations.width.val = 4 := by rw [sources.2.2.2.1]; exact geometry.2.1
  obtain ⟨draw,points,facts⟩ := NativeGoldMonomialProgram.initialized_equalities context ctx.accumulator.radix.ntt.batch ctx.accumulator.radix.ntt.single prior.progress.memory world work progress origin.2.2
  refine ⟨vars,width,draw,points,facts,?_,?_,?_⟩
  · simpa only [NativeGoldMonomialWire.productShape,vars,width] using facts.sampleSize
  · simpa only [NativeGoldMonomialWire.productShape,width] using facts.count
  · simpa only [NativeGoldMonomialWire.productShape,vars] using facts.widths

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry
