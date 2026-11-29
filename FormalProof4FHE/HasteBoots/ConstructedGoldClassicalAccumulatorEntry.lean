module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
@[expose] public section

/-! Continue initialized classical PBS after both decomposition lookups.
The public initial buffer is the wrapper's computed object; final words and
all seven roots are the original bound proof fields. Original allocated
accumulator/coefficient/input parameter roles are retained in native order. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry
open NativeGoldPbsParameters (retained)
open NativeGoldAccumulatorWire (Shape Proof)
open NativeGoldAccumulatorProgram (Prepared)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Row)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (Memory : Type) where
  radix : ConstructedGoldClassicalRadixEntry.Context Memory
  proof : Proof
def parameters {Memory : Type} (ctx : Context Memory) := retained ctx.radix.ntt.bundle
def setup {Memory : Type} (ctx : Context Memory) :=
  (ConstructedGoldClassicalPbsEntry.expected ctx.radix.ntt.id ctx.radix.ntt.lutStep ctx.radix.ntt.repetitions ctx.radix.ntt.binary ctx.radix.ntt.switching).inner
def accumulatorFrom (pp : NativeGoldPbsParameters.Roles) (original : NativeGoldPbsSetupWire.Sources)
    (i : Fin 4) : Option (Oracle Stored) :=
  (original.accumulators.val[i.val]?).map (fun root =>
    ⟨pp ⟨6+i.val,by have := i.isLt; omega⟩,root⟩)

def accumulator {Memory : Type} (ctx : Context Memory) (i : Fin 4) : Option (Oracle Stored) :=
  accumulatorFrom (parameters ctx) ctx.radix.ntt.proof.payload.sources i

structure Built where
  accumulators : List (Oracle Stored)
  sources : Vector (Oracle Stored)
  shape : Shape
  initial : Row
  final : Row
def buildFrom (pp : NativeGoldPbsParameters.Roles) (original : NativeGoldPbsSetupWire.Sources)
    (n lwe digits : NativeUsizeMessage.Usize) (input : NativeGoldPbsPublicInputs.Output) : Option Built :=
  ((List.finRange 4).mapM (accumulatorFrom pp original)).bind (fun ac =>
    (original.coefficients.val[2*digits.val]?).bind (fun co =>
      (original.inputs.val[0]?).bind (fun a =>
        (original.inputs.val[1]?).bind (fun b =>
          (NativeGoldNttRelationData.vector (ac++[⟨pp 0,co⟩,⟨pp 3,a⟩,⟨pp 3,b⟩])).bind (fun sources =>
            (NativeGoldAccumulatorWire.construct n lwe).bind (fun shape =>
              (NativeGoldNttRelationData.vector input.initial).map (fun initial =>
                ⟨ac,sources,shape,initial,original.finalAccumulator⟩)))))))
def build {Memory : Type} (ctx : Context Memory) (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) : Option Built :=
  buildFrom (parameters ctx) ctx.radix.ntt.proof.payload.sources (setup ctx).config.n (setup ctx).config.lwe
    prior.built.digits prior.inputs

def nativeContext {Memory : Type} (ctx : Context Memory) (built : Built) (progress : NativeGoldPbsRadixLoop.Progress Memory) : NativeGoldAccumulatorProgram.Context :=
  ⟨ctx.radix.ntt.runtime.tables,progress.parent,built.shape,built.initial,built.final,built.sources,ctx.proof,
    ctx.radix.ntt.runtime.fieldFuel,ctx.radix.ntt.runtime.workerFuel⟩
inductive Outcome (Memory : Type) where
  | prior (result : ConstructedGoldClassicalRadixEntry.Outcome Memory)
  | constructionUnavailable (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
      (ntt : NativeGoldPbsNttLoop.Progress Memory) (radix : NativeGoldPbsRadixLoop.Progress Memory)
  | verification (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
      (ntt : NativeGoldPbsNttLoop.Progress Memory) (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built)
      (result : NativeGoldAccumulatorProgram.Outcome Memory)
def afterRadix {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalRadixEntry.Outcome Memory → Program (Outcome Memory)
  | .verification prior shape ntt (.done radix) => match build ctx prior with
      | none => .pure (.constructionUnavailable prior shape ntt radix)
      | some built => bind (NativeGoldAccumulatorProgram.program (nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory)
          (fun result => .pure (.verification prior shape ntt radix built result))
  | previous => .pure (.prior previous)
def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (ConstructedGoldClassicalRadixEntry.program ctx.radix memory) (afterRadix ctx)

theorem accumulator_spec {Memory : Type} (ctx : Context Memory) (i : Fin 4) (source : Oracle Stored) (computed : accumulator ctx i = some source) :
    source.parameters = parameters ctx ⟨6+i.val,by have := i.isLt; omega⟩ ∧
      ctx.radix.ntt.proof.payload.sources.accumulators.val[i.val]? = some source.root := by
  obtain ⟨root,rootAt,same⟩ := Option.map_eq_some_iff.mp computed
  cases same
  exact ⟨rfl,rootAt⟩
theorem buildFrom_spec (pp : NativeGoldPbsParameters.Roles) (original : NativeGoldPbsSetupWire.Sources)
    (n lwe digits : NativeUsizeMessage.Usize) (input : NativeGoldPbsPublicInputs.Output) (built : Built)
    (computed : buildFrom pp original n lwe digits input = some built) :
    List.Forall₂ (fun i source => accumulatorFrom pp original i = some source) (List.finRange 4) built.accumulators ∧
      (∃ co a b, original.coefficients.val[2*digits.val]? = some co ∧
        original.inputs.val[0]? = some a ∧ original.inputs.val[1]? = some b ∧
        built.sources.val = built.accumulators++[⟨pp 0,co⟩,⟨pp 3,a⟩,⟨pp 3,b⟩]) ∧
      NativeGoldAccumulatorWire.construct n lwe = some built.shape ∧
      built.initial.val = input.initial ∧ built.final = original.finalAccumulator := by
  obtain ⟨ac,acAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨co,coAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,aAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,bAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨sources,sourcesAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨shape,shapeAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨initial,initialAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact ⟨NativeGoldNttRelationData.mapM_related _ _ _ acAt,
    ⟨co,a,b,coAt,aAt,bAt,NativeGoldNttRelationData.vector_spec _ _ sourcesAt⟩,
    shapeAt,NativeGoldNttRelationData.vector_spec _ _ initialAt,rfl⟩
theorem build_spec {Memory : Type} (ctx : Context Memory) (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (built : Built)
    (computed : build ctx prior = some built) :
    List.Forall₂ (fun i source => accumulator ctx i = some source) (List.finRange 4) built.accumulators ∧
      (∃ co a b, ctx.radix.ntt.proof.payload.sources.coefficients.val[2*prior.built.digits.val]? = some co ∧
        ctx.radix.ntt.proof.payload.sources.inputs.val[0]? = some a ∧ ctx.radix.ntt.proof.payload.sources.inputs.val[1]? = some b ∧
        built.sources.val = built.accumulators++[⟨parameters ctx 0,co⟩,⟨parameters ctx 3,a⟩,⟨parameters ctx 3,b⟩]) ∧
      NativeGoldAccumulatorWire.construct (setup ctx).config.n (setup ctx).config.lwe = some built.shape ∧
      built.initial.val = prior.inputs.initial ∧ built.final = ctx.radix.ntt.proof.payload.sources.finalAccumulator :=
  buildFrom_spec (parameters ctx) ctx.radix.ntt.proof.payload.sources (setup ctx).config.n (setup ctx).config.lwe
    prior.built.digits prior.inputs built computed

theorem build_parameters {Memory : Type} (ctx : Context Memory) (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (built : Built)
    (computed : build ctx prior = some built) : built.sources.val.map Oracle.parameters =
    [parameters ctx 6,parameters ctx 7,parameters ctx 8,parameters ctx 9,parameters ctx 0,parameters ctx 3,parameters ctx 3] := by
  have facts := build_spec ctx prior built computed
  obtain ⟨co,a,b,_,_,_,sourcesAt⟩ := facts.2.1
  have original : built.accumulators.map Oracle.parameters = (List.finRange 4).map
      (fun i => parameters ctx ⟨6+i.val,by have := i.isLt; omega⟩) := by
    have related := facts.1
    generalize List.finRange 4 = indices at related ⊢
    generalize built.accumulators = sources at related ⊢
    induction related with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons,(accumulator_spec _ _ _ head).1,ih]
  rw [sourcesAt,List.map_append,original]
  rfl

theorem after_origin {Memory : Type} (ctx : Context Memory) (previous : ConstructedGoldClassicalRadixEntry.Outcome Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (result : NativeGoldAccumulatorProgram.Outcome Memory)
    (computed : (run (afterRadix ctx previous) world).run.1 = .verification prior shape ntt radix built result) :
    previous = .verification prior shape ntt (.done radix) ∧ build ctx prior = some built ∧
      (run (NativeGoldAccumulatorProgram.program (nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory) world).run.1 = result := by
  cases previous <;> try contradiction
  rename_i actualPrior actualShape actualNtt status
  cases status with
  | unavailable _ _ => cases computed
  | stopped _ _ _ => cases computed
  | done progress =>
      unfold afterRadix at computed
      cases builtAt : build ctx actualPrior with
      | none => simp only [builtAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some actualBuilt =>
          simp only [builtAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          cases computed
          exact ⟨rfl,builtAt,rfl⟩
theorem program_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (result : NativeGoldAccumulatorProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built result) :
    (run (ConstructedGoldClassicalRadixEntry.program ctx.radix memory) world).run.1 = .verification prior shape ntt (.done radix) ∧
      build ctx prior = some built ∧
      (run (NativeGoldAccumulatorProgram.program (nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  exact after_origin ctx _ world prior shape ntt radix built result computed

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built (.verification work (.done progress))) :
    progress.receipts.length = 7 ∧ radix.receipts.length = 2 ∧ ntt.receipts.length = 17 ∧ prior.progress.receipts.length = 33 ∧
      NativeGoldAccumulatorProgram.Facts (nativeContext ctx built radix) ctx.radix.ntt.batch radix.memory world work progress ∧
      built.initial.val = prior.inputs.initial ∧ built.final = ctx.radix.ntt.proof.payload.sources.finalAccumulator := by
  have origin := program_origin ctx memory world prior shape ntt radix built _ computed
  have previous := ConstructedGoldClassicalRadixEntry.initialized ctx.radix memory world prior shape ntt radix origin.1
  have native := NativeGoldAccumulatorProgram.initialized _ ctx.radix.ntt.batch radix.memory world work progress origin.2.2
  have count := NativeGoldAccumulatorProgram.initialized_count _ ctx.radix.ntt.batch radix.memory world work progress origin.2.2
  have objects := build_spec ctx prior built origin.2.1
  exact ⟨count,previous.1,previous.2.2.1,previous.2.2.2.1,native,objects.2.2.2⟩
theorem initialized_shape {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (result : NativeGoldAccumulatorProgram.Outcome Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built result) :
    built.shape.polynomialSize.val = 1024 ∧ built.shape.rounds.val = 728 ∧ built.shape.paddedRounds.val = 1024 ∧
      NativeGoldAccumulatorWire.rowVariables built.shape = 10 := by
  have origin := program_origin ctx memory world prior shape ntt radix built result computed
  have fields := NativeGoldAccumulatorWire.construct_spec _ _ built.shape (build_spec ctx prior built origin.2.1).2.2.1
  have n : built.shape.polynomialSize.val = 1024 := congrArg Fin.val fields.1
  have rounds : built.shape.rounds.val = 728 := congrArg Fin.val fields.2.1
  have padded : built.shape.paddedRounds.val = 1024 := fields.2.2.1.trans (by
    change 2^(NativeGoldBlockCode.nextLog 728) = 1024
    decide +kernel)
  exact ⟨n,rounds,padded,by simp only [NativeGoldAccumulatorWire.rowVariables,padded]; decide +kernel⟩
theorem initialized_queries {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built (.verification work (.done progress))) :
    work.queries.compression.entries.length = 19 ∧ work.queries.packed.val.map (fun family => family.val.length) = [13,1,3,2,1,1,1] ∧
      ∀ entry ∈ work.queries.compression.entries, entry.1.request.count.val = 4 := by
  have origin := program_origin ctx memory world prior shape ntt radix built _ computed
  have facts := (initialized ctx memory world prior shape ntt radix built work progress computed).2.2.2.2.1
  have parametersAt := build_parameters ctx prior built origin.2.1
  have binding := NativeGoldAccumulatorWire.binding_origin _ _ _ _ _ world work.queries.bound facts.origin.bound
  have first : work.queries.bound.first.parameters = parameters ctx 6 := by
    have head := congrArg List.head? parametersAt
    have firstAt : built.sources.val.head? = some work.queries.bound.first := binding.1
    simp only [List.head?_map,firstAt,Option.map_some,List.head?_cons] at head
    exact Option.some.inj head
  have source := ClassicalGoldRoleBundle.stage_geometry ctx.radix.ntt.bundle (.accumulator 0)
  have vars : work.queries.bound.first.parameters.numVariables.val = 19 := by rw [first]; exact source.1
  have width : work.queries.bound.first.parameters.width.val = 4 := by rw [first]; exact source.2.1
  have dimensions := initialized_shape ctx memory world prior shape ntt radix built _ computed
  refine ⟨facts.draws.trans vars,by simpa only [nativeContext,dimensions.2.2.2] using facts.queryCounts,?_⟩
  intro entry member
  exact (congrArg Fin.val (facts.requests entry member).2).trans width

theorem initialized_lanes {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (radix : NativeGoldPbsRadixLoop.Progress Memory) (built : Built) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt radix built (.verification work (.done progress))) :
    work.expected.width.val = 4 ∧ ∀ i < 4, NativeGoldAccumulatorChecks.LaneFacts work.expected ctx.proof.values i := by
  have facts := (initialized ctx memory world prior shape ntt radix built work progress computed).2.2.2.2.1
  have queries := initialized_queries ctx memory world prior shape ntt radix built work progress computed
  cases entriesAt : work.queries.compression.entries with
  | nil =>
      have impossible := queries.1
      simp only [entriesAt,List.length_nil] at impossible
      omega
  | cons draw rest =>
      have member : draw ∈ work.queries.compression.entries := by rw [entriesAt]; exact List.mem_cons_self
      have count := queries.2.2 draw member
      have sourceWidth := (congrArg Fin.val (facts.requests draw member).2).symm.trans count
      have width := facts.width.trans sourceWidth
      exact ⟨width,fun i bound => facts.lanes i (by rw [width]; exact bound)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry
