module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction
@[expose] public section

/-! Protocol-12 shared radix verifier: original binding, borrow-root frame,
native common-query linear verifier, then actual registered shared lookup.
The lookup starts at the linear verifier's returned parent and memory. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
open NativeGoldRadixBinding (Input Bound)
open NativeGoldRadixConstruction (Assembly)
open NativeGoldBlockCode (Tables)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeLookupRequestWire (Request)
open NativeGoldLinearWire (Relations)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev LookupProof := NativeSharedLookupProofData.Proof NativeGoldPcsOpening.Opening (Vector NativeGoldBatchOpening.Opening)
structure Proof where
  borrowRoots : Vector Digest
  linear : NativeGoldLinearWire.Proof
  comparisons : LookupProof
structure Runtime where
  tables : Tables
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ
structure Context where
  input : Input
  parent : Transcript
  proof : Proof
  runtime : Runtime
def linearContext (ctx : Context) (assembly : Assembly) (relations : Relations) : NativeGoldLinearProgram.Context :=
  ⟨ctx.runtime.tables,assembly.parent,assembly.linear,relations,ctx.proof.linear,ctx.runtime.fieldFuel,ctx.runtime.workerFuel⟩
structure Reached (Memory : Type) where
  bound : Bound
  assembly : Assembly
  relations : Relations
  linearWork : NativeGoldLinearProgram.Prepared
  linear : NativeGoldRelationOpenings.Progress Memory
  requests : Vector Request
def lookupContext {Memory : Type} (ctx : Context) (reached : Reached Memory) : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening) :=
  ⟨ctx.runtime.tables,reached.assembly.registry,ctx.input.helper,reached.linear.parent,reached.requests,ctx.proof.comparisons,
    ctx.runtime.lookupFuel,ctx.runtime.equalityFuel,ctx.runtime.scalarFuel,ctx.runtime.fieldFuel,ctx.runtime.workerFuel⟩
inductive Outcome (Memory : Type) where
  | bindingRejected
  | assemblyUnavailable (bound : Bound)
  | relationsUnavailable (bound : Bound) (assembly : Assembly)
  | linear (bound : Bound) (assembly : Assembly) (relations : Relations) (result : NativeGoldLinearProgram.Outcome Memory)
  | requestsUnavailable (bound : Bound) (assembly : Assembly) (relations : Relations)
      (work : NativeGoldLinearProgram.Prepared) (progress : NativeGoldRelationOpenings.Progress Memory)
  | lookup (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
def afterLinear {Memory : Type} (ctx : Context) (bound : Bound) (assembly : Assembly) (relations : Relations)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) :
    NativeGoldLinearProgram.Outcome Memory → Program (Outcome Memory)
  | .verification work (.done progress) => match NativeGoldRadixConstruction.requests ctx.input.config with
      | none => .pure (.requestsUnavailable bound assembly relations work progress)
      | some requests =>
          let reached : Reached Memory := ⟨bound,assembly,relations,work,progress,requests⟩
          bind (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch progress.memory)
            (fun result => .pure (.lookup reached result))
  | result => .pure (.linear bound assembly relations result)
def afterBinding {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots with
  | none => .pure (.assemblyUnavailable bound)
  | some assembly => match NativeGoldRadixConstruction.relations ctx.input.config with
      | none => .pure (.relationsUnavailable bound assembly)
      | some relations => bind (NativeGoldLinearProgram.program (linearContext ctx assembly relations) single memory)
          (afterLinear ctx bound assembly relations single batch)
def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldRadixBinding.binding ctx.parent ctx.input) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => afterBinding ctx bound single batch memory)

theorem afterLinear_origin {Memory : Type} (ctx : Context) (bound : Bound) (assembly : Assembly) (relations : Relations)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (previous : NativeGoldLinearProgram.Outcome Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (afterLinear ctx bound assembly relations single batch previous) world).run.1 = .lookup reached result) :
    reached.bound = bound ∧ reached.assembly = assembly ∧ reached.relations = relations ∧
      previous = .verification reached.linearWork (.done reached.linear) ∧
      NativeGoldRadixConstruction.requests ctx.input.config = some reached.requests ∧
      (run (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch reached.linear.memory) world).run.1 = result := by
  cases previous <;> try contradiction
  rename_i work status
  cases status with
  | stopped _ _ _ => cases computed
  | done progress =>
      unfold afterLinear at computed
      cases requestsAt : NativeGoldRadixConstruction.requests ctx.input.config with
      | none => simp only [requestsAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some requests =>
          simp only [requestsAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          cases computed
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem afterBinding_origin {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (afterBinding ctx bound single batch memory) world).run.1 = .lookup reached result) :
    reached.bound = bound ∧ NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots = some reached.assembly ∧
      NativeGoldRadixConstruction.relations ctx.input.config = some reached.relations ∧
      (run (NativeGoldLinearProgram.program (linearContext ctx reached.assembly reached.relations) single memory) world).run.1 =
        .verification reached.linearWork (.done reached.linear) ∧
      NativeGoldRadixConstruction.requests ctx.input.config = some reached.requests ∧
      (run (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch reached.linear.memory) world).run.1 = result := by
  unfold afterBinding at computed
  cases assembled : NativeGoldRadixConstruction.assemble ctx.input bound ctx.proof.borrowRoots with
  | none => simp only [assembled,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some assembly =>
      simp only [assembled] at computed
      cases relationsAt : NativeGoldRadixConstruction.relations ctx.input.config with
      | none => simp only [relationsAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some relations =>
          simp only [relationsAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
          have facts := afterLinear_origin ctx bound assembly relations single batch _ world reached result computed
          exact ⟨facts.1,congrArg some facts.2.1.symm,congrArg some facts.2.2.1.symm,
            by simpa only [facts.2.1,facts.2.2.1] using facts.2.2.2⟩

theorem program_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .lookup reached result) :
    (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 = some reached.bound ∧
      NativeGoldRadixConstruction.assemble ctx.input reached.bound ctx.proof.borrowRoots = some reached.assembly ∧
      NativeGoldRadixConstruction.relations ctx.input.config = some reached.relations ∧
      (run (NativeGoldLinearProgram.program (linearContext ctx reached.assembly reached.relations) single memory) world).run.1 =
        .verification reached.linearWork (.done reached.linear) ∧
      NativeGoldRadixConstruction.requests ctx.input.config = some reached.requests ∧
      (run (NativeGoldLookupVerification.program (lookupContext ctx reached) single batch reached.linear.memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldRadixBinding.binding ctx.parent ctx.input) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt] at computed
      have facts := afterBinding_origin ctx bound single batch memory world reached result computed
      exact ⟨congrArg some facts.1.symm,by simpa only [facts.1] using facts.2⟩

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .lookup reached result) :
    NativeGoldRadixBinding.geometry ctx.input = some reached.bound.geometry ∧
      reached.assembly.borrows = NativeGoldPbsParameters.publicSources ctx.input.borrow ctx.proof.borrowRoots ∧
      reached.assembly.linear.val = ctx.input.source::(ctx.input.digits.val++reached.assembly.borrows.val) ∧
      reached.assembly.registry.val = ctx.input.digits.val++reached.assembly.borrows.val ∧
      NativeGoldLinearProgram.Facts (linearContext ctx reached.assembly reached.relations) single memory world reached.linearWork reached.linear ∧
      reached.linear.receipts.length = 2*reached.bound.geometry.digits.val+2 := by
  have origin := program_origin ctx single batch memory world reached result computed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound origin.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly origin.2.1
  have linear := NativeGoldLinearProgram.initialized _ single memory world reached.linearWork reached.linear origin.2.2.2.1
  have count := NativeGoldLinearProgram.initialized_count _ single memory world reached.linearWork reached.linear origin.2.2.2.1
  refine ⟨bound.1,assembled.2.1,assembled.2.2.1,assembled.2.2.2.1,linear,?_⟩
  rw [count]
  change reached.assembly.linear.val.length = _
  rw [assembled.2.2.1,List.length_cons,List.length_append,geometry.2.1,assembled.2.1]
  simp only [NativeGoldPbsParameters.publicSources,List.length_map,assembled.1]
  omega

structure Completed (Memory : Type) where
  prepared : NativeGoldLookupVerification.Prepared Memory
  sources : NativeSharedSourceClaims.Progress
  batches : NativeDeferredBatchVerification.Progress Memory
def completion {Memory : Type} (result : NativeGoldLookupVerification.Outcome Memory) : Option (Completed Memory) :=
  match result.phase with
  | .batches prepared sources (.verification (.done batches)) => some ⟨prepared,sources,batches⟩
  | _ => none
theorem completion_spec {Memory : Type} (result : NativeGoldLookupVerification.Outcome Memory) (out : Completed Memory)
    (computed : completion result = some out) : result.phase = .batches out.prepared out.sources (.verification (.done out.batches)) := by
  rcases result with ⟨helpers,phase⟩
  cases phase with
  | prior => cases computed
  | sourceClaims _ _ => cases computed
  | batches prepared sources batch =>
      cases batch with
      | sealRejected _ _ => cases computed
      | verification status =>
          cases status <;> try contradiction
          cases Option.some.inj computed
          rfl

theorem initialized_lookup {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (out : Completed Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : completion result = some out) :
    NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers (lookupContext ctx reached) single reached.linear.memory) world).run.1 = some out.prepared ∧
      (run (NativeGoldLookupVerification.sourceProgram (lookupContext ctx reached) out.prepared) world).run.1 = .done out.sources ∧
      (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext (lookupContext ctx reached) out.sources)
        batch out.prepared.helpers.memory) world).run.1 = .verification (.done out.batches) := by
  have origin := program_origin ctx single batch memory world reached result computed
  have phaseAt := (congrArg NativeGoldLookupVerification.Outcome.phase origin.2.2.2.2.2).trans (completion_spec result out finished)
  have checked := NativeGoldLookupVerification.program_batches_origin (lookupContext ctx reached) single batch reached.linear.memory world
    out.prepared out.sources (.verification (.done out.batches)) phaseAt
  exact ⟨checked.1,checked.2.1,checked.2.2.1⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
