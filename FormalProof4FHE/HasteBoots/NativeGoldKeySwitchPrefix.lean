module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
@[expose] public section

/-! Native final-stage prefix through original-key products. Authenticate
the public negative-mask input first, then all d+1 NTT links, then the
2d+1-factor canonical relation, retaining every original key/source slot. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix
open NativeGoldKeySwitchWire (Input)
open NativeGoldKeySwitchBinding (Bound)
open NativeGoldBlockCode (Stored Tables)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeGoldPackedFold (Table)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  input : Input
  tables : Tables
  parent : Transcript
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ
def inputContext (ctx : Context) (bound : Bound) (table : Table) : NativeGoldKeySwitchInput.Context :=
  ⟨ctx.input,ctx.tables,bound.parent,table,ctx.fieldFuel,ctx.workerFuel⟩
structure Prepared (Memory : Type) where
  bound : Bound
  table : Table
  work : NativeGoldKeySwitchInput.Work
  input : NativeGoldRelationOpenings.Progress Memory
  keys : Vector (Oracle Stored)
  shape : NativeGoldNttRelationWire.Shape
def links {Memory : Type} (ctx : Context) (bound : Bound) (table : Table) (work : NativeGoldKeySwitchInput.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory) : Program (Option (Prepared Memory)) :=
  bind (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) (fun keys => match keys with
    | none => .pure none
    | some keys => .pure ((NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n).map
        (fun shape => ⟨bound,table,work,progress,keys,shape⟩)))
def nttProgram {Memory : Type} (ctx : Context) (prepared : Prepared Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) :=
  NativeGoldPbsNttLoop.loop ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel 0 (NativeGoldKeySwitchWire.nttItems ctx.input)
    ⟨prepared.input.parent,prepared.input.memory,[]⟩
def productContext {Memory : Type} (ctx : Context) (prepared : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory) :
    Option NativeGoldRelationVerification.Context :=
  (NativeGoldKeySwitchWire.productShape ctx.input prepared.bound.digits).bind (fun shape =>
    (NativeGoldKeySwitchWire.productSources ctx.input prepared.bound.digits prepared.keys).map (fun sources =>
      ⟨ctx.tables,ntt.parent,shape,sources,ctx.input.proof.product,ctx.zeroFuel,ctx.fieldFuel,ctx.workerFuel⟩))
theorem productContext_spec {Memory : Type} (ctx : Context) (prepared : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (context : NativeGoldRelationVerification.Context) (computed : productContext ctx prepared ntt = some context) :
    NativeGoldKeySwitchWire.productShape ctx.input prepared.bound.digits = some context.shape ∧
      NativeGoldKeySwitchWire.productSources ctx.input prepared.bound.digits prepared.keys = some context.sources ∧
      context.parent = ntt.parent ∧ context.proof = ctx.input.proof.product := by
  obtain ⟨shape,shapeAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨sources,sourcesAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact ⟨shapeAt,sourcesAt,rfl,rfl⟩
inductive Outcome (Memory : Type) where
  | bindingRejected
  | countsRejected (bound : Bound)
  | tableUnavailable (bound : Bound)
  | input (bound : Bound) (table : Table) (result : NativeGoldKeySwitchInput.Outcome Memory)
  | linksUnavailable (bound : Bound) (table : Table) (work : NativeGoldKeySwitchInput.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
  | ntt (prepared : Prepared Memory) (result : NativeGoldPbsNttLoop.Result Memory)
  | productUnavailable (prepared : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
  | verification (prepared : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
      (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
def afterNTT {Memory : Type} (ctx : Context) (prepared : Prepared Memory) (single : NativeGoldPcsProgram.Scheduler Memory) :
    NativeGoldPbsNttLoop.Result Memory → Program (Outcome Memory)
  | .done ntt => match productContext ctx prepared ntt with
      | none => .pure (.productUnavailable prepared ntt)
      | some context => bind (NativeGoldRelationVerification.program context single ntt.memory)
          (fun result => .pure (.verification prepared ntt context result))
  | result => .pure (.ntt prepared result)
def afterInput {Memory : Type} (ctx : Context) (bound : Bound) (table : Table)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) :
    NativeGoldKeySwitchInput.Outcome Memory → Program (Outcome Memory)
  | .verification work (.done progress) => bind (links ctx bound table work progress) (fun prepared => match prepared with
      | none => .pure (.linksUnavailable bound table work progress)
      | some prepared => bind (nttProgram ctx prepared batch) (afterNTT ctx prepared single))
  | result => .pure (.input bound table result)
def afterBinding {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  if NativeGoldKeySwitchWire.nttCounts ctx.input bound.digits then match NativeGoldKeySwitchTables.input ctx.input with
    | none => .pure (.tableUnavailable bound)
    | some table => bind (NativeGoldKeySwitchInput.program (inputContext ctx bound table) single memory)
        (afterInput ctx bound table single batch)
  else .pure (.countsRejected bound)
def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => afterBinding ctx bound single batch memory)

theorem links_origin {Memory : Type} (ctx : Context) (bound : Bound) (table : Table) (work : NativeGoldKeySwitchInput.Work)
    (progress : NativeGoldRelationOpenings.Progress Memory) (world : World) (prepared : Prepared Memory)
    (computed : (run (links ctx bound table work progress) world).run.1 = some prepared) :
    prepared.bound = bound ∧ prepared.table = table ∧ prepared.work = work ∧ prepared.input = progress ∧
      (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) world).run.1 = some prepared.keys ∧
      NativeGoldNttRelationWire.construct ctx.tables (ctx.input.parameters 0) ctx.input.key.config.n = some prepared.shape := by
  simp only [links,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases keysAt : (run (NativeGoldPbsParameters.publicKey (ctx.input.parameters 2) ctx.input.key.context ctx.input.key.roots) world).run.1 with
  | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some keys =>
      simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed
      obtain ⟨shape,shapeAt,same⟩ := Option.map_eq_some_iff.mp computed
      cases same
      exact ⟨rfl,rfl,rfl,rfl,rfl,shapeAt⟩
theorem afterNTT_origin {Memory : Type} (ctx : Context) (prepared : Prepared Memory) (single : NativeGoldPcsProgram.Scheduler Memory)
    (previous : NativeGoldPbsNttLoop.Result Memory) (world : World) (actual : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
    (computed : (run (afterNTT ctx prepared single previous) world).run.1 = .verification actual ntt context result) :
    actual = prepared ∧ previous = .done ntt ∧ productContext ctx actual ntt = some context ∧
      (run (NativeGoldRelationVerification.program context single ntt.memory) world).run.1 = result := by
  cases previous with
  | stopped _ _ _ => cases computed
  | done progress =>
      unfold afterNTT at computed
      cases contextAt : productContext ctx prepared progress with
      | none => simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some native =>
          simp only [contextAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          cases computed
          exact ⟨rfl,rfl,contextAt,rfl⟩
theorem afterInput_origin {Memory : Type} (ctx : Context) (bound : Bound) (table : Table)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (previous : NativeGoldKeySwitchInput.Outcome Memory) (world : World) (prepared : Prepared Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
    (computed : (run (afterInput ctx bound table single batch previous) world).run.1 = .verification prepared ntt context result) :
    prepared.bound = bound ∧ prepared.table = table ∧ previous = .verification prepared.work (.done prepared.input) ∧
      (run (links ctx bound table prepared.work prepared.input) world).run.1 = some prepared ∧
      (run (nttProgram ctx prepared batch) world).run.1 = .done ntt ∧ productContext ctx prepared ntt = some context ∧
      (run (NativeGoldRelationVerification.program context single ntt.memory) world).run.1 = result := by
  unfold afterInput at computed
  split at computed
  · rename_i work progress
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
    cases preparedAt : (run (links ctx bound table work progress) world).run.1 with
    | none => simp only [preparedAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some actual =>
        simp only [preparedAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        have facts := afterNTT_origin ctx actual single _ world prepared ntt context result computed
        have linked := links_origin ctx bound table work progress world actual preparedAt
        have same := facts.1
        subst actual
        exact ⟨linked.1,linked.2.1,by rw [linked.2.2.1,linked.2.2.2.1],
          by simpa only [linked.2.2.1,linked.2.2.2.1] using preparedAt,facts.2⟩
  · cases computed

theorem afterBinding_origin {Memory : Type} (ctx : Context) (bound : Bound) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
    (computed : (run (afterBinding ctx bound single batch memory) world).run.1 = .verification prepared ntt context result) :
    prepared.bound = bound ∧ NativeGoldKeySwitchWire.nttCounts ctx.input bound.digits = true ∧
      NativeGoldKeySwitchTables.input ctx.input = some prepared.table ∧
      (run (NativeGoldKeySwitchInput.program (inputContext ctx bound prepared.table) single memory) world).run.1 = .verification prepared.work (.done prepared.input) ∧
      (run (links ctx bound prepared.table prepared.work prepared.input) world).run.1 = some prepared ∧
      (run (nttProgram ctx prepared batch) world).run.1 = .done ntt ∧ productContext ctx prepared ntt = some context ∧
      (run (NativeGoldRelationVerification.program context single ntt.memory) world).run.1 = result := by
  unfold afterBinding at computed
  split at computed
  · rename_i counted
    cases tableAt : NativeGoldKeySwitchTables.input ctx.input with
    | none => simp only [tableAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some table =>
        simp only [tableAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        have facts := afterInput_origin ctx bound table single batch _ world prepared ntt context result computed
        exact ⟨facts.1,counted,congrArg some facts.2.1.symm,by simpa only [facts.2.1] using facts.2.2⟩
  · cases computed
structure Origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory) : Prop where
  bound : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 = some prepared.bound
  counts : NativeGoldKeySwitchWire.nttCounts ctx.input prepared.bound.digits = true
  table : NativeGoldKeySwitchTables.input ctx.input = some prepared.table
  input : (run (NativeGoldKeySwitchInput.program (inputContext ctx prepared.bound prepared.table) single memory) world).run.1 = .verification prepared.work (.done prepared.input)
  links : (run (links ctx prepared.bound prepared.table prepared.work prepared.input) world).run.1 = some prepared
  transformed : (run (nttProgram ctx prepared batch) world).run.1 = .done ntt
  assembled : productContext ctx prepared ntt = some context
  verified : (run (NativeGoldRelationVerification.program context single ntt.memory) world).run.1 = result
theorem program_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification prepared ntt context result) :
    Origin ctx single batch memory world prepared ntt context result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt] at computed
      have facts := afterBinding_origin ctx bound single batch memory world prepared ntt context result computed
      refine ⟨boundAt.trans (congrArg some facts.1.symm),?_,facts.2.2.1,?_,?_,facts.2.2.2.2.2.1,facts.2.2.2.2.2.2.1,facts.2.2.2.2.2.2.2⟩
      · simpa only [facts.1] using facts.2.1
      · simpa only [facts.1] using facts.2.2.2.1
      · simpa only [facts.1] using facts.2.2.2.2.1
theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : NativeGoldRelationVerification.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification prepared ntt context result) :
    prepared.input.receipts.length = 1 ∧ ntt.receipts.length = prepared.bound.digits.val+1 ∧
      prepared.keys = NativeGoldPbsParameters.publicSources (ctx.input.parameters 2) ctx.input.key.roots ∧
      ∀ receipt ∈ ntt.receipts, NativeGoldPbsNttLoop.Checked ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel world receipt := by
  have origin := program_origin ctx single batch memory world prepared ntt context result computed
  have input := NativeGoldKeySwitchInput.initialized _ single memory world prepared.work prepared.input origin.input
  have linked := links_origin ctx prepared.bound prepared.table prepared.work prepared.input world prepared origin.links
  have keys := NativeGoldPbsParameters.public_origin _ _ _ world prepared.keys linked.2.2.2.2.1
  have binding := NativeGoldKeySwitchBinding.binding_origin ctx.parent ctx.input world prepared.bound origin.bound
  have counts := NativeGoldKeySwitchWire.privateCounts_spec _ _ binding.2.2.1
  have nttCount := NativeGoldKeySwitchWire.nttCounts_spec _ _ origin.counts
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel 0 (NativeGoldKeySwitchWire.nttItems ctx.input)
    ⟨prepared.input.parent,prepared.input.memory,[]⟩ world
  have ordered := congrArg List.length (trace.done_calls ntt origin.transformed)
  refine ⟨input.1,?_,keys.2,?_⟩
  · simpa only [NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.length_map,List.length_append,List.length_nil,List.length_zipIdx,List.length_zip,
      counts.1,counts.2,nttCount,Nat.min_self,Nat.zero_add] using ordered
  · intro receipt member
    rcases trace.receipts ntt origin.transformed receipt member with impossible | checked
    · cases impossible
    · exact checked.1

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix
