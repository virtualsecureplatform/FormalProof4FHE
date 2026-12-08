module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
@[expose] public section

/-! Complete protocol-12 shared final key-switch execution. The original
key-product verifier returns the radix parent and memory; the actual shared
lookup's completed batches return extraction's parent and memory. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
open NativeGoldKeySwitchPrefix (Prepared)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  front : NativeGoldKeySwitchPrefix.Context
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ
structure Product (Memory : Type) where
  front : Prepared Memory
  ntt : NativeGoldPbsNttLoop.Progress Memory
  context : NativeGoldRelationVerification.Context
  prepared : NativeGoldRelationPreflight.Prepared
  machine : NativeGoldSingleZeroVerifier.Machine
  claim : NativeGoldPackedZeroVerifier.Subclaim
  query : NativeGoldPcsWire.Query
  parent : Transcript
  progress : NativeGoldRelationOpenings.Progress Memory
def Product.outcome {Memory : Type} (product : Product Memory) : NativeGoldKeySwitchPrefix.Outcome Memory :=
  .verification product.front product.ntt product.context
    (.verification product.prepared product.machine product.claim product.query product.parent (.done product.progress))
def radixContext {Memory : Type} (ctx : Context) (product : Product Memory) : Option NativeGoldRadixProgram.Context :=
  (NativeGoldKeySwitchWire.decomposition ctx.front.input.key.config).bind (fun config =>
    (NativeGoldNttRelationData.vector ((NativeGoldKeySwitchWire.sources ctx.front.input).val.take product.front.bound.digits.val)).map (fun digits =>
      ⟨⟨config,⟨ctx.front.input.parameters 3,ctx.front.input.proof.input⟩,ctx.front.input.parameters 4,ctx.front.input.parameters 5,digits⟩,
        product.progress.parent,ctx.front.input.proof.decomposition,
        ⟨ctx.front.tables,ctx.lookupFuel,ctx.equalityFuel,ctx.scalarFuel,ctx.front.fieldFuel,ctx.front.workerFuel⟩⟩))
structure Reached (Memory : Type) where
  product : Product Memory
  context : NativeGoldRadixProgram.Context
  radix : NativeGoldRadixProgram.Reached Memory
  lookup : NativeGoldLookupVerification.Outcome Memory
  completed : NativeGoldRadixProgram.Completed Memory
def extractionContext {Memory : Type} (ctx : Context) (reached : Reached Memory) : NativeGoldKeySwitchExtraction.Context :=
  ⟨ctx.front.input,ctx.front.tables,reached.completed.batches.parent,reached.product.front.bound.digits,
    ctx.front.zeroFuel,ctx.front.fieldFuel,ctx.front.workerFuel⟩
inductive Outcome (Memory : Type) where
  | front (result : NativeGoldKeySwitchPrefix.Outcome Memory)
  | radixUnavailable (product : Product Memory)
  | radixStopped (product : Product Memory) (context : NativeGoldRadixProgram.Context) (result : NativeGoldRadixProgram.Outcome Memory)
  | verification (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
def afterRadix {Memory : Type} (ctx : Context) (product : Product Memory) (context : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) : NativeGoldRadixProgram.Outcome Memory → Program (Outcome Memory)
  | .lookup radix lookup => match NativeGoldRadixProgram.completion lookup with
      | none => .pure (.radixStopped product context (.lookup radix lookup))
      | some completed =>
          let reached : Reached Memory := ⟨product,context,radix,lookup,completed⟩
          bind (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single completed.batches.memory)
            (fun result => .pure (.verification reached result))
  | result => .pure (.radixStopped product context result)
def afterPrefix {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) : NativeGoldKeySwitchPrefix.Outcome Memory → Program (Outcome Memory)
  | .verification before ntt context (.verification prepared machine claim query parent (.done progress)) =>
      let product : Product Memory := ⟨before,ntt,context,prepared,machine,claim,query,parent,progress⟩
      match radixContext ctx product with
      | none => .pure (.radixUnavailable product)
      | some context => bind (NativeGoldRadixProgram.program context single batch progress.memory)
          (afterRadix ctx product context single)
  | result => .pure (.front result)
def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) (afterPrefix ctx single batch)

theorem radixContext_spec {Memory : Type} (ctx : Context) (product : Product Memory) (context : NativeGoldRadixProgram.Context)
    (computed : radixContext ctx product = some context) :
    NativeGoldKeySwitchWire.decomposition ctx.front.input.key.config = some context.input.config ∧
      context.input.source.parameters = ctx.front.input.parameters 3 ∧ context.input.source.root = ctx.front.input.proof.input ∧
      context.input.borrow = ctx.front.input.parameters 4 ∧ context.input.helper = ctx.front.input.parameters 5 ∧
      context.input.digits.val = (NativeGoldKeySwitchWire.sources ctx.front.input).val.take product.front.bound.digits.val ∧
      context.parent = product.progress.parent ∧ context.proof = ctx.front.input.proof.decomposition := by
  obtain ⟨config,configAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨digits,digitsAt,same⟩ := Option.map_eq_some_iff.mp rest
  cases same
  exact ⟨configAt,rfl,rfl,rfl,rfl,NativeGoldNttRelationData.vector_spec _ _ digitsAt,rfl,rfl⟩
theorem afterRadix_origin {Memory : Type} (ctx : Context) (product : Product Memory) (context : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (previous : NativeGoldRadixProgram.Outcome Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (afterRadix ctx product context single previous) world).run.1 = .verification reached result) :
    reached.product = product ∧ reached.context = context ∧ previous = .lookup reached.radix reached.lookup ∧
      NativeGoldRadixProgram.completion reached.lookup = some reached.completed ∧
      (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.1 = result := by
  cases previous <;> try contradiction
  rename_i radix lookup
  unfold afterRadix at computed
  cases completedAt : NativeGoldRadixProgram.completion lookup with
  | none => simp only [completedAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some completed =>
      simp only [completedAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
      cases computed
      exact ⟨rfl,rfl,rfl,completedAt,rfl⟩
theorem afterPrefix_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (previous : NativeGoldKeySwitchPrefix.Outcome Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (afterPrefix ctx single batch previous) world).run.1 = .verification reached result) :
    previous = reached.product.outcome ∧ radixContext ctx reached.product = some reached.context ∧
      (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.1 = .lookup reached.radix reached.lookup ∧
      NativeGoldRadixProgram.completion reached.lookup = some reached.completed ∧
      (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.1 = result := by
  unfold afterPrefix at computed
  split at computed
  · rename_i before ntt native prepared machine claim query parent progress
    cases contextAt : radixContext ctx ⟨before,ntt,native,prepared,machine,claim,query,parent,progress⟩ with
    | none => simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some context =>
        simp only [contextAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        have facts := afterRadix_origin ctx _ context single _ world reached result computed
        refine ⟨by rw [facts.1]; rfl,?_,?_,facts.2.2.2⟩
        · simpa only [facts.1,facts.2.1] using contextAt
        · simpa only [facts.1,facts.2.1] using facts.2.2.1
  · cases computed
structure Origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory) : Prop where
  front : (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.1 = reached.product.outcome
  context : radixContext ctx reached.product = some reached.context
  radix : (run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.1 = .lookup reached.radix reached.lookup
  completed : NativeGoldRadixProgram.completion reached.lookup = some reached.completed
  extraction : (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.1 = result
theorem program_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification reached result) : Origin ctx single batch memory world reached result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  have facts := afterPrefix_origin ctx single batch _ world reached result computed
  exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2⟩
theorem afterRadix_run {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World) (reached : Reached Memory)
    (completed : NativeGoldRadixProgram.completion reached.lookup = some reached.completed) :
    (run (afterRadix ctx reached.product reached.context single (.lookup reached.radix reached.lookup)) world).run =
      (.verification reached (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.1,
        (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.2) := by
  simp only [afterRadix,completed,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
/-- The recorded product, radix and extraction results are sufficient
as well as necessary for the key-switch verifier's outcome. -/
theorem program_verification_iff {Memory : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory) :
    (run (program ctx single batch memory) world).run.1 = .verification reached result ↔
      Origin ctx single batch memory world reached result := by
  refine ⟨program_origin ctx single batch memory world reached result, ?_⟩
  intro origin
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, origin.front,
    Product.outcome, afterPrefix, origin.context, origin.radix,
    afterRadix_run ctx single world reached origin.completed, origin.extraction]

theorem program_observations {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification reached result) :
    (run (program ctx single batch memory) world).run.2 =
      (run (NativeGoldKeySwitchPrefix.program ctx.front single batch memory) world).run.2 ++
        ((run (NativeGoldRadixProgram.program reached.context single batch reached.product.progress.memory) world).run.2 ++
        (run (NativeGoldKeySwitchExtraction.program (extractionContext ctx reached) single reached.completed.batches.memory) world).run.2) := by
  have origin := program_origin ctx single batch memory world reached result computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.front,Product.outcome,afterPrefix,origin.context,origin.radix,
    afterRadix_run ctx single world reached origin.completed]
theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification reached (.verification work (.done progress))) :
    reached.product.front.input.receipts.length = 1 ∧ reached.product.ntt.receipts.length = reached.product.front.bound.digits.val+1 ∧
      progress.receipts.length = 1 ∧ NativeGoldRadixProgram.completion reached.lookup = some reached.completed ∧
      NativeGoldKeySwitchExtraction.Origin (extractionContext ctx reached) single reached.completed.batches.memory world work (.done progress) := by
  have origin := program_origin ctx single batch memory world reached _ computed
  have front := NativeGoldKeySwitchPrefix.initialized ctx.front single batch memory world reached.product.front reached.product.ntt
    reached.product.context _ origin.front
  have extraction := NativeGoldKeySwitchExtraction.initialized _ single reached.completed.batches.memory world work progress origin.extraction
  exact ⟨front.1,front.2.1,extraction.1,origin.completed,
    NativeGoldKeySwitchExtraction.program_origin _ single reached.completed.batches.memory world work (.done progress) origin.extraction⟩
theorem initialized_product {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (reached : Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (program ctx single batch memory) world).run.1 = .verification reached (.verification work (.done progress))) :
    reached.product.progress.receipts.length = 2*reached.product.front.bound.digits.val+1 ∧
      NativeGoldPackedTerminal.check reached.product.context.shape reached.product.claim reached.product.context.proof.values.val = true := by
  have origin := program_origin ctx single batch memory world reached _ computed
  have front := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world reached.product.front reached.product.ntt reached.product.context _ origin.front
  have context := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have source := (NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent reached.product.progress front.verified).1
  have sourceCount := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp source
  have count := NativeGoldRelationAccepted.opening_count reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent reached.product.progress front.verified
  have algebra := NativeGoldRelationAccepted.algebra_contract reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent reached.product.progress front.verified
  exact ⟨count.trans (sourceCount.2.2.1.trans (NativeGoldKeySwitchWire.productShape_count _ _ _ context.1)),algebra.2.1⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
