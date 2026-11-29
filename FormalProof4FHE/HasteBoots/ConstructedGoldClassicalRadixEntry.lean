module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry
public import FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop
@[expose] public section

/-! Initialized classical PBS through both shared radix decompositions.
The accepted NTT continuation supplies the parent and memory. Every call
uses original allocated input/coefficient/borrow/helper objects and raw proof
children. Later accumulator, monomial and key-switch stages remain separate. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry
open NativeGoldRadixProgram (Proof)
open NativeGoldPbsRadixLoop (Progress Result Receipt)
open NativeGoldPbsParameters (retained)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (Memory : Type) where
  ntt : ConstructedGoldClassicalNttEntry.Context Proof Memory
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ
def loopInput {Memory : Type} (ctx : Context Memory) : NativeGoldPbsRadixLoop.Input :=
  ⟨retained ctx.ntt.bundle,(ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions ctx.ntt.binary ctx.ntt.switching).inner,
    ctx.ntt.proof.payload.sources,ctx.ntt.proof.payload.decomposition,
    ⟨ctx.ntt.runtime.tables,ctx.lookupFuel,ctx.equalityFuel,ctx.scalarFuel,ctx.ntt.runtime.fieldFuel,ctx.ntt.runtime.workerFuel⟩⟩
def tailProgram {Memory : Type} (ctx : Context Memory) (ntt : NativeGoldPbsNttLoop.Progress Memory) :=
  NativeGoldPbsRadixLoop.loop (loopInput ctx) ctx.ntt.single ctx.ntt.batch 0 2 ⟨ntt.parent,ntt.memory,[]⟩
inductive Outcome (Memory : Type) where
  | prior (result : ConstructedGoldClassicalNttEntry.Outcome Memory)
  | verification (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
      (ntt : NativeGoldPbsNttLoop.Progress Memory) (result : Result Memory)
def afterNtt {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalNttEntry.Outcome Memory → Program (Outcome Memory)
  | .verification prior shape (.done ntt) => bind (tailProgram ctx ntt) (fun result => .pure (.verification prior shape ntt result))
  | previous => .pure (.prior previous)
def program {Memory : Type} (ctx : Context Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (ConstructedGoldClassicalNttEntry.program ctx.ntt memory) (afterNtt ctx)

theorem after_origin {Memory : Type} (ctx : Context Memory) (previous : ConstructedGoldClassicalNttEntry.Outcome Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (result : Result Memory)
    (computed : (run (afterNtt ctx previous) world).run.1 = .verification prior shape ntt result) :
    previous = .verification prior shape (.done ntt) ∧ (run (tailProgram ctx ntt) world).run.1 = result := by
  cases previous <;> try contradiction
  rename_i actualPrior actualShape status
  cases status with
  | stopped _ _ _ => cases computed
  | done progress =>
      simp only [afterNtt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
      cases computed
      exact ⟨rfl,rfl⟩
theorem program_origin {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (result : Result Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt result) :
    (run (ConstructedGoldClassicalNttEntry.program ctx.ntt memory) world).run.1 = .verification prior shape (.done ntt) ∧
      (run (tailProgram ctx ntt) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  exact after_origin ctx _ world prior shape ntt result computed

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    progress.receipts.length = 2 ∧ progress.receipts.map (fun receipt => receipt.call.half) = [0,1] ∧
      ntt.receipts.length = 17 ∧ prior.progress.receipts.length = 33 ∧
      ∀ receipt ∈ progress.receipts, NativeGoldPbsRadixLoop.Checked (loopInput ctx) ctx.ntt.single ctx.ntt.batch world receipt := by
  have origin := program_origin ctx memory world prior shape ntt (.done progress) computed
  have previous := ConstructedGoldClassicalNttEntry.initialized ctx.ntt memory world prior shape ntt origin.1
  have trace := NativeGoldPbsRadixLoop.loop_trace (loopInput ctx) ctx.ntt.single ctx.ntt.batch 0 2 ⟨ntt.parent,ntt.memory,[]⟩ world
  have receipts := trace.receipts progress origin.2
  have indices := trace.indices progress origin.2
  refine ⟨by simpa using receipts.1,by simpa [List.range'_succ] using indices,previous.1,previous.2.2.2.1,?_⟩
  intro receipt member
  rcases receipts.2 receipt member with impossible | checked
  · cases impossible
  · exact checked.1

theorem initialized_sources {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      receipt.call.input.source.parameters = retained ctx.ntt.bundle 3 ∧ receipt.call.input.borrow = retained ctx.ntt.bundle 4 ∧
      receipt.call.input.helper = retained ctx.ntt.bundle 5 ∧
      ctx.ntt.proof.payload.sources.inputs.val[receipt.call.half]? = some receipt.call.input.source.root ∧
      receipt.call.input.digits.val =
        (((NativeGoldPbsParameters.publicSources (retained ctx.ntt.bundle 0) ctx.ntt.proof.payload.sources.coefficients).val.drop (receipt.call.half*8)).take 8) := by
  have facts := initialized ctx memory world prior shape ntt progress computed
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  obtain ⟨_,length,digits,root,proof,sources,decomposed,rootAt,proofAt,sourcesAt,callAt⟩ := NativeGoldPbsRadixLoop.prepare_spec (loopInput ctx) receipt.call.half receipt.call checked.1
  have count := (NativeGoldPbsValidation.decomposition_spec _ length digits decomposed).2
  have digitSpec := NativeGoldPbsDigits.count_spec _ _ _ digits count
  have digitsAt : digits.val = 8 := by
    rw [digitSpec.2.1]
    change NativeGoldPbsDigits.loop 256 (by decide) (NativeFields.goldilocksModulus-1) = 8
    decide +kernel
  rw [callAt]
  exact ⟨rfl,rfl,rfl,rootAt,by simpa only [loopInput,digitsAt] using sourcesAt⟩

theorem initialized_linear {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      receipt.reached.linear.receipts.length = 18 ∧ receipt.reached.linearWork.compression.entries.length = 19 ∧
        NativeGoldLinearProgram.Facts (NativeGoldRadixProgram.linearContext (receipt.call.context (loopInput ctx).runtime receipt.before)
          receipt.reached.assembly receipt.reached.relations) ctx.ntt.single receipt.memory world receipt.reached.linearWork receipt.reached.linear := by
  have facts := initialized ctx memory world prior shape ntt progress computed
  have sources := initialized_sources ctx memory world prior shape ntt progress computed
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  have child := NativeGoldRadixProgram.initialized (receipt.call.context (loopInput ctx).runtime receipt.before) ctx.ntt.single ctx.ntt.batch
    receipt.memory world receipt.reached receipt.lookup checked.2.1
  have geometry := NativeGoldRadixBinding.geometry_spec receipt.call.input receipt.reached.bound.geometry child.1
  have digitSpec := NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1
  have prepared := NativeGoldPbsRadixLoop.prepare_spec (loopInput ctx) receipt.call.half receipt.call checked.1
  obtain ⟨_,length,digits,root,proof,actualSources,_,_,_,_,callAt⟩ := prepared
  have bits : receipt.call.input.config.bits = 8 := by rw [callAt]; rfl
  have digitsAt : receipt.reached.bound.geometry.digits.val = 8 := by
    rw [digitSpec.2.1]
    simp only [bits]
    change NativeGoldPbsDigits.loop 256 (by decide) (NativeFields.goldilocksModulus-1) = 8
    decide +kernel
  have linearFacts := child.2.2.2.2.1
  have binding := NativeGoldLinearWire.binding_origin _ _ _ world receipt.reached.linearWork.bound linearFacts.binding
  have firstAt : receipt.reached.linearWork.bound.first = receipt.call.input.source := by
    have first := binding.1
    change receipt.reached.assembly.linear.val.head? = some receipt.reached.linearWork.bound.first at first
    rw [child.2.2.1] at first
    exact (Option.some.inj first).symm
  have vars : receipt.reached.linearWork.bound.first.parameters.numVariables.val = 19 := by
    rw [firstAt,(sources receipt member).1]
    exact (ClassicalGoldRoleBundle.stage_geometry ctx.ntt.bundle .inputs).1
  exact ⟨by simpa only [digitsAt] using child.2.2.2.2.2,linearFacts.draws.trans vars,linearFacts⟩

theorem initialized_lookup {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : ConstructedGoldClassicalNttEntry.Prefix Memory) (shape : NativeGoldNttRelationWire.Shape)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape ntt (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      let lookup := NativeGoldRadixProgram.lookupContext (receipt.call.context (loopInput ctx).runtime receipt.before) receipt.reached
      NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers lookup ctx.ntt.single receipt.reached.linear.memory) world).run.1 =
        some receipt.completed.prepared ∧
      (run (NativeGoldLookupVerification.sourceProgram lookup receipt.completed.prepared) world).run.1 = .done receipt.completed.sources ∧
      (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext lookup receipt.completed.sources)
        ctx.ntt.batch receipt.completed.prepared.helpers.memory) world).run.1 = .verification (.done receipt.completed.batches) := by
  have facts := initialized ctx memory world prior shape ntt progress computed
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact NativeGoldRadixProgram.initialized_lookup _ ctx.ntt.single ctx.ntt.batch receipt.memory world receipt.reached receipt.lookup receipt.completed
    checked.2.1 checked.2.2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry
