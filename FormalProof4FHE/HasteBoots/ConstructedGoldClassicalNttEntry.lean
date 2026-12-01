module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry
public import FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
@[expose] public section

/-! Continue the initialized schedule-five/protocol-12 PBS wrapper through
all original NTT children. Shape construction follows the accepted Hadamard
call. Sources use the allocated coefficient/evaluation parameter objects and
the original ordered roots, including duplicate roots and aliases.
Decomposition, accumulator, monomial and final key-switch children remain. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldPbsSetupWire (BinaryKey SwitchingKey Statement)
open NativeGoldPbsParameters (retained)
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldPbsNttLoop (Item Call Receipt Progress Result)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context (RadixChild Memory : Type) where
  bundle : Bundle
  id : Digest
  lutStep : Usize
  repetitions : Usize
  binary : BinaryKey
  switching : SwitchingKey
  statement : Statement
  proof : NativeGoldClassicalPbsEntry.Proof Proof RadixChild
  runtime : NativeGoldClassicalPbsEntry.Runtime
  single : NativeGoldPcsProgram.Scheduler Memory
  batch : NativeGoldBatchPcsProgram.Scheduler Memory

structure Prefix (Memory : Type) where
  profile : NativeGoldProfileWire.Profile
  parent : Transcript
  inputs : NativeGoldPbsPublicInputs.Output
  binding : NativeGoldPbsInnerBinding.Output
  keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
  built : NativeGoldPbsHadamardContext.Built
  prepared : NativeGoldRelationPreflight.Prepared
  machine : NativeGoldSingleZeroVerifier.Machine
  claim : NativeGoldPackedZeroVerifier.Subclaim
  query : NativeGoldPcsWire.Query
  terminal : Transcript
  progress : NativeGoldRelationOpenings.Progress Memory
def Prefix.outcome {Memory : Type} (prior : Prefix Memory) : ConstructedGoldClassicalPbsEntry.Outcome Memory :=
  .ran prior.profile (.entered prior.parent prior.inputs (.entered prior.binding prior.keys prior.built
    (.verification prior.prepared prior.machine prior.claim prior.query prior.terminal (.done prior.progress))))
def handoff {Memory : Type} : ConstructedGoldClassicalPbsEntry.Outcome Memory → Option (Prefix Memory)
  | .ran profile (.entered parent inputs (.entered binding keys built (.verification prepared machine claim query terminal (.done progress)))) =>
      some ⟨profile,parent,inputs,binding,keys,built,prepared,machine,claim,query,terminal,progress⟩
  | _ => none
def prefixProgram {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) :=
  ConstructedGoldClassicalPbsEntry.program ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single memory
def items {RadixChild Memory : Type} (ctx : Context RadixChild Memory) : List Item :=
  (((NativeGoldPbsParameters.publicSources (retained ctx.bundle 0) ctx.proof.payload.sources.coefficients).val.zip
    (NativeGoldPbsParameters.publicSources (retained ctx.bundle 1) ctx.proof.payload.sources.evaluations).val).zip ctx.proof.payload.ntt.val)
def tailProgram {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (prior : Prefix Memory) (shape : Shape) :=
  NativeGoldPbsNttLoop.loop ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0 (items ctx)
    ⟨prior.progress.parent,prior.progress.memory,[]⟩
inductive Outcome (Memory : Type) where
  | prior (result : ConstructedGoldClassicalPbsEntry.Outcome Memory)
  | shapeUnavailable (before : Prefix Memory)
  | verification (before : Prefix Memory) (shape : Shape) (result : Result Memory)
def afterPrefix {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (previous : ConstructedGoldClassicalPbsEntry.Outcome Memory) :
    Program (Outcome Memory) :=
  match handoff previous with
  | none => .pure (.prior previous)
  | some prior => match NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 with
      | none => .pure (.shapeUnavailable prior)
      | some shape => bind (tailProgram ctx prior shape) (fun result => .pure (.verification prior shape result))
def program {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (prefixProgram ctx memory) (afterPrefix ctx)

theorem handoff_spec {Memory : Type} (previous : ConstructedGoldClassicalPbsEntry.Outcome Memory) (prior : Prefix Memory)
    (computed : handoff previous = some prior) : previous = prior.outcome := by
  cases previous with
  | profileUnavailable _ => cases computed
  | ran profile outer =>
      cases outer <;> try contradiction
      rename_i parent inputs inner
      cases inner <;> try contradiction
      rename_i binding keys built relation
      cases relation <;> try contradiction
      rename_i prepared machine claim query terminal result
      cases result <;> try contradiction
      cases Option.some.inj computed
      rfl

theorem continue_origin {RadixChild Memory : Type} (ctx : Context RadixChild Memory)
    (previous : ConstructedGoldClassicalPbsEntry.Outcome Memory) (world : World) (prior : Prefix Memory) (shape : Shape) (result : Result Memory)
    (computed : (run (afterPrefix ctx previous) world).run.1 = .verification prior shape result) :
    previous = prior.outcome ∧ NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 = some shape ∧
      (run (tailProgram ctx prior shape) world).run.1 = result := by
  unfold afterPrefix at computed
  cases prefixAt : handoff previous with
  | none => simp only [prefixAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some actual =>
      simp only [prefixAt] at computed
      cases shapeAt : NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 with
      | none => simp only [shapeAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some actualShape =>
          simp only [shapeAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          cases computed
          exact ⟨handoff_spec previous prior prefixAt,rfl,rfl⟩

theorem program_origin {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (result : Result Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape result) :
    (run (prefixProgram ctx memory) world).run.1 = prior.outcome ∧
      NativeGoldNttRelationWire.construct ctx.runtime.tables (retained ctx.bundle 0) 1024 = some shape ∧
      (run (tailProgram ctx prior shape) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  exact continue_origin ctx _ world prior shape result computed

theorem prefix_counts {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (computed : (run (prefixProgram ctx memory) world).run.1 = prior.outcome) :
    ctx.proof.payload.sources.coefficients.val.length = 17 ∧ ctx.proof.payload.sources.evaluations.val.length = 17 ∧
      ctx.proof.payload.ntt.val.length = 17 := by
  have constructed := ConstructedGoldClassicalPbsEntry.program_origin ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.profile _ computed
  have outer := NativeGoldClassicalPbsEntry.program_origin prior.profile (retained ctx.bundle)
    (ConstructedGoldClassicalPbsEntry.expected ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching)
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.parent prior.inputs _ constructed.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained ctx.bundle) _ ctx.statement ctx.proof.payload
    (NativeGoldClassicalPbsEntry.execution ctx.runtime prior.parent) ctx.single memory world prior.binding prior.keys prior.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,nttCount,_,_⟩ := inner.2.1
  have count := (NativeGoldPbsValidation.decomposition_spec _ length digits decomposed).2
  have spec := NativeGoldPbsDigits.count_spec _ _ _ digits count
  have digitsAt : digits.val = 8 := by
    rw [spec.2.1]
    change NativeGoldPbsDigits.loop 256 (by decide) (NativeFields.goldilocksModulus-1) = 8
    decide +kernel
  have bound := NativeGoldPbsInnerBinding.start_origin (retained ctx.bundle) _ ctx.statement ctx.proof.payload.sources _ world prior.binding inner.1
  obtain ⟨otherLength,otherDigits,otherDecomposition,counts⟩ := bound.2.1
  have same := Option.some.inj (decomposed.symm.trans otherDecomposition)
  cases same
  simp only [NativeGoldPbsInnerBinding.counts,Bool.and_eq_true,decide_eq_true_eq] at counts
  exact ⟨by omega,by omega,by omega⟩

theorem initialized {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape (.done progress)) :
    progress.receipts.length = 17 ∧
      progress.receipts.map Receipt.call = ((items ctx).zipIdx 0).map (fun entry => (⟨entry.2,entry.1.1.1,entry.1.1.2,entry.1.2⟩ : Call)) ∧
      (∀ receipt ∈ progress.receipts,
        NativeGoldNttRelationProgram.Facts (receipt.call.context ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.runtime.workerFuel receipt.before)
          ctx.batch receipt.memory world receipt.work receipt.completion) ∧
      prior.progress.receipts.length = 33 ∧ ConstructedGoldPbsHadamardEntry.Equation prior.built prior.claim := by
  have origin := program_origin ctx memory world prior shape (.done progress) computed
  have counts := prefix_counts ctx memory world prior origin.1
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.runtime.tables shape ctx.runtime.fieldFuel ctx.batch ctx.runtime.workerFuel 0 (items ctx)
    ⟨prior.progress.parent,prior.progress.memory,[]⟩ world
  have ordered := trace.done_calls progress origin.2.2
  have receipts := trace.receipts progress origin.2.2
  have prefixFacts := ConstructedGoldClassicalPbsEntry.initialized ctx.bundle ctx.id ctx.lutStep ctx.repetitions ctx.binary ctx.switching
    ctx.statement ctx.proof ctx.runtime ctx.single memory world prior.profile prior.parent prior.inputs prior.binding prior.keys prior.built
    prior.prepared prior.machine prior.claim prior.query prior.terminal prior.progress origin.1
  refine ⟨?_,by simpa only [List.map_nil,List.nil_append] using ordered,?_,prefixFacts.2.2.2.2.2.1,prefixFacts.2.2.2.2.2.2⟩
  · have length := congrArg List.length ordered
    simpa only [items,NativeGoldPbsParameters.publicSources,List.length_map,List.length_zip,List.length_zipIdx,List.length_append,List.length_nil,
      counts.1,counts.2.1,counts.2.2,Nat.min_self,Nat.zero_add] using length
  · intro receipt member
    rcases receipts receipt member with impossible | checked
    · cases impossible
    · exact NativeGoldNttRelationProgram.initialized _ ctx.batch receipt.memory world receipt.work receipt.completion checked.1

theorem initialized_shape {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (result : Result Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape result) :
    shape.polynomialSize.val = 1024 ∧ shape.width.val = 4 ∧ shape.numPolynomials.val = 2048 ∧
      NativeGoldNttRelationWire.rowVariables shape = 11 ∧ NativeGoldNttRelationWire.coefficientVariables shape = 8 := by
  have origin := program_origin ctx memory world prior shape result computed
  have fields := NativeGoldNttRelationWire.construct_spec ctx.runtime.tables (retained ctx.bundle 0) 1024 shape origin.2.1
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.bundle .coefficients
  have vars : (retained ctx.bundle 0).numVariables.val = 19 := geometry.1
  have width : (retained ctx.bundle 0).width.val = 4 := geometry.2.1
  have n : shape.polynomialSize.val = 1024 := congrArg Fin.val fields.1
  have w : shape.width.val = 4 := (congrArg Fin.val fields.2.1).trans width
  have count : shape.numPolynomials.val = 2048 := fields.2.2.1.trans (by rw [vars,width]; decide +kernel)
  exact ⟨n,w,count,by simp only [NativeGoldNttRelationWire.rowVariables,count]; decide +kernel,
    by simp only [NativeGoldNttRelationWire.coefficientVariables,n,w]; decide +kernel⟩

theorem initialized_counts {RadixChild Memory : Type} (ctx : Context RadixChild Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (shape : Shape) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior shape (.done progress)) :
    ∀ receipt ∈ progress.receipts,
      receipt.work.rows.state.values.length = 44 ∧ receipt.work.compression.entries.length = 8 ∧ receipt.completion.receipts.length = 2 ∧
      ∀ entry ∈ receipt.work.compression.entries, entry.1.request.count.val = 4 ∧ entry.1.state.values.length = 4 ∧
        ∀ value ∈ entry.1.state.values, (NativePrimeRequest.goldWord value).val = value ∧ value < NativeFields.goldilocksModulus := by
  have initializedFacts := initialized ctx memory world prior shape progress computed
  have shapeFacts := initialized_shape ctx memory world prior shape (.done progress) computed
  intro receipt member
  have facts := initializedFacts.2.2.1 receipt member
  have rowCount : receipt.work.rows.state.values.length = 44 := by
    simpa only [Call.context,shapeFacts.2.1,shapeFacts.2.2.2.1] using facts.rowCount
  have compressionCount : receipt.work.compression.entries.length = 8 := by
    simpa only [Call.context,shapeFacts.2.2.2.2] using facts.compressionCount
  have callsCount := congrArg List.length facts.calls
  refine ⟨rowCount,compressionCount,by simpa only [List.length_map,List.length_cons,List.length_nil] using callsCount,?_⟩
  intro entry entryMember
  have count : entry.1.request.count.val = 4 := (congrArg Fin.val (facts.compressionRequests entry entryMember).2).trans shapeFacts.2.1
  have draw := (facts.compression entry entryMember).1
  have exactDraw := NativePrimeRequest.finished_gold_exact ctx.runtime.fieldFuel entry.1.request.before .vector entry.1.request.label
    entry.1.request.count world entry.1.state entry.1.after draw
  refine ⟨count,exactDraw.1.trans count,?_⟩
  intro value valueMember
  have actual := exactDraw.2 value valueMember
  exact ⟨actual.1,by rw [← actual.1]; exact actual.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry
