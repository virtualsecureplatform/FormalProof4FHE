module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
@[expose] public section

/-! Each accepted original linear source row equals its native common-query
fold on the original allocated decoder, or has actual single-opening coverage
in the same containing program and world. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearValues
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

def Verified {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : Program A) (dummy : Digest)
    (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (index : Fin ctx.sources.val.length) : Prop :=
  ∃ record : NativeGoldLinearReceipts.Record ctx choose world work progress index,
    ∃ same : (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before).parameters = parameters bundle stage,
    ∃ prepared : (run (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before).prefix world).run.1 = .prepared record.receipt.work,
      ConstructedGoldNativeRowOpening.Correct bundle stage (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before)
        same dummy world record.receipt.work prepared (run program world).run.2 ∨
      OriginalGoldLookupHelperValues.Covered bundle stage program world dummy
        (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before)

def Values {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : Program A) (dummy : Digest)
    (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (world : World) (work : Prepared) (progress : Progress Memory) : Prop :=
  ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.sources (parameters bundle stage) ∧
  ∀ index, Verified bundle stage program dummy ctx choose world work progress index

theorem index_value {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : ConstructedGoldNativeScalarSource.Original stage)
    (program : Program A) (dummy : Digest) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.sources (parameters bundle stage))
    (frames : NativeGoldLinearReceiptFrames.Valid ctx.tables ctx.fieldFuel progress)
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist (run program world).run.2)
    (index : Fin ctx.sources.val.length) : Verified bundle stage program dummy ctx choose world work progress index := by
  obtain ⟨record⟩ := NativeGoldLinearReceipts.record ctx choose memory world work progress computed index
  let runtime := record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before
  have same : runtime.parameters = parameters bundle stage := roles record.receipt.call.source (List.mem_of_getElem? record.source)
  have prepared := (NativeGoldPcsProgram.completed_origin runtime choose ctx.workerFuel record.receipt.memory world
    record.receipt.work record.receipt.completion record.checked.1).prepared
  have framed := (frames.2 record.receipt record.member).1
  have fits := (frames.2 record.receipt record.member).2
  have accepted := NativeGoldLinearReceipts.accepted ctx choose memory world work progress computed record framed (run program world).run.2 observed
  obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation runtime world record.receipt.work prepared
  obtain ⟨before,parent,valid,metadataFits⟩ := framed
  obtain ⟨contextDigest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler prepared before parent valid metadataFits fits
  have outcome := ConstructedGoldNativeRowOpening.truth_or_covered bundle stage original runtime same program dummy world record.receipt.work
    prepared sampler choose ctx.workerFuel record.receipt.memory _ parsed fits accepted
  refine ⟨record,same,prepared,?_⟩
  exact outcome.imp id (fun covered => ⟨same,covered⟩)

theorem all_values {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : ConstructedGoldNativeScalarSource.Original stage)
    (program : Program A) (dummy : Digest) (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.sources (parameters bundle stage))
    (frames : NativeGoldLinearReceiptFrames.Valid ctx.tables ctx.fieldFuel progress)
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist (run program world).run.2) :
    Values bundle stage program dummy ctx choose world work progress :=
  ⟨roles,index_value bundle stage original program dummy ctx choose memory world work progress computed roles frames observed⟩

structure Common {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : Program A) (dummy : Digest)
    (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (world : World) (work : Prepared) (progress : Progress Memory) where
  query : ExtensionQuery.Broadcast NativeFields.Goldilocks (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
  read : NativeGoldCoefficientsQuery.interpret (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
    ⟨work.query.models,none⟩ = some query
  sampled : NativeGoldCoefficientsQuery.interpret (parameters bundle stage).width.val (parameters bundle stage).numVariables.val
    ⟨work.compression.pairs,none⟩ = some query
  rows : ∀ index, ∃ record : NativeGoldLinearReceipts.Record ctx choose world work progress index,
    ConstructedGoldNativeRowOpening.expected bundle stage (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before) =
      query.query.fold (ConstructedGoldNativeRowOpening.source bundle stage
        (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before) dummy world (run program world).run.2) ∨
    OriginalGoldLookupHelperValues.Covered bundle stage program world dummy
      (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before)

theorem common {A Memory : Type} (bundle : Bundle) (stage : Stage) (program : Program A) (dummy : Digest)
    (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (values : Values bundle stage program dummy ctx choose world work progress) :
    Nonempty (Common bundle stage program dummy ctx choose world work progress) := by
  have actual := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) computed
  have binding := NativeGoldLinearWire.binding_origin ctx.parent ctx.sources ctx.relations world work.bound actual.1
  have positive : 0 < ctx.sources.val.length := by
    by_contra absent
    have empty : ctx.sources.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos absent)
    have head := binding.1
    rw [empty] at head
    cases head
  obtain ⟨first,same,prepared,_⟩ := values.2 ⟨0,positive⟩
  let selected := ConstructedGoldNativeRowOpening.query bundle stage (first.receipt.call.context ctx.tables ctx.fieldFuel first.receipt.before)
    same world first.receipt.work prepared
  have read := ConstructedGoldNativeRowOpening.query_read bundle stage (first.receipt.call.context ctx.tables ctx.fieldFuel first.receipt.before)
    same world first.receipt.work prepared
  change NativeGoldCoefficientsQuery.interpret _ _ ⟨first.receipt.call.query.models,none⟩ = some selected at read
  rw [first.query] at read
  have facts := NativeGoldLinearProgram.initialized ctx choose memory world work progress computed
  refine ⟨⟨selected,read,?_,?_⟩⟩
  · rw [←facts.query]
    exact read
  · intro index
    obtain ⟨record,same,prepared,outcome⟩ := values.2 index
    refine ⟨record,?_⟩
    rcases outcome with correct | covered
    · left
      have moved := ConstructedGoldNativeRowOpening.query_read bundle stage (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before)
        same world record.receipt.work prepared
      change NativeGoldCoefficientsQuery.interpret _ _ ⟨record.receipt.call.query.models,none⟩ = some _ at moved
      rw [record.query] at moved
      have unique := Option.some.inj (moved.symm.trans read)
      unfold ConstructedGoldNativeRowOpening.Correct at correct
      rw [unique] at correct
      exact correct
    · exact Or.inr covered

theorem radix {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : ConstructedGoldNativeScalarSource.Original stage)
    (program : Program A) (dummy : Digest) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.linear (parameters bundle stage))
    (framed : NativeTranscriptFraming.Framed ctx.parent)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2) :
    Values bundle stage program dummy (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single world reached.linearWork reached.linear ∧
    Nonempty (Common bundle stage program dummy (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly actual.2.1
  have inputSame := roles ctx.input.source (by rw [assembled.2.2.1]; exact List.mem_cons_self)
  have bounds : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21 := by
    rw [inputSame]
    exact ⟨ClassicalGoldParameterBounds.stage_width bundle stage,ClassicalGoldParameterBounds.stage_arity bundle stage⟩
  have values := all_values bundle stage original program dummy (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single memory
    world reached.linearWork reached.linear actual.2.2.2.1 roles
    (NativeGoldLinearReceiptFrames.radix ctx single batch memory world reached result computed framed bounds)
    ((NativeGoldLinearReceipts.radix_log ctx single batch memory world reached result computed).trans observed)
  exact ⟨values,common bundle stage program dummy (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single memory world
    reached.linearWork reached.linear actual.2.2.2.1 values⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearValues
