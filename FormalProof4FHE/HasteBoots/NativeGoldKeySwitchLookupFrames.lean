module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
@[expose] public section

/-! The final shared radix uses the original public key's configuration,
source objects, parent and memory. Its completed lookup extends the actual
key-product parent when that original radix width is at most twenty bits. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
open NativeGoldKeySwitchProgram (Context Product Reached radixContext)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem original_config {Memory : Type} (ctx : Context) (product : Product Memory)
    (context : NativeGoldRadixProgram.Context) (computed : radixContext ctx product = some context) :
    context.input.config.bits = ctx.front.input.key.config.bits ∧
      context.input.config.logicalLength.val = 2*ctx.front.input.key.config.n.val ∧
      context.input.config.repetitions = ctx.front.input.key.config.repetitions := by
  have original := NativeGoldKeySwitchProgram.radixContext_spec ctx product context computed
  obtain ⟨length,lengthAt,same⟩ := Option.map_eq_some_iff.mp original.1
  exact ⟨(congrArg NativeGoldRadixBinding.Config.bits same).symm,
    (congrArg (fun config => config.logicalLength.val) same).symm.trans
      (NativeGoldPbsValidation.checked_spec _ _ lengthAt),
    (congrArg NativeGoldRadixBinding.Config.repetitions same).symm⟩

set_option maxHeartbeats 650000 in
/-- The first radix reconstruction opening and the earlier known-input
opening refer to the same original source. The earlier value is evaluated
directly from the committed statement's accumulator words. -/
theorem known_input_radix_receipts {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result) :
    ∃ known reconstruction : NativeGoldRelationOpenings.Receipt Memory,
      known ∈ reached.product.front.input.receipts ∧ reconstruction ∈ reached.radix.linear.receipts ∧
      known.call.index = 0 ∧ reconstruction.call.index = 0 ∧
      known.call.source = reconstruction.call.source ∧
      known.call.source = ⟨ctx.front.input.parameters 3, ctx.front.input.proof.input⟩ ∧
      known.call.query = reached.product.front.work.query ∧
      reconstruction.call.query = reached.radix.linearWork.query ∧
      reached.context.proof.linear.values.val[0]? = some reconstruction.call.value ∧
      reached.product.front.table.values =
        (ctx.front.input.accumulator.val.take ctx.front.input.key.config.n.val).map NativeGoldArithmetic.neg ++
        (ctx.front.input.accumulator.val.take ctx.front.input.key.config.n.val).map NativeGoldArithmetic.neg ∧
      NativeGoldPackedFold.evaluate reached.product.front.table reached.product.front.work.sampled.pairs = some known.call.value.val ∧
      NativeGoldRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel single ctx.front.workerFuel world known ∧
      NativeGoldRelationOpenings.Checked reached.context.runtime.tables reached.context.runtime.fieldFuel
        single reached.context.runtime.workerFuel world reconstruction := by
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  let front := reached.product.front
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world
    front reached.product.ntt reached.product.context _ origin.front
  obtain ⟨known, member, knownIndex, knownSource, knownQuery, evaluation, knownChecked⟩ :=
    NativeGoldKeySwitchInput.known_input_receipt
      (NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table)
      single memory world front.work front.input frontOrigin.input
  have table := (NativeGoldKeySwitchTables.input_spec ctx.front.input front.table frontOrigin.table).2.1
  have native := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context origin.context
  have radix := NativeGoldRadixProgram.initialized reached.context single batch reached.product.progress.memory
    world reached.radix reached.lookup origin.radix
  have linear := (NativeGoldRadixProgram.program_origin reached.context single batch reached.product.progress.memory
    world reached.radix reached.lookup origin.radix).2.2.2.1
  let context := NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations
  have sources : context.sources.val =
      reached.context.input.source :: (reached.context.input.digits.val ++ reached.radix.assembly.borrows.val) :=
    radix.2.2.1
  let index : Fin context.sources.val.length := ⟨0, by rw [sources]; simp⟩
  obtain ⟨record⟩ := NativeGoldLinearReceipts.record context single reached.product.progress.memory world
    reached.radix.linearWork reached.radix.linear linear index
  have sourceAt := record.source
  change context.sources.val[0]? = some record.receipt.call.source at sourceAt
  rw [sources, List.getElem?_cons_zero] at sourceAt
  have original : reached.context.input.source = ⟨ctx.front.input.parameters 3, ctx.front.input.proof.input⟩ := by
    rw [← native.2.1, ← native.2.2.1]
  have shared := knownSource.trans (original.symm.trans (Option.some.inj sourceAt))
  exact ⟨known, record.receipt, member, record.member, knownIndex, record.ordinal, shared, knownSource,
    knownQuery, record.query, record.value, table, evaluation, knownChecked, record.checked⟩

theorem completed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (bits : ctx.front.input.key.config.bits.val ≤ 20)
    (source : (ctx.front.input.parameters 3).width.val ≤ 4 ∧ (ctx.front.input.parameters 3).numVariables.val ≤ 21)
    (helper : (ctx.front.input.parameters 5).width.val ≤ 4 ∧ (ctx.front.input.parameters 5).numVariables.val ≤ 21) :
    Extends reached.product.progress.parent reached.completed.batches.parent := by
  have actual := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have original := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context actual.context
  have config := original_config ctx reached.product reached.context actual.context
  have extension := NativeGoldRadixFullExtension.completed_bounded reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup reached.completed actual.radix actual.completed
    (by rw [config.1]; exact bits) (by rw [original.2.1]; exact source)
    (by rw [original.2.2.2.2.1]; exact helper)
  rw [original.2.2.2.2.2.2.1] at extension
  exact extension

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
