module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames
@[expose] public section

/-! Structural framing of the 27 single-PCS factor openings of the
key-product relation of the final key switch.

Claimed: every receipt of an accepted relation opening loop starts from a
transcript that extends the loop's initial transcript by valid frames, is a
checked accepted single-PCS run, and has small parameters (`trace_frames`,
`relation_frames`); the key-switch prefix extends its parent up to the
key-product relation (`product_entry`); hence every factor opening of an
accepted key-switch entry run is in the native framing domain (`framed`), and
`ConstructedGoldPbsIncrementSplit.Unframed` is false for accepted runs
(`not_unframed`, `standard`).

Not claimed: any probability bound, any statement about rejected runs, or
framing of the batch-PCS openings of the NTT links. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
open ConstructedGoldPbsIncrementSplit (Unframed)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached Product)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Trace Item Call Receipt Progress Result Checked)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeGoldBlockCode (Tables)
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Every new receipt of a completed opening loop is a checked accepted run
with small parameters whose incoming transcript extends the loop's. -/
theorem trace_frames {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      (Extends before.parent receipt.before ∧ Checked tables fieldFuel choose workerFuel world receipt ∧
        receipt.call.source.parameters.width.val ≤ 4 ∧ receipt.call.source.parameters.numVariables.val ≤ 21) := by
  induction trace with
  | done index before => intro after same receipt member; cases same; exact Or.inl member
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
      intro final same receipt member
      obtain ⟨work,completion,next,outcomeAt,accepted,afterAt⟩ := NativeGoldRelationOpenings.advance_spec before _ outcome after advanced
      have completed := (congrArg Prod.fst executed).trans outcomeAt
      have bounds := small item (by simp)
      have step : Extends before.parent after.parent := by
        rw [afterAt]
        exact NativeGoldPcsCheckedFrames.accepted_extension
          ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent) choose workerFuel before.memory
          world work completion completed next accepted bounds.1 bounds.2
      rcases ih (fun value inside => small value (List.mem_cons_of_mem item inside)) final same receipt member with old | current
      · rw [afterAt] at old
        rcases List.mem_append.mp old with old | current
        · exact Or.inl old
        · cases List.mem_singleton.mp current
          exact Or.inr ⟨Extends.refl _,⟨completed,accepted⟩,bounds⟩
      · exact Or.inr ⟨step.trans current.1,current.2⟩

/-- Every factor opening of an accepted relation is a checked accepted run
with small parameters whose incoming transcript extends the relation parent. -/
theorem relation_frames {Memory : Type} (ctx : NativeGoldRelationVerification.Context)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (bound : Transcript) (progress : Progress Memory)
    (executed : (run (NativeGoldRelationVerification.program ctx choose memory) world).run.1 =
      .verification prepared machine claim query bound (.done progress))
    (small : Small ctx.shape) (factors : ctx.shape.numFactors.val ≤ 2^21)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21)
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
    Extends ctx.parent receipt.before ∧ Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt ∧
      receipt.call.source.parameters.width.val ≤ 4 ∧ receipt.call.source.parameters.numVariables.val ≤ 21 := by
  obtain ⟨before,preparedAt,machineAt,_,terminalAt,_,opened⟩ := NativeGoldRelationVerification.program_origin ctx choose memory world
    prepared machine claim query bound (.done progress) executed
  have preflight := NativeGoldRelationTranscriptExtension.preflight ctx world before prepared preparedAt small factors
  have zero : Extends prepared.parent machine.inner.state.transcript := by
    rw [machineAt]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world small
  have terminal := NativeGoldRelationTranscriptExtension.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values bound
    terminalAt small.1 factors
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldRelationVerification.items ctx) ⟨bound,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldRelationVerification.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item inside
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip inside).1).1
  rcases trace_frames trace calls progress opened receipt member with impossible | ⟨extension,rest⟩
  · cases impossible
  · exact ⟨preflight.trans (zero.trans (terminal.trans extension)),rest⟩

/-- A checked single opening with small parameters and a framed incoming
transcript is in the native framing domain. -/
theorem receipt_framed {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) (world : World) (receipt : Receipt Memory)
    (checked : Checked tables fieldFuel choose workerFuel world receipt)
    (width : receipt.call.source.parameters.width.val ≤ 4) (arity : receipt.call.source.parameters.numVariables.val ≤ 21)
    (framed : Framed receipt.before) :
    SingleOpeningAvailability.Framed (receipt.call.context tables fieldFuel receipt.before) := by
  have original := NativeGoldPcsProgram.completed_origin (receipt.call.context tables fieldFuel receipt.before) choose workerFuel
    receipt.memory world receipt.work receipt.completion checked.1
  have domain := NativeGoldPcsCheckedFrames.prepared_domain (receipt.call.context tables fieldFuel receipt.before) world receipt.work
    original.prepared width arity
  obtain ⟨frames,bytes,valid⟩ := framed
  exact ⟨frames,bytes,valid,domain.1⟩

/-- The key-switch prefix extends its parent up to the key-product relation,
whose shape and sources are small. The steps are those of
`NativeGoldKeySwitchProductFrames.program_lineage`, stopped before the relation. -/
theorem product_entry {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048) (output : ctx.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21) :
    Extends ctx.parent product.context.parent ∧ Small product.context.shape ∧ product.context.shape.numFactors.val ≤ 2^21 ∧
      ∀ source ∈ product.context.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
  have original := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world product.front product.ntt product.context _ executed
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.parent ctx.input world product.front.bound original.bound
  have bound := NativeGoldKeySwitchBindingFrames.binding ctx.parent ctx.input world product.front.bound original.bound accumulator output
  have table := NativeGoldKeySwitchTables.input_spec ctx.input product.front.table original.table
  have tableSize : product.front.table.values.length ≤ 2048 := by
    rw [table.2.1,List.length_append,List.length_map,List.length_take]
    omega
  have input := NativeGoldKeySwitchInputFrames.program (NativeGoldKeySwitchPrefix.inputContext ctx product.front.bound product.front.table)
    single memory world product.front.work product.front.input original.input tableSize (small 3)
  have linked := NativeGoldKeySwitchPrefix.links_origin ctx product.front.bound product.front.table product.front.work product.front.input world product.front original.links
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ product.front.shape linked.2.2.2.2.2
  have width : product.front.shape.width.val ≤ 4 := by rw [shape.2.1]; exact (small 0).1
  have n : product.front.shape.polynomialSize.val ≤ 1024 := by rw [shape.1]; omega
  have co : ∀ source ∈ (NativeGoldKeySwitchWire.sources ctx.input).val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 0
  have ev : ∀ source ∈ (NativeGoldKeySwitchWire.evaluations ctx.input).val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 1
  have items : ∀ item ∈ NativeGoldKeySwitchWire.nttItems ctx.input,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item member
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    exact ⟨co _ pair.1,ev _ pair.2⟩
  have ntt := NativeGoldNttFullExtension.trace_parents
    (NativeGoldPbsNttLoop.loop_trace ctx.tables product.front.shape ctx.fieldFuel batch ctx.workerFuel 0
      (NativeGoldKeySwitchWire.nttItems ctx.input) ⟨product.front.input.parent,product.front.input.memory,[]⟩ world)
    width n items product.ntt original.transformed
  have context := NativeGoldKeySwitchPrefix.productContext_spec ctx product.front product.ntt product.context original.assembled
  have shapeSmall := NativeGoldKeySwitchProductFrames.shape_small ctx.input product.front.bound.digits product.context.shape
    context.1 counts.1 (small 1).1
  have publicKey := (NativeGoldPbsParameters.public_origin _ _ _ world product.front.keys linked.2.2.2.2.1).2
  have keys : ∀ source ∈ product.front.keys.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [publicKey] at member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small 2
  have sourcesAt := NativeGoldNttRelationData.vector_spec _ product.context.sources context.2.1
  have sources : ∀ source ∈ product.context.sources.val,
      source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [sourcesAt] at member
    rcases List.mem_append.mp member with pair | endpoint
    · obtain ⟨pair,member,selected⟩ := List.mem_flatMap.mp pair
      have retained := List.of_mem_zip member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
      rcases selected with same | same
      · subst source
        exact ev _ (List.mem_of_mem_take retained.1)
      · subst source
        exact keys _ retained.2
    · exact ev _ (List.mem_of_mem_drop (List.mem_of_mem_take endpoint))
  refine ⟨?_,shapeSmall.1,shapeSmall.2.trans (by decide +kernel),sources⟩
  rw [context.2.2.1]
  exact bound.trans (input.trans ntt.1)

/-- The retained key-switch roles have small parameters. -/
theorem bounds {Memory : Type} (ctx : Context Memory) (prior : Prefix Memory) (index : Fin 6) :
    ((nativeContext ctx prior).front.input.parameters index).width.val ≤ 4 ∧
      ((nativeContext ctx prior).front.input.parameters index).numVariables.val ≤ 21 := by
  let role : Fin 17 := ⟨11+index.val,by have := index.isLt; omega⟩
  change (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).width.val ≤ 4 ∧
    (NativeGoldPbsParameters.retained ctx.monomial.accumulator.radix.ntt.bundle role).numVariables.val ≤ 21
  exact ⟨ClassicalGoldParameterBounds.stage_width _ (NativeGoldPbsParameters.stages role),
    ClassicalGoldParameterBounds.stage_arity _ (NativeGoldPbsParameters.stages role)⟩

/-- Every factor opening of the key-product relation of an accepted run is in
the native framing domain. -/
theorem framed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (receipt : Receipt Memory) (member : receipt ∈ reached.product.progress.receipts) :
    SingleOpeningAvailability.Framed
      (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before) := by
  let original := ctx.monomial.accumulator.radix.ntt
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have entered := product_entry (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product native.front dimensions.2.2.1.le dimensions.2.2.2.le (bounds ctx prior)
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨extension,checked,width,arity⟩ := relation_frames reached.product.context original.single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified entered.2.1 entered.2.2.1 entered.2.2.2 receipt member
  exact receipt_framed reached.product.context.tables reached.product.context.fieldFuel original.single
    reached.product.context.workerFuel world receipt checked width arity
    (NativeTranscriptFraming.of_extension frames (entered.1.trans extension))

/-- No factor opening of an accepted run is unframed. -/
theorem not_unframed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ¬Unframed reached := by
  rintro ⟨receipt,member,unframed⟩
  exact unframed (framed ctx memory world prior reached work progress computed receipt member)

/-- Standard entry: no factor opening of an accepted run is unframed. -/
theorem standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    ¬Unframed reached :=
  not_unframed (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
