module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources
import all Init.Data.String.Defs
@[expose] public section

/-! After the outer key-switch binding frame, the native final key switch
appends no further kind-one frame with the binding label: the known-input
authentication, the NTT links, the key-product relation, the shared radix
lookup and the header of the extraction equality request all avoid it.

Claimed: this structural label-avoidance for accepted native executions under
the stated size bounds. Not claimed: anything about frames before the binding,
any probability bound, or a refinement of the Rust transcript. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingTail
open NativeGoldKeySwitchProgram (Product Reached)
open NativeGoldNttRelationSampling (Compression Result)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroVerifier (Request)
open NativeGoldSingleEqualityHistory (Header)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeTranscript (Transcript utf8)
open NativeTranscriptFraming (AvoidingExtension)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World Input)
open OracleProgram (run)
noncomputable section

/-- Label of the outer key-switch binding frame. -/
def label : Input := utf8 "packed canonical backend original key switch v1"

/-- A kind-one frame carrying the outer key-switch binding label. -/
def Named (marker : TranscriptFrame.Frame) : Prop := marker.kind = 1 ∧ marker.label = label

theorem named_ne {marker frame : TranscriptFrame.Frame} (named : Named marker) {other : Input}
    (same : frame.label = other) (different : label ≠ other) : marker ≠ frame :=
  fun equal => different (named.2.symm.trans ((congrArg (·.label) equal).trans same))

theorem named_pcs {marker : TranscriptFrame.Frame} (named : Named marker) : NativeGoldPcsTranscriptExtension.Marker marker := by
  refine ⟨named.1,?_⟩
  intro other member
  rw [named.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem named_batch {marker : TranscriptFrame.Frame} (named : Named marker) : NativeGoldBatchTranscriptExtension.Marker marker := by
  refine ⟨named.1,?_⟩
  intro other member
  rw [named.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem named_ntt {marker : TranscriptFrame.Frame} (named : Named marker) : NativeGoldNttTranscriptExtension.Marker marker := by
  refine ⟨named.1,?_⟩
  intro other member
  rw [named.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide +kernel

theorem named_zero {marker : TranscriptFrame.Frame} (named : Named marker) : NativeGoldSingleZeroMarkerExtension.Marker marker := by
  refine ⟨named.1,?_⟩
  intro other member
  rw [named.2]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem named_lookup {marker : TranscriptFrame.Frame} (named : Named marker) : NativeGoldLookupParentExtension.Marker marker :=
  ⟨named.1,⟨by rw [named.2]; decide +kernel,by rw [named.2]; decide +kernel,by rw [named.2]; decide +kernel⟩,
    by rw [named.2]; decide +kernel,by rw [named.2]; decide +kernel,named_pcs named,
    by rw [named.2]; decide +kernel,by rw [named.2]; decide +kernel,named_batch named⟩

theorem compression_avoiding {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldKeySwitchSampling.Trace width fuel world count before result log)
    (marker : TranscriptFrame.Frame) (typed : marker.label ≠ utf8 "typed request kind")
    (prime : marker.label ≠ utf8 "field challenge kind") (header : marker.kind ≠ 4) (receipt : marker.kind ≠ 5) :
    ∀ after, result = .done after → AvoidingExtension marker before.parent after.parent := by
  induction trace with
  | done before =>
      intro after same
      cases same
      exact ⟨[],by simp,by simp [TranscriptFrame.encodeMany],rfl,by simp⟩
  | stopped remaining before status log executed result stopped =>
      intro after done
      cases computed : NativeGoldNttRelationSampling.step before (NativeGoldKeySwitchSampling.request width before.parent) status <;> simp_all
  | passed remaining before next status log later result executed advanced tail ih =>
      intro after done
      obtain ⟨state,parent,pair,statusAt,_,same⟩ := NativeGoldNttRelationSampling.step_spec before next _ status advanced
      have collected := (congrArg Prod.fst executed).trans statusAt
      have extended := NativePrimeIndexExtension.prime_finished_avoiding marker NativeFields.goldilocksModulus fuel before.parent .vector
        (utf8 "canonical key-switch public input challenges") width world (by decide +kernel) typed prime header receipt
        state parent collected
      have first : AvoidingExtension marker before.parent next.parent := by rw [same]; exact extended
      exact first.trans (ih after done)

theorem input_avoiding {Memory : Type} (ctx : NativeGoldKeySwitchInput.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : NativeGoldKeySwitchInput.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (size : ctx.table.values.length ≤ 2048)
    (small : (ctx.input.parameters 3).width.val ≤ 4 ∧ (ctx.input.parameters 3).numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (named : Named marker) :
    AvoidingExtension marker ctx.parent progress.parent := by
  have original := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) executed
  obtain ⟨valid,same,_⟩ := NativeGoldKeySwitchInputFrames.binding_attachment ctx world work.bound original.1 size
  have bound : AvoidingExtension marker ctx.parent work.bound.parent := by
    rw [same]
    exact AvoidingExtension.absorb marker ctx.parent _ valid
      (named_ne named (other := utf8 "canonical key-switch known input v1") rfl (by decide +kernel))
  have sampled := compression_avoiding
    (NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
      (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent,[]⟩ world)
    marker (by rw [named.2]; decide +kernel) (by rw [named.2]; decide +kernel) (by rw [named.1]; decide)
    (by rw [named.1]; decide) work.sampled original.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchInput.items ctx work) ⟨work.sampled.parent,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldKeySwitchInput.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    have same := List.mem_singleton.mp member
    subst item
    exact small
  have opened := NativeGoldRelationTranscriptExtension.openings_trace_avoiding trace calls marker (named_pcs named)
    progress original.2.2.2
  exact bound.trans (sampled.trans opened)

/-- Size facts of an accepted key-switch prefix used by its transcript lemmas. -/
structure Sizes {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (product : Product Memory) : Prop where
  table : product.front.table.values.length ≤ 2048
  width : product.front.shape.width.val ≤ 4
  polynomial : product.front.shape.polynomialSize.val ≤ 1024
  items : ∀ item ∈ NativeGoldKeySwitchWire.nttItems ctx.input,
    (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
    (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21)
  shape : NativeGoldSingleZeroFrameBounds.Small product.context.shape
  factors : product.context.shape.numFactors.val ≤ 2^21
  sources : ∀ source ∈ product.context.sources.val,
    source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21
  parent : product.context.parent = product.ntt.parent

theorem sizes {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21) :
    Sizes ctx product := by
  have original := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world product.front product.ntt product.context _ executed
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.parent ctx.input world product.front.bound original.bound
  have table := NativeGoldKeySwitchTables.input_spec ctx.input product.front.table original.table
  have tableSize : product.front.table.values.length ≤ 2048 := by
    rw [table.2.1,List.length_append,List.length_map,List.length_take]
    omega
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
  exact ⟨tableSize,width,n,items,shapeSmall.1,shapeSmall.2.trans (by decide +kernel),sources,context.2.2.1⟩

/-- From the binding frame to the end of the key-product relation. -/
theorem front_avoiding {Memory : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (product : Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (accumulator : ctx.input.accumulator.val.length ≤ 2048)
    (small : ∀ index, (ctx.input.parameters index).width.val ≤ 4 ∧ (ctx.input.parameters index).numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (named : Named marker) :
    AvoidingExtension marker product.front.bound.parent product.progress.parent := by
  have original := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world product.front product.ntt product.context _ executed
  have facts := sizes ctx single batch memory world product executed accumulator small
  have input := input_avoiding (NativeGoldKeySwitchPrefix.inputContext ctx product.front.bound product.front.table)
    single memory world product.front.work product.front.input original.input facts.table (small 3) marker named
  have ntt := NativeGoldNttFullExtension.loop_avoiding ctx.tables product.front.shape ctx.fieldFuel batch ctx.workerFuel 0
    (NativeGoldKeySwitchWire.nttItems ctx.input) ⟨product.front.input.parent,product.front.input.memory,[]⟩ world product.ntt
    original.transformed facts.width facts.polynomial facts.items marker (named_ntt named) (named_batch named)
  have verified := NativeGoldRelationTranscriptExtension.program_avoiding product.context single product.ntt.memory world
    product.prepared product.machine product.claim product.query product.parent product.progress original.verified
    facts.shape facts.factors facts.sources marker (by rw [named.2]; decide +kernel) (by rw [named.2]; decide +kernel)
    (named_zero named) (named_pcs named)
  rw [facts.parent] at verified
  exact input.trans (ntt.trans verified)

/-- From the binding frame to the parent entering the extraction. -/
theorem program_avoiding {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (bits : ctx.front.input.key.config.bits.val ≤ 20)
    (marker : TranscriptFrame.Frame) (named : Named marker) :
    AvoidingExtension marker reached.product.front.bound.parent reached.completed.batches.parent := by
  have actual := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have front := front_avoiding ctx.front single batch memory world reached.product actual.front accumulator small marker named
  have original := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context actual.context
  have config := NativeGoldKeySwitchLookupFrames.original_config ctx reached.product reached.context actual.context
  have extension := NativeGoldRadixFullExtension.completed_avoiding reached.context single batch reached.product.progress.memory world
    reached.radix reached.lookup reached.completed actual.radix actual.completed
    (by rw [config.1]; exact bits) (by rw [original.2.1]; exact small 3)
    (by rw [original.2.2.2.2.1]; exact small 5) marker
    (by rw [named.2]; decide +kernel) (by rw [named.2]; decide +kernel) (by rw [named.2]; decide +kernel)
    (by rw [named.2]; decide +kernel) (named_lookup named)
  rw [original.2.2.2.2.2.2.1] at extension
  exact front.trans extension

/-- The header of the single equality request avoids the binding label. -/
theorem request_avoiding (parent : Transcript) (shape : Shape) (request : Request) (header : Header parent shape request)
    (small : NativeGoldSingleZeroFrameBounds.Small shape) (marker : TranscriptFrame.Frame) (named : Named marker) :
    AvoidingExtension marker parent (fieldPhase request).pending := by
  have shaped := NativeGoldSingleZeroFrameBounds.bind_shape_avoiding parent shape small marker (by rw [named.2]; decide +kernel)
  change AvoidingExtension marker parent (NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count).pending
  rw [header.2.1,header.2.2.1]
  have typed : AvoidingExtension marker (NativeGoldSingleZeroWire.bindShape parent shape)
      (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (named_ne named (other := utf8 "typed request kind") rfl (by decide +kernel))
  have prime : AvoidingExtension marker (TypedFieldRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector)
      (NativePrimeRequest.prepare (NativeGoldSingleZeroWire.bindShape parent shape) .vector) :=
    AvoidingExtension.absorb marker _ ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (named_ne named (other := utf8 "field challenge kind") rfl (by decide +kernel))
  exact shaped.trans (typed.trans (prime.trans
    (AvoidingExtension.beginField marker _ NativeGoldPackedZeroVerifier.equalityLabel goldilocksModulus request.count.val
      (by decide +kernel) (by rw [named.1]; decide))))

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingTail
