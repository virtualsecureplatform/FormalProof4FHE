module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
@[expose] public section

/-! The final key switch's original coefficient slot `d` has an actual NTT
receipt before product verification, radix lookup and extraction. Selection
uses the ordered slot, including repeated roots, rather than root search. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
open NativeGoldKeySwitchPrefix (Context Prepared nttProgram)
open NativeGoldPbsNttLoop (Receipt)
open NativeGoldRelationVerification (Outcome)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem observations {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : Outcome Memory)
    (computed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = .verification prepared ntt context result) :
    (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.2 =
      (run (NativeGoldKeySwitchBinding.binding ctx.parent ctx.input) world).run.2 ++
      ((run (NativeGoldKeySwitchInput.program (NativeGoldKeySwitchPrefix.inputContext ctx prepared.bound prepared.table) single memory) world).run.2 ++
      ((run (NativeGoldKeySwitchPrefix.links ctx prepared.bound prepared.table prepared.work prepared.input) world).run.2 ++
      ((run (nttProgram ctx prepared batch) world).run.2 ++
      (run (NativeGoldRelationVerification.program context single ntt.memory) world).run.2))) := by
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world prepared ntt context result computed
  simp only [NativeGoldKeySwitchPrefix.program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.bound,
    NativeGoldKeySwitchPrefix.afterBinding,origin.counts,ite_true,origin.table,origin.input,NativeGoldKeySwitchPrefix.afterInput,
    origin.links,origin.transformed,NativeGoldKeySwitchPrefix.afterNTT,origin.assembled,run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]

theorem ntt_observed {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : Outcome Memory)
    (computed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = .verification prepared ntt context result) :
    (run (nttProgram ctx prepared batch) world).run.2.Sublist
      (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.2 := by
  rw [observations ctx single batch memory world prepared ntt context result computed]
  exact (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- Recover any original NTT slot by its ordinal in the key-switch prefix. -/
theorem initialized_at {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : Outcome Memory)
    (computed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = .verification prepared ntt context result)
    (slot : ℕ) (inSlots : slot ≤ prepared.bound.digits.val) :
    ∃ receipt : Receipt Memory, receipt ∈ ntt.receipts ∧ receipt.call.index = slot ∧
      receipt.call.coefficients.parameters = ctx.input.parameters 0 ∧ receipt.call.evaluations.parameters = ctx.input.parameters 1 ∧
      ctx.input.proof.coefficients.val[slot]? = some receipt.call.coefficients.root ∧
      ctx.input.proof.evaluations.val[slot]? = some receipt.call.evaluations.root ∧
      ctx.input.proof.ntt.val[slot]? = some receipt.call.proof ∧
      NativeGoldPbsNttLoop.Checked ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel world receipt ∧
      (run (NativeGoldNttRelationProgram.program (receipt.call.context ctx.tables prepared.shape ctx.fieldFuel ctx.workerFuel receipt.before)
        batch receipt.memory) world).run.2.Sublist (run (nttProgram ctx prepared batch) world).run.2 := by
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world prepared ntt context result computed
  have binding := NativeGoldKeySwitchBinding.binding_origin ctx.parent ctx.input world prepared.bound origin.bound
  have counts := NativeGoldKeySwitchWire.privateCounts_spec _ _ binding.2.2.1
  have proofs := NativeGoldKeySwitchWire.nttCounts_spec _ _ origin.counts
  let inputs := NativeGoldKeySwitchWire.nttItems ctx.input
  have inside : slot < inputs.length := by
    simp only [inputs,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.length_zip,List.length_map,counts.1,counts.2,proofs,Nat.min_self]
    omega
  let item := inputs[slot]
  let call : NativeGoldPbsNttLoop.Call := ⟨slot,item.1.1,item.1.2,item.2⟩
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel 0 inputs
    ⟨prepared.input.parent,prepared.input.memory,[]⟩ world
  have ordered := trace.done_calls ntt origin.transformed
  have present : call ∈ ntt.receipts.map Receipt.call := by
    rw [ordered]
    simp only [List.map_nil,List.nil_append]
    apply List.mem_map.mpr
    refine ⟨(item,slot),?_,rfl⟩
    have entry := List.getElem_mem (l := inputs.zipIdx 0) (n := slot) (by simpa only [List.length_zipIdx] using inside)
    simpa only [List.getElem_zipIdx,Nat.zero_add,item] using entry
  obtain ⟨receipt,member,same⟩ := List.mem_map.mp present
  have checked := trace.receipts ntt origin.transformed receipt member
  rcases checked with impossible | checked
  · cases impossible
  refine ⟨receipt,member,?_,?_,?_,?_,?_,?_,checked.1,checked.2⟩
  · rw [same]
  · rw [same]
    simp only [call,item,inputs,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.getElem_zip,List.getElem_map]
  · rw [same]
    simp only [call,item,inputs,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.getElem_zip,List.getElem_map]
  · rw [same,List.getElem?_eq_getElem (by omega)]
    simp only [call,item,inputs,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.getElem_zip,List.getElem_map]
  · rw [same,List.getElem?_eq_getElem (by omega)]
    simp only [call,item,inputs,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.getElem_zip,List.getElem_map]
  · rw [same,List.getElem?_eq_getElem (by omega)]
    simp only [call,item,inputs,NativeGoldKeySwitchWire.nttItems,List.getElem_zip]

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (prepared : Prepared Memory)
    (ntt : NativeGoldPbsNttLoop.Progress Memory) (context : NativeGoldRelationVerification.Context) (result : Outcome Memory)
    (computed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = .verification prepared ntt context result) :
    ∃ receipt : Receipt Memory, receipt ∈ ntt.receipts ∧ receipt.call.index = prepared.bound.digits.val ∧
      receipt.call.coefficients.parameters = ctx.input.parameters 0 ∧ receipt.call.evaluations.parameters = ctx.input.parameters 1 ∧
      ctx.input.proof.coefficients.val[prepared.bound.digits.val]? = some receipt.call.coefficients.root ∧
      ctx.input.proof.evaluations.val[prepared.bound.digits.val]? = some receipt.call.evaluations.root ∧
      ctx.input.proof.ntt.val[prepared.bound.digits.val]? = some receipt.call.proof ∧
      NativeGoldPbsNttLoop.Checked ctx.tables prepared.shape ctx.fieldFuel batch ctx.workerFuel world receipt ∧
      (run (NativeGoldNttRelationProgram.program (receipt.call.context ctx.tables prepared.shape ctx.fieldFuel ctx.workerFuel receipt.before)
        batch receipt.memory) world).run.2.Sublist (run (nttProgram ctx prepared batch) world).run.2 :=
  initialized_at ctx single batch memory world prepared ntt context result computed _ le_rfl

private theorem interleaved_pair_at {A : Type} (pairs : List (A × A)) (index : ℕ) (pair : A × A)
    (found : pairs[index]? = some pair) :
    (pairs.flatMap (fun pair => [pair.1,pair.2]))[2*index]? = some pair.1 ∧
      (pairs.flatMap (fun pair => [pair.1,pair.2]))[2*index+1]? = some pair.2 := by
  induction pairs generalizing index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      have same : head = pair := Option.some.inj found
      subst head
      exact ⟨rfl, rfl⟩
    | succ index =>
      simpa only [List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_succ, Nat.add_assoc,
        List.getElem?_cons_succ] using ih index found

/-- Before the final factor, each original digit/key pair occupies the
successive positions used in the terminal product formula. -/
theorem product_digit_key_sources (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize)
    (keys sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (computed : NativeGoldKeySwitchWire.productSources input count keys = some sources)
    (index : ℕ) (inside : index < count.val)
    (digit key : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (digitAt : (NativeGoldKeySwitchWire.evaluations input).val[index]? = some digit)
    (keyAt : keys.val[index]? = some key) :
    sources.val[2*index]? = some digit ∧ sources.val[2*index+1]? = some key := by
  let evals := (NativeGoldKeySwitchWire.evaluations input).val.take count.val
  have evalAt : evals[index]? = some digit := by
    unfold evals
    rw [List.getElem?_take_of_lt inside, digitAt]
  obtain ⟨evalBound, evalEq⟩ := List.getElem?_eq_some_iff.mp evalAt
  obtain ⟨keyBound, keyEq⟩ := List.getElem?_eq_some_iff.mp keyAt
  have zipBound : index < (evals.zip keys.val).length := by
    rw [List.length_zip]
    omega
  have zipped : (evals.zip keys.val)[index]? = some (digit,key) := by
    rw [List.getElem?_eq_getElem zipBound, List.getElem_zip, evalEq, keyEq]
  obtain ⟨first, second⟩ := interleaved_pair_at (evals.zip keys.val) index (digit,key) zipped
  unfold NativeGoldKeySwitchWire.productSources at computed
  have ordered := NativeGoldNttRelationData.vector_spec _ _ computed
  change sources.val = ((evals.zip keys.val).flatMap (fun pair => [pair.1,pair.2])) ++ _ at ordered
  rw [ordered, List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp second).1]
  exact ⟨first, second⟩

set_option maxHeartbeats 600000 in
/-- The two openings at a digit's product slots use the original digit
evaluation and original public key. The digit evaluation also retains
its original accepted NTT evaluation receipt. -/
theorem original_product_digit_key_receipts {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (product : NativeGoldKeySwitchProgram.Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome)
    (index : Fin product.front.bound.digits.val) :
    ∃ (digitRoot keyRoot : NativeRootMessage.Digest) (digit key : NativeGoldRelationOpenings.Receipt Memory)
      (child : Receipt Memory) (evaluation : NativeGoldNttRelationOpenings.Receipt Memory),
      ctx.input.proof.evaluations.val[index.val]? = some digitRoot ∧ ctx.input.key.roots.val[index.val]? = some keyRoot ∧
      digit ∈ product.progress.receipts ∧ key ∈ product.progress.receipts ∧
      digit.call.index = 2*index.val ∧ key.call.index = 2*index.val+1 ∧
      digit.call.source = ⟨ctx.input.parameters 1,digitRoot⟩ ∧ key.call.source = ⟨ctx.input.parameters 2,keyRoot⟩ ∧
      digit.call.query = product.query ∧ key.call.query = product.query ∧
      product.context.proof.values.val[2*index.val]? = some digit.call.value ∧
      product.context.proof.values.val[2*index.val+1]? = some key.call.value ∧
      NativeGoldRelationOpenings.Checked product.context.tables product.context.fieldFuel single product.context.workerFuel world digit ∧
      NativeGoldRelationOpenings.Checked product.context.tables product.context.fieldFuel single product.context.workerFuel world key ∧
      child ∈ product.ntt.receipts ∧ child.call.index = index.val ∧
      evaluation ∈ child.completion.receipts ∧ evaluation.call.index = 1 ∧
      evaluation.call.source = digit.call.source ∧
      NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel batch ctx.workerFuel world evaluation ∧
      (run (NativeGoldBatchPcsProgram.program (evaluation.call.context ctx.tables ctx.fieldFuel evaluation.before)
        batch ctx.workerFuel evaluation.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.2 := by
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world
    product.front product.ntt product.context _ executed
  have assembled := (NativeGoldKeySwitchPrefix.productContext_spec ctx product.front product.ntt product.context origin.assembled).2.1
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts ctx.parent ctx.input world product.front.bound origin.bound
  have keys := (NativeGoldKeySwitchPrefix.links_origin ctx product.front.bound product.front.table
    product.front.work product.front.input world product.front origin.links).2.2.2.2.1
  have publicKeys := (NativeGoldPbsParameters.public_origin (ctx.input.parameters 2) ctx.input.key.context
    ctx.input.key.roots world product.front.keys keys).2
  have digitBound : index.val < ctx.input.proof.evaluations.val.length :=
    index.isLt.trans_le (by rw [counts.2.2.2.2.1]; omega)
  have keyBound : index.val < ctx.input.key.roots.val.length :=
    index.isLt.trans_le (by rw [counts.2.2.1])
  let digitRoot := ctx.input.proof.evaluations.val[index.val]'digitBound
  let keyRoot := ctx.input.key.roots.val[index.val]'keyBound
  have digitAt : ctx.input.proof.evaluations.val[index.val]? = some digitRoot := List.getElem?_eq_getElem digitBound
  have keyAt : ctx.input.key.roots.val[index.val]? = some keyRoot := List.getElem?_eq_getElem keyBound
  have digitSource : (NativeGoldKeySwitchWire.evaluations ctx.input).val[index.val]? =
      some ⟨ctx.input.parameters 1,digitRoot⟩ := by
    simp only [NativeGoldKeySwitchWire.evaluations, NativeGoldPbsParameters.publicSources, List.getElem?_map, digitAt, Option.map_some]
  have keySource : product.front.keys.val[index.val]? = some ⟨ctx.input.parameters 2,keyRoot⟩ := by
    simp only [publicKeys, NativeGoldPbsParameters.publicSources, List.getElem?_map, keyAt, Option.map_some]
  obtain ⟨first, second⟩ := product_digit_key_sources ctx.input product.front.bound.digits product.front.keys
    product.context.sources assembled index.val index.isLt _ _ digitSource keySource
  obtain ⟨digit, digitMem, digitIndex, digitEq, digitQuery, digitRow, digitChecked, _⟩ :=
    NativeGoldRelationAccepted.opening_at_source product.context single product.ntt.memory world
      product.prepared product.machine product.claim product.query product.parent product.progress origin.verified _ _ first
  obtain ⟨key, keyMem, keyIndex, keyEq, keyQuery, keyRow, keyChecked, _⟩ :=
    NativeGoldRelationAccepted.opening_at_source product.context single product.ntt.memory world
      product.prepared product.machine product.claim product.query product.parent product.progress origin.verified _ _ second
  obtain ⟨child, childMember, childIndex, _, childParameters, _, childRoot, _, childChecked, childLog⟩ :=
    initialized_at ctx single batch memory world product.front product.ntt product.context _ executed
      index.val index.isLt.le
  let ntt := child.call.context ctx.tables product.front.shape ctx.fieldFuel ctx.workerFuel child.before
  obtain ⟨evaluation, evMember, evIndex, evSource, _, _, _, evChecked, evLog⟩ :=
    NativeGoldNttCoefficientReceipt.initialized_evaluation ntt batch child.memory world child.work child.completion childChecked
  have rootEq := Option.some.inj (childRoot.symm.trans digitAt)
  have childSource : child.call.evaluations = ⟨ctx.input.parameters 1,digitRoot⟩ := by
    rw [← childParameters, ← rootEq]
  exact ⟨digitRoot, keyRoot, digit, key, child, evaluation, digitAt, keyAt, digitMem, keyMem,
    digitIndex, keyIndex, digitEq, keyEq, digitQuery, keyQuery, digitRow, keyRow, digitChecked, keyChecked,
    childMember, childIndex, evMember, evIndex, evSource.trans (childSource.trans digitEq.symm), evChecked,
    evLog.trans (childLog.trans (ntt_observed ctx single batch memory world product.front product.ntt
      product.context _ executed))⟩

/-- The endpoint of the product source vector is the original evaluation
slot after the digit/key pairs. -/
theorem product_final_source (input : NativeGoldKeySwitchWire.Input) (count : NativeUsizeMessage.Usize)
    (keys sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (computed : NativeGoldKeySwitchWire.productSources input count keys = some sources)
    (source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)
    (found : (NativeGoldKeySwitchWire.evaluations input).val[count.val]? = some source) :
    sources.val[sources.val.length - 1]? = some source := by
  obtain ⟨inside, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  have tail : ((NativeGoldKeySwitchWire.evaluations input).val.drop count.val).take 1 = [source] := by
    rw [List.drop_eq_getElem_cons inside, atIndex]
    rfl
  unfold NativeGoldKeySwitchWire.productSources at computed
  have ordered := NativeGoldNttRelationData.vector_spec _ _ computed
  rw [tail] at ordered
  rw [ordered, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]

/-- The final NTT evaluation batch and the last accepted product factor
open the same original source object, including its root and parameters. -/
theorem final_evaluation_product_source {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (product : NativeGoldKeySwitchProgram.Product Memory)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.1 = product.outcome) :
    ∃ (child : Receipt Memory) (evaluation : NativeGoldNttRelationOpenings.Receipt Memory)
      (factor : NativeGoldRelationOpenings.Receipt Memory),
      child ∈ product.ntt.receipts ∧ child.call.index = product.front.bound.digits.val ∧
      evaluation ∈ child.completion.receipts ∧ evaluation.call.index = 1 ∧
      factor ∈ product.progress.receipts ∧ factor.call.index = 2 * product.front.bound.digits.val ∧
      product.context.proof.values.val[2 * product.front.bound.digits.val]? = some factor.call.value ∧
      evaluation.call.source = factor.call.source ∧
      NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel batch ctx.workerFuel world evaluation ∧
      NativeGoldRelationOpenings.Checked product.context.tables product.context.fieldFuel single
        product.context.workerFuel world factor ∧
      (run (NativeGoldBatchPcsProgram.program (evaluation.call.context ctx.tables ctx.fieldFuel evaluation.before)
        batch ctx.workerFuel evaluation.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.2 ∧
      (run (NativeGoldPcsProgram.program (factor.call.context product.context.tables product.context.fieldFuel factor.before)
        single product.context.workerFuel factor.memory) world).run.2.Sublist
        (run (NativeGoldKeySwitchPrefix.program ctx single batch memory) world).run.2 := by
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx single batch memory world
    product.front product.ntt product.context _ executed
  have context := NativeGoldKeySwitchPrefix.productContext_spec ctx product.front product.ntt product.context origin.assembled
  have assembled := context.2.1
  have preflight := (NativeGoldRelationAccepted.source_origin product.context single product.ntt.memory world
    product.prepared product.machine product.claim product.query product.parent product.progress origin.verified).1
  have sourceCount := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp preflight
  have endpoint : product.context.sources.val.length - 1 = 2 * product.front.bound.digits.val := by
    rw [sourceCount.2.2.1, NativeGoldKeySwitchWire.productShape_count _ _ _ context.1, Nat.add_sub_cancel]
  obtain ⟨child, childMember, childIndex, _, parameters, _, root, _, childChecked, childLog⟩ :=
    initialized ctx single batch memory world product.front product.ntt product.context _ executed
  let ntt := child.call.context ctx.tables product.front.shape ctx.fieldFuel ctx.workerFuel child.before
  obtain ⟨evaluation, evMember, evIndex, evSource, _, _, _, evChecked, evLog⟩ :=
    NativeGoldNttCoefficientReceipt.initialized_evaluation ntt batch child.memory world child.work child.completion childChecked
  have found : (NativeGoldKeySwitchWire.evaluations ctx.input).val[product.front.bound.digits.val]? =
      some child.call.evaluations := by
    simp only [NativeGoldKeySwitchWire.evaluations, NativeGoldPbsParameters.publicSources,
      List.getElem?_map, root, Option.map_some]
    congr 1
    have same : (⟨ctx.input.parameters 1, child.call.evaluations.root⟩ :
        NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) = child.call.evaluations := by
      rw [← parameters]
    exact same
  have final := product_final_source ctx.input product.front.bound.digits product.front.keys
    product.context.sources assembled child.call.evaluations found
  obtain ⟨factor, factorMember, factorIndex, factorSource, _, valueAt, factorChecked, factorLog⟩ :=
    NativeGoldRelationAccepted.opening_at_source product.context single product.ntt.memory world
      product.prepared product.machine product.claim product.query product.parent product.progress origin.verified
      _ _ final
  refine ⟨child, evaluation, factor, childMember, childIndex, evMember, evIndex, factorMember,
    factorIndex.trans endpoint, endpoint ▸ valueAt, evSource.trans factorSource.symm, evChecked, factorChecked, ?_, ?_⟩
  · exact evLog.trans (childLog.trans (ntt_observed ctx single batch memory world
      product.front product.ntt product.context _ executed))
  · apply factorLog.trans
    rw [observations ctx single batch memory world product.front product.ntt product.context _ executed]
    exact (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)

/-- Each radix digit source is the full coefficient source of the NTT
child at its original ordinal in the same key-switch execution. -/
theorem radix_digit_ntt_source {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (executed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached result)
    (index : Fin reached.product.front.bound.digits.val) :
    ∃ (child : Receipt Memory) (coefficient : NativeGoldNttRelationOpenings.Receipt Memory),
      child ∈ reached.product.ntt.receipts ∧ child.call.index = index.val ∧
      coefficient ∈ child.completion.receipts ∧ coefficient.call.index = 0 ∧
      reached.context.input.digits.val[index.val]? = some coefficient.call.source ∧
      NativeGoldNttRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel batch ctx.front.workerFuel world coefficient := by
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result executed
  have radix := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context origin.context
  obtain ⟨child, member, ordinal, parameters, _, root, _, _, childChecked, _⟩ :=
    initialized_at ctx.front single batch memory world reached.product.front reached.product.ntt
      reached.product.context _ origin.front index.val index.isLt.le
  let ntt := child.call.context ctx.front.tables reached.product.front.shape ctx.front.fieldFuel ctx.front.workerFuel child.before
  obtain ⟨coefficient, coMember, coIndex, coSource, _, _, _, coChecked, _⟩ :=
    NativeGoldNttCoefficientReceipt.initialized ntt batch child.memory world child.work child.completion childChecked
  refine ⟨child, coefficient, member, ordinal, coMember, coIndex, ?_, coChecked⟩
  rw [radix.2.2.2.2.2.1, List.getElem?_take_of_lt index.isLt, coSource]
  change (NativeGoldKeySwitchWire.sources ctx.front.input).val[index.val]? = some child.call.coefficients
  simp only [NativeGoldKeySwitchWire.sources, NativeGoldPbsParameters.publicSources, List.getElem?_map, root, Option.map_some]
  rw [← parameters]

/-- The coefficient opening of the last NTT child and the sole extraction
opening use the identical source descriptor in one completed key switch.
Both worker observation lists occur in that switch's history. -/
theorem final_coefficient_extraction_source {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 =
      .verification reached (.verification work (.done progress))) :
    let history := (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2
    ∃ (child : Receipt Memory) (coefficient : NativeGoldNttRelationOpenings.Receipt Memory)
        (extraction : NativeGoldRelationOpenings.Receipt Memory),
      child ∈ reached.product.ntt.receipts ∧ child.call.index = reached.product.front.bound.digits.val ∧
      coefficient ∈ child.completion.receipts ∧ coefficient.call.index = 0 ∧ progress.receipts = [extraction] ∧
      coefficient.call.source = extraction.call.source ∧
      extraction.call.value = ctx.front.input.proof.extraction.value ∧
      NativeGoldNttRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel batch ctx.front.workerFuel world coefficient ∧
      NativeGoldRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel single ctx.front.workerFuel world extraction ∧
      ((run (NativeGoldBatchPcsProgram.program (coefficient.call.context ctx.front.tables ctx.front.fieldFuel coefficient.before)
        batch ctx.front.workerFuel coefficient.memory) world).run.2 ++
      (run (NativeGoldPcsProgram.program (extraction.call.context ctx.front.tables ctx.front.fieldFuel extraction.before)
        single ctx.front.workerFuel extraction.memory) world).run.2).Sublist history := by
  intro history
  have origin := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached _ executed
  let ext := NativeGoldKeySwitchProgram.extractionContext ctx reached
  obtain ⟨child,hchild,ordinal,params,_,root,_,_,checked,sub⟩ :=
    initialized ctx.front single batch memory world reached.product.front reached.product.ntt reached.product.context _ origin.front
  let ntt := child.call.context ctx.front.tables reached.product.front.shape ctx.front.fieldFuel ctx.front.workerFuel child.before
  obtain ⟨coeff,hcoeff,zero,src,_,_,_,checkedCoeff,coeffLog⟩ :=
    NativeGoldNttCoefficientReceipt.initialized ntt batch child.memory world child.work child.completion checked
  obtain ⟨receipt,receipts,call,checkedExt,extLog⟩ :=
    NativeGoldKeySwitchExtraction.initialized_opening_receipt ext single reached.completed.batches.memory world work progress origin.extraction
  have facts := NativeGoldKeySwitchExtraction.initialized ext single reached.completed.batches.memory world work progress origin.extraction
  have equalRoot := Option.some.inj (root.symm.trans facts.2.2.2.1)
  have equalParams := params.trans facts.2.2.1.symm
  refine ⟨child,coeff,receipt,hchild,ordinal,hcoeff,zero,receipts,?_,?_,checkedCoeff,checkedExt,?_⟩
  · rw [call,src]
    change child.call.coefficients = work.terminal.source
    cases a : child.call.coefficients with
    | mk pa ra =>
      cases b : work.terminal.source with
      | mk pb rb =>
        rw [a,b] at equalRoot equalParams
        exact congrArg₂ NativeSharedLookupParent.Oracle.mk equalParams equalRoot
  · rw [call]
    rfl
  · unfold history
    rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached _ executed]
    have prefixLog := coeffLog.trans (sub.trans (ntt_observed ctx.front single batch memory world
      reached.product.front reached.product.ntt reached.product.context _ origin.front))
    exact prefixLog.append (extLog.trans (List.sublist_append_right _ _))


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
