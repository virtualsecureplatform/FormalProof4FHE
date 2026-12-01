module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixComparison
@[expose] public section

/-! Original prepared job ordinals select their literal native radix request
and canonical comparison dictionary. Repetitions and identical public rows do
not permit selecting a different request by an equality search. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin
open NativeGoldRadixProgram (Context Reached lookupContext)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open NativeSharedLookupBody (Bound)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Record {Memory : Type} (ctx : Context) (world : World) (reached : Reached Memory) (body : Bound)
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body) (index : Fin origin.ready.jobs.length) where
  request : Request
  rawAt : reached.requests.val[(origin.ready.jobs.get index).tag.ordinal.val]? = some request
  model : (origin.ready.jobs.get index).tag.request = request.toModel
  limb : Fin reached.bound.geometry.digits.val
  ordinal : limb.val = (origin.ready.jobs.get index).tag.ordinal.val
  constructed : NativeGoldRadixConstruction.request ctx.input.config reached.bound.geometry.digits.val limb.val = some request
  spec : NativeGoldRadixComparison.Spec ctx.input.config reached.bound.geometry.digits limb request

theorem job {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (body : Bound) (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body)
    (index : Fin origin.ready.jobs.length) : Nonempty (Record ctx world reached body origin index) := by
  let lookup := lookupContext ctx reached
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have binding := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound actual.1
  have counted := (NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry binding.1).1
  obtain ⟨digits,countAt,length,related⟩ := NativeGoldRadixConstruction.requests_spec ctx.input.config reached.requests actual.2.2.2.2.1
  have equal : digits = reached.bound.geometry.digits := Option.some.inj (countAt.symm.trans counted)
  subst digits
  have contract := NativeSharedLookupPrelude.protocol_contract lookup.requests.property.le (NativeSharedLookupParent.models lookup.requests)
    origin.geometry.geometry.1 lookup.proof.values.multiplicities lookup.proof.roots.val lookup.proof.roots.property
    7 lookup.lookupFuel lookup.equalityFuel _ world origin.ready origin.prepared
  have tags := (NativeSharedLookupPrepared.prepare_spec _ _ _ contract.prepared).1
  have tagged : (origin.ready.jobs.get index).tag ∈ NativeSharedLookupStatement.tags lookup.requests.property.le (NativeSharedLookupParent.models lookup.requests) := by
    rw [←tags]
    exact List.mem_map.mpr ⟨origin.ready.jobs.get index,List.get_mem _ _,rfl⟩
  have requestAt := (NativeSharedLookupProofShape.tag_request lookup.requests.property.le (NativeSharedLookupParent.models lookup.requests) _ tagged).2
  rw [NativeSharedLookupParent.models_list,List.getElem?_map] at requestAt
  obtain ⟨raw,rawAt,model⟩ := Option.map_eq_some_iff.mp requestAt
  obtain ⟨inside,rawEq⟩ := List.getElem?_eq_some_iff.mp rawAt
  let limb : Fin reached.bound.geometry.digits.val := ⟨(origin.ready.jobs.get index).tag.ordinal.val,by rw [←length]; exact inside⟩
  have built := related.get (by simpa only [List.length_range] using limb.isLt) inside
  have constructed : NativeGoldRadixConstruction.request ctx.input.config reached.bound.geometry.digits.val limb.val = some raw := by
    simp only [List.get_eq_getElem,List.getElem_range] at built
    change NativeGoldRadixConstruction.request ctx.input.config reached.bound.geometry.digits.val (origin.ready.jobs.get index).tag.ordinal.val = some raw
    exact built.trans (congrArg some rawEq)
  exact ⟨⟨raw,rawAt,model.symm,limb,rfl,constructed,NativeGoldRadixComparison.request ctx.input.config _ counted limb raw constructed⟩⟩

theorem limb_job {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (body : Bound) (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body)
    (limb : Fin reached.bound.geometry.digits.val) :
    ∃ index, ∃ record : Record ctx world reached body origin index,
      record.limb = limb ∧ (origin.ready.jobs.get index).tag.repetition = 0 := by
  let lookup := lookupContext ctx reached
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have binding := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound actual.1
  have counted := (NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry binding.1).1
  obtain ⟨digits,countAt,length,related⟩ := NativeGoldRadixConstruction.requests_spec ctx.input.config reached.requests actual.2.2.2.2.1
  have equal : digits = reached.bound.geometry.digits := Option.some.inj (countAt.symm.trans counted)
  subst digits
  let requestIndex : Fin reached.requests.val.length := ⟨limb.val,by rw [length]; exact limb.isLt⟩
  let raw := reached.requests.val.get requestIndex
  have built := related.get (by simpa only [List.length_range] using limb.isLt) requestIndex.isLt
  have constructed : NativeGoldRadixConstruction.request ctx.input.config reached.bound.geometry.digits.val limb.val = some raw := by
    simpa only [List.get_eq_getElem,List.getElem_range,requestIndex,raw] using built
  have spec := NativeGoldRadixComparison.request ctx.input.config _ counted limb raw constructed
  have positive : 0 < raw.toModel.repetitions := by
    change 0 < raw.config.repetitions.val
    rw [spec.repetitions]
    exact Nat.pos_of_ne_zero (NativeGoldPbsDigits.count_spec _ _ _ _ counted).1.2.2.2.1
  let tag : NativeSharedLookupStatement.Tagged :=
    ⟨⟨requestIndex.val,requestIndex.isLt.trans_le reached.requests.property.le⟩,0,raw.toModel⟩
  have tagged : tag ∈ NativeSharedLookupStatement.tags lookup.requests.property.le (NativeSharedLookupParent.models lookup.requests) := by
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨requestIndex,rfl⟩,?_⟩
    exact List.mem_ofFn.mpr ⟨⟨0,positive⟩,rfl⟩
  have contract := NativeSharedLookupPrelude.protocol_contract lookup.requests.property.le (NativeSharedLookupParent.models lookup.requests)
    origin.geometry.geometry.1 lookup.proof.values.multiplicities lookup.proof.roots.val lookup.proof.roots.property
    7 lookup.lookupFuel lookup.equalityFuel _ world origin.ready origin.prepared
  have tags := (NativeSharedLookupPrepared.prepare_spec _ _ _ contract.prepared).1
  rw [←tags] at tagged
  obtain ⟨prepared,member,same⟩ := List.mem_map.mp tagged
  obtain ⟨index,atIndex⟩ := List.mem_iff_get.mp member
  have tagAt : (origin.ready.jobs.get index).tag = tag := by rw [atIndex]; exact same
  obtain ⟨record⟩ := job ctx single batch memory world reached result computed body origin index
  refine ⟨index,record,Fin.ext ?_,?_⟩
  · exact record.ordinal.trans (congrArg (fun value : NativeSharedLookupStatement.Tagged => value.ordinal.val) tagAt)
  · exact congrArg NativeSharedLookupStatement.Tagged.repetition tagAt

def Covered {Memory : Type} (ctx : Context) (world : World) (reached : Reached Memory) (body : Bound) : Prop :=
  ∀ origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body,
    (∀ index, Nonempty (Record ctx world reached body origin index)) ∧
    (∀ limb, ∃ index, ∃ record : Record ctx world reached body origin index,
      record.limb = limb ∧ (origin.ready.jobs.get index).tag.repetition = 0)

theorem radix {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (body : Bound) : Covered ctx world reached body := by
  intro origin
  exact ⟨job ctx single batch memory world reached result computed body origin,
    limb_job ctx single batch memory world reached result computed body origin⟩

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      Covered
        (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput (ConstructedGoldClassicalStandardEntry.original ctx).monomial.accumulator.radix).runtime receipt.before)
        world receipt.reached receipt.completed.prepared.body) ∧
    Covered reached.context world reached.radix reached.completed.prepared.body := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have facts := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  refine ⟨?_,NativeGoldRadixComparisonOrigin.radix reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix reached.completed.prepared.body⟩
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact NativeGoldRadixComparisonOrigin.radix
    (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before)
    radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.2.1 receipt.completed.prepared.body

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin
