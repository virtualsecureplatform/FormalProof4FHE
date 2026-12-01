module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing
public import FormalProof4FHE.HasteBoots.NativeSharedLookupConfig
@[expose] public section

/-! Native radix request construction supplies the original trusted public
configuration checks. No reconstruction or normalization changes table bytes,
source slots, row order, logical lengths or repetitions. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity
open NativeGoldRadixBinding (Config)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem request (config : Config) (digits limb : ℕ) (out : Request)
    (computed : NativeGoldRadixConstruction.request config digits limb = some out) :
    NativeTupleLookupConfig.Spec out.toModel.terminal.logicalLength out.toModel.repetitions out.toModel.table ∧
      out.toModel.columns = NativeTupleLookupConfig.columns out.toModel.table := by
  unfold NativeGoldRadixConstruction.request at computed
  obtain ⟨table,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · rename_i valid
    obtain ⟨digit,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨incoming,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨outgoing,_,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨(NativeTupleLookupConfig.valid_iff _ _ _).mp valid,rfl⟩
  · cases rest

private theorem checked_list (config : Config) (digits : ℕ) {limbs : List ℕ} {entries : List Request}
    (related : List.Forall₂ (fun limb raw => NativeGoldRadixConstruction.request config digits limb = some raw) limbs entries) :
    ∀ raw ∈ entries, NativeTupleLookupConfig.Spec raw.toModel.terminal.logicalLength raw.toModel.repetitions raw.toModel.table ∧
      raw.toModel.columns = NativeTupleLookupConfig.columns raw.toModel.table := by
  induction related with
  | nil => intro raw member; cases member
  | @cons limb raw limbs entries built rest ih =>
    intro selected member
    rcases List.mem_cons.mp member with same | later
    · subst selected
      exact request config digits limb raw built
    · exact ih selected later

theorem requests (config : Config) (out : Vector Request)
    (computed : NativeGoldRadixConstruction.requests config = some out) :
    NativeSharedLookupConfig.Valid (out.val.map Request.toModel) := by
  obtain ⟨digits,_,_,related⟩ := NativeGoldRadixConstruction.requests_spec config out computed
  intro model member
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp member
  exact checked_list config digits.val related raw present

theorem radix {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result) :
    NativeSharedLookupConfig.Valid (reached.requests.val.map Request.toModel) := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  exact requests ctx.input.config reached.requests actual.2.2.2.2.1

theorem initialized_standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Memory)
    (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (∀ receipt ∈ prior.prior.radix.receipts,
      NativeSharedLookupConfig.Valid (receipt.reached.requests.val.map Request.toModel)) ∧
    NativeSharedLookupConfig.Valid (reached.radix.requests.val.map Request.toModel) := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have facts := ConstructedGoldClassicalRadixEntry.initialized radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt prior.prior.radix accumulator.1
  have native := NativeGoldKeySwitchProgram.program_origin (ConstructedGoldClassicalKeySwitchEntry.nativeContext original prior)
    radix.ntt.single radix.ntt.batch prior.progress.memory world reached _ keySwitch.2
  refine ⟨?_,NativeGoldRadixRequestValidity.radix reached.context radix.ntt.single radix.ntt.batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix⟩
  intro receipt member
  have checked := facts.2.2.2.2 receipt member
  exact NativeGoldRadixRequestValidity.radix
    (receipt.call.context (ConstructedGoldClassicalRadixEntry.loopInput radix).runtime receipt.before)
    radix.ntt.single radix.ntt.batch receipt.memory world receipt.reached receipt.lookup checked.2.1

end
end FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity
