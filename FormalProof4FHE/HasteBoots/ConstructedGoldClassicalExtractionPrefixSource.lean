module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionCut
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlySource
public import FormalProof4FHE.HasteBoots.NativeGoldBatchContextHistory
public import FormalProof4FHE.HasteBoots.GoldContextInput
@[expose] public section

/-! Compute the final coefficient source from the actual executable prefix's
packet and observations. The original allocated parameters, indexed root slot
and observed context hash determine the owner key. The existing common decoder
receives no future extraction state, query, claim, response or oracle world. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix)
open ConstructedGoldClassicalExtractionOrigin (entry context)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeRootFamilySourceSelection (Log)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def parameters {Memory : Type} (ctx : Context Memory) := (entry ctx).initialized.parameters

theorem primitive {Memory : Type} (ctx : Context Memory) : GoldCommonSourceTable.Primitive (parameters ctx) :=
  NativeGoldParameterInitialization.code_primitive (entry ctx).header (entry ctx).request (entry ctx).config
    (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients)).1
    (entry ctx).initialized
    (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients)).2

theorem capacity {Memory : Type} (ctx : Context Memory) : GoldCommonSourceTable.Capacity (parameters ctx) :=
  ConstructedGoldSourceDescriptor.symbol_capacity (entry ctx)
    (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))

abbrev Table {Memory : Type} (ctx : Context Memory) :=
  Fin (2^(parameters ctx).leftVariables.val) → Fin (parameters ctx).code.messageLength.val →
    Fin (parameters ctx).width.val → NativeFields.Goldilocks

def key {Memory : Type} (ctx : Context Memory)
    (packet : ConstructedGoldClassicalExtractionCut.Packet Memory × List Observation) : Option NativeCanonicalLookupWire.Source :=
  match packet.1 with
  | .inr _ => none
  | .inl (_,reached) =>
      (ctx.proof.coefficients.val[reached.product.front.bound.digits.val]?).bind (fun root =>
        ((JointHashCache.project packet.2).cache (GoldContextInput.bytes (parameters ctx))).map (fun digest => (digest,root)))

def table {Memory : Type} (dummy : Digest) (ctx : Context Memory)
    (packet : ConstructedGoldClassicalExtractionCut.Packet Memory × List Observation) (radius : ℕ) : Option (Table ctx) :=
  (key ctx packet).map (fun source => GoldCommonSourceTable.rectangular (parameters ctx) (primitive ctx) (capacity ctx)
    dummy source.1 source.2 (SourceHistoryOwnerLog.selected packet.2 source.1 source.2) radius)

private theorem cached_context (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored) (world : World)
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.2.Sublist history) :
    (JointHashCache.project history).cache (GoldContextInput.bytes parameters) =
      some (InputIndexedOracle.sha512 world (GoldContextInput.bytes parameters)) := by
  have computed := NativeBrakedownContext.context_success NativeGoldBlockCode.description.row parameters
    (GoldContextInput.bytes parameters) (GoldContextInput.input_eq parameters) world
  have member : .hash (GoldContextInput.bytes parameters) (List.ofFn (InputIndexedOracle.sha512 world (GoldContextInput.bytes parameters))) ∈ history := by
    apply observed.subset
    rw [computed]
    exact List.mem_cons_self
  have valid := JointHashCache.project_valid world history truthful
  have known : GoldContextInput.bytes parameters ∈ (JointHashCache.project history).keys := by
    rw [JointHashCache.project_keys,List.mem_toFinset,JointHashCache.mem_hashInputs]
    exact ⟨_,member⟩
  obtain ⟨answer,answerAt⟩ := (valid.1.mem_keys_iff _).mp known
  rw [valid.2 _ _ answerAt] at answerAt
  exact answerAt

theorem initialized_context_prefix_log {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx)) world).run.2.Sublist
      (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2 := by
  have cutRun := ConstructedGoldClassicalExtractionCut.initialized ctx memory world prior reached _ computed
  obtain ⟨child,_,_,_,receipt,_,_,_,sameParameters,_,_,_,_,checked,observed⟩ :=
    ConstructedGoldClassicalExtractionEarlyHistory.initialized ctx memory world prior reached work progress computed
  have contextObserved := NativeGoldBatchContextHistory.completed_context_log
    (receipt.call.context (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.tables
      (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.fieldFuel receipt.before)
    ctx.monomial.accumulator.radix.ntt.batch (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.workerFuel
    receipt.memory world receipt.work receipt.completion checked.1
  have parameterLog : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx)) world).run.2.Sublist
      (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2 := by
    rw [cutRun]
    have seen := contextObserved.trans observed
    change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row receipt.call.source.parameters) world).run.2.Sublist _ at seen
    rw [sameParameters] at seen
    exact seen
  exact parameterLog

theorem initialized_context_log {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx)) world).run.2.Sublist
      (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2 := by
  have observed := initialized_context_prefix_log ctx memory world prior reached work progress computed
  have included : (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.2 := by
    rw [←ConstructedGoldClassicalExtractionCut.resume_program ctx memory,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact observed.trans included

theorem initialized_key {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ digest : Digest,
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx)) world).run.1 = some digest ∧
      key ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run = some (digest,work.terminal.source.root) := by
  have cutRun := ConstructedGoldClassicalExtractionCut.initialized ctx memory world prior reached _ computed
  have parameterLog := initialized_context_prefix_log ctx memory world prior reached work progress computed
  have cached := cached_context (parameters ctx) world (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run.2
    ((ConstructedGoldClassicalExtractionCut.replay ctx memory).truthful world) parameterLog
  have rootAt := ConstructedGoldClassicalExtractionSource.initialized_root ctx memory world prior reached work progress computed
  let digest := InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx))
  refine ⟨digest,?_,?_⟩
  · exact congrArg Prod.fst (NativeBrakedownContext.context_success NativeGoldBlockCode.description.row (parameters ctx)
      (GoldContextInput.bytes (parameters ctx)) (GoldContextInput.input_eq (parameters ctx)) world)
  · rw [cutRun] at cached ⊢
    simp only [key,rootAt,Option.bind_some,cached,Option.map_some]
    rfl

theorem initialized {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalKeySwitchEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ∃ receipt : NativeGoldNttRelationOpenings.Receipt Memory, receipt ∈ child.completion.receipts ∧ receipt.call.index = 0 ∧
        receipt.call.source = child.call.coefficients ∧ receipt.call.source.root = work.terminal.source.root ∧
        (¬NativeGoldBatchSourceRisk.Framed
          (receipt.call.context (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.tables
            (ConstructedGoldClassicalKeySwitchEntry.nativeContext ctx prior).front.fieldFuel receipt.before) ∨
          ∀ (prepared : NativeGoldPcsWorkers.Prepared) (view : ConstructedGoldClassicalExtractionSource.View dummy ctx memory world prior reached work prepared)
            (radius : ℕ), table dummy ctx (run (ConstructedGoldClassicalExtractionCut.program ctx memory) world).run radius = some (view.table radius)) := by
  obtain ⟨digest,hashed,keyAt⟩ := initialized_key ctx memory world prior reached work progress computed
  obtain ⟨child,childMember,childIndex,_,receipt,member,index,source,_,root,_,early⟩ :=
    ConstructedGoldClassicalExtractionEarlySource.initialized dummy ctx memory world prior reached work progress computed
  refine ⟨child,childMember,childIndex,receipt,member,index,source,root,?_⟩
  rcases early with framing | frozen
  · exact Or.inl framing
  · right
    obtain ⟨sourceContext,sourceLog,sourceHash,_,selected,_,views⟩ := frozen
    have sameContext : sourceContext = digest := Option.some.inj (sourceHash.symm.trans hashed)
    have cutRun := ConstructedGoldClassicalExtractionCut.initialized ctx memory world prior reached _ computed
    intro prepared view radius
    unfold table
    rw [keyAt]
    simp only [Option.map_some]
    rw [cutRun,←sameContext,selected]
    exact congrArg some ((views prepared view).2.2 radius).symm

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionPrefixSource
