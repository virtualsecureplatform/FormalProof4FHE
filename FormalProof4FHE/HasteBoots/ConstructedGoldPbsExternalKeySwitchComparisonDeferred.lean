module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonPreparation
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeferredCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupHelpersCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources)
open ConstructedGoldPbsExternalRadixCost (deferredParent deferred_batch_budget)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem registry_role {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle)
    (roles : Sources bundle ctx.input) (reached : NativeGoldRadixProgram.Reached M)
    (built : NativeGoldRadixConstruction.assemble ctx.input reached.bound ctx.proof.borrowRoots = some reached.assembly) :
    ∀ s ∈ reached.assembly.registry.val, s.parameters = parameters bundle .finalInput := by
  have assembly := NativeGoldRadixConstruction.assemble_spec _ _ _ _ built
  intro s member
  rw [assembly.2.2.2.1,assembly.2.1] at member
  rcases List.mem_append.mp member with digit | borrow
  · exact roles.digit _ digit
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
    exact roles.borrow

theorem source_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle) (roles : Sources bundle ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (prepared : NativeGoldLookupVerification.Prepared M) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let log := (run (NativeGoldLookupVerification.sourceProgram l prepared) w).run.2
    log.length ≤ 27 ∧ observationWork log ≤ 13851 := by
  intro l log
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have rolesAt := registry_role ctx bundle roles reached origin.2.1
  have count := (ConstructedGoldPbsExternalKeySwitchComparisonPreparation.prepare_cost bundle ctx roles single batch mem w reached out ran).2.1
  have cost := ConstructedGoldPbsExternalRadixCost.source_loop_cost l.registry l.requests prepared.query l.proof.sources
    (List.finRange _) ⟨NativeGoldLookupVerification.initial prepared,[]⟩ w (by
      intro s member
      rw [rolesAt _ member]; exact ConstructedGoldPbsSetupInputLengths.context_bytes bundle _)
  dsimp only at cost
  rw [List.length_finRange] at cost
  change l.registry.val.length = 27 at count
  exact ⟨cost.1.trans count.le,cost.2.trans (Nat.mul_le_mul_left 513 count.le)⟩

/-- Price the distinct batches selected by the final source registry after
the actual helper handoff, including a seal failure or a failed opening. -/
theorem deferred_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle) (roles : Sources bundle ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (quota : (parameters bundle .finalInput).queries.val = 544) (quiet : ∀ p ws m v, (run (batch p ws m) v).run.2 = [])
    (prepared : NativeGoldLookupVerification.Prepared M) (progress : NativeSharedSourceClaims.Progress)
    (result : NativeDeferredBatchVerification.Outcome M) (phase : out.phase = .batches prepared progress result) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let bytes := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := prepared.helpers.lastAccepted.input.length+bytes+1692974
    let log := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
      batch prepared.helpers.memory) w).run.2
    (deferredParent result).input.length ≤ limit ∧ (¬Slow log w →
      log.length ≤ 5*bytes+378 ∧ observationWork log ≤ 265788*(limit+25291)+5*bytes) := by
  intro l bytes limit log
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have executed := (congrArg NativeGoldLookupVerification.Outcome.phase origin.2.2.2.2.2).trans phase
  have pipe := NativeGoldLookupVerification.program_batches_origin l single batch reached.linear.memory w prepared progress result executed
  have unique := SourceClaimGroupCardinality.prepared_keys_nodup l single reached.linear.memory w prepared progress pipe.1 pipe.2.1
  have singleton := SourceClaimGroupCardinality.group_le_one progress.state unique
  have role := registry_role ctx bundle roles reached origin.2.1
  have registry : l.registry.val.length ≤ 27 := (ConstructedGoldPbsExternalKeySwitchComparisonPreparation.prepare_cost bundle ctx roles single batch mem w reached out ran).2.1.le
  obtain ⟨geom,registered⟩ := NativeGoldLookupVerification.prepared_metadata l single reached.linear.memory w prepared pipe.1
  have start := (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ registered).1
  have paired := NativeSourceRegistry.initialized_sources _ _ _ _ _ start
  have registryEq := NativeGoldLookupVerification.source_registry l prepared w
  rw [pipe.2.1] at registryEq
  change progress.state.sources = prepared.metadata.sources at registryEq
  have n : progress.state.sources.val.length ≤ 27 := by rw [registryEq,←paired.length_eq]; exact registry
  have growth := NativeFinalReconstructionBudget.gold_lookup_source_claim_parent_growth l.registry l.requests prepared.query
    l.proof.sources (NativeGoldLookupVerification.initial prepared) progress w (by
      intro s member
      rw [role s member]
      exact ⟨ClassicalGoldParameterBounds.stage_width _ _,(ClassicalGoldRoleBundle.stage_geometry bundle .finalInput).1 ▸ (by decide : 9 < 64)⟩) pipe.2.1
  change progress.state.parent.input.length ≤ prepared.helpers.lastAccepted.input.length+l.registry.val.length*32768 at growth
  have price := deferred_batch_budget (NativeGoldLookupVerification.batchContext l progress) bundle .finalInput 27
    ((ClassicalGoldRoleBundle.stage_geometry bundle .finalInput).1 ▸ (by decide : 9 ≤ 19)) batch quiet prepared.helpers.memory w
    quota role singleton n
  let cap := progress.state.parent.input.length+bytes+808238
  change (deferredParent _).input.length ≤ cap ∧ (¬Slow log w → log.length ≤ 5*bytes+378 ∧ observationWork log ≤
    265788*(cap+25291)+5*bytes) at price
  have limitEq : cap ≤ limit := by dsimp only [cap,limit]; omega
  rw [pipe.2.2.1] at price
  exact ⟨price.1.trans limitEq,fun safe => ⟨(price.2 safe).1, (price.2 safe).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 265788 (Nat.add_le_add_right limitEq 25291)) _)⟩⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred
