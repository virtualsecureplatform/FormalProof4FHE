module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupHelpersCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeDeferredBatchVerification (Call Context Progress Result Trace)
open NativeDeferredOpeningBatch (groupClaims)
open NativeGoldBatchOpening (Opening)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalOpeningVolume (ntt_batch_cost ntt_batch_growth)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private def batchBytes (os : List Opening) := (os.flatMap NativeGoldBatchOpening.codec.encode).length

private theorem stopped_volume {v k x : ℕ} (n y : ℕ) (h : v ≤ k+5*x) :
    v ≤ n*k+k+5*(x+y) := by omega

private theorem deferred_trace {M : Type} (ctx : Context) (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage)
    (arity : (parameters bundle stage).numVariables.val ≤ 19)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (quota : (parameters bundle stage).queries.val = 544)
    (roles : ∀ s ∈ ctx.registry.val, s.parameters = parameters bundle stage)
    (singleton : ∀ group, (groupClaims ctx.state group).length ≤ 1) (w : World)
    {gs os} {before : Progress M} {result : Result M} {log}
    (trace : Trace ctx.tables ctx.registry ctx.state ctx.fieldFuel choose ctx.workerFuel w gs os before result log)
    (limit : ℕ) (room : before.parent.input.length + batchBytes os + 29930*gs.length ≤ limit) :
    result.progress.parent.input.length ≤ limit ∧ (¬Slow log w →
      log.length ≤ 5*batchBytes os+14*gs.length ∧ observationWork log ≤ gs.length*(9844*(limit+25291))+5*batchBytes os) := by
  have geometry (g o) (c : Call) (computed : NativeDeferredBatchVerification.call ctx.registry ctx.state g o = some c) :
      c.oracle.parameters = parameters bundle stage ∧ c.oracle.parameters.width.val ≤ 4 ∧
      c.oracle.parameters.numVariables.val ≤ 19 ∧ c.queries.val.length ≤ 4 ∧ c.opening = o := by
    have spec := NativeDeferredBatchVerification.call_spec _ _ _ _ _ computed
    have role := roles c.oracle (List.mem_of_getElem? spec.2.2.1)
    have n : c.queries.val.length ≤ 1 := by
      rw [spec.2.2.2.1]
      simpa only [NativeDeferredOpeningBatch.groupQueries,List.length_map] using singleton g
    exact ⟨role,role ▸ ClassicalGoldParameterBounds.stage_width _ _,role ▸ arity,
      n.trans (by decide),spec.2.2.2.2.2⟩
  have head (g o) (c : Call) (old : Progress M) (out : NativeGoldBatchPcsProgram.Outcome M) (ls : List NativeTranscript.Observation)
      (atCall : NativeDeferredBatchVerification.call ctx.registry ctx.state g o = some c)
      (ran : (run (NativeGoldBatchPcsProgram.program (c.context ctx.tables ctx.fieldFuel old.parent) choose ctx.workerFuel old.memory) w).run = (out,ls))
      (space : old.parent.input.length ≤ limit) (safe : ¬Slow ls w) :
      ls.length ≤ 5*(NativeGoldBatchOpening.codec.encode o).length+14 ∧
        observationWork ls ≤ 9844*(limit+25291)+5*(NativeGoldBatchOpening.codec.encode o).length := by
    obtain ⟨role,width,arity,count,same⟩ := geometry g o c atCall
    have price := ntt_batch_cost bundle stage (c.context ctx.tables ctx.fieldFuel old.parent) role width arity count
      choose quiet ctx.workerFuel old.memory w
    dsimp only at price
    rw [ran] at price
    obtain ⟨h,v⟩ := price safe
    change ls.length ≤ 5*(NativeGoldBatchOpening.codec.encode c.opening).length+14 at h
    change observationWork ls ≤ 9844*(old.parent.input.length+25291)+5*(NativeGoldBatchOpening.codec.encode c.opening).length at v
    rw [same] at h v
    exact ⟨h,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 (Nat.add_le_add_right space 25291)) _)⟩
  induction trace with
  | done before => exact ⟨by change before.parent.input.length ≤ limit; omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | packets gs os before mismatch => exact ⟨by change before.parent.input.length ≤ limit; omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | index g gs o os before missing => exact ⟨by change before.parent.input.length ≤ limit; omega,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | stopped g gs o os before c out ls computed ran failed =>
    refine ⟨by change before.parent.input.length ≤ limit; omega,?_⟩
    intro safe
    obtain ⟨h,v⟩ := head g o c before out ls computed ran (by omega) safe
    simp only [batchBytes,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul gs.length]
    exact ⟨by omega,stopped_volume _ _ v⟩
  | passed g gs o os before after c out ls result later computed ran advanced tail ih =>
    obtain ⟨role,width,arity,count,same⟩ := geometry g o c computed
    obtain ⟨work,completion,parent,atWork,accepted,moved⟩ := NativeDeferredBatchVerification.advance_spec _ _ _ _ advanced
    have growth := ntt_batch_growth (c.context ctx.tables ctx.fieldFuel before.parent) width arity count choose ctx.workerFuel
      before.memory w work completion ((congrArg Prod.fst ran).trans atWork) parent accepted
    change parent.input.length ≤ before.parent.input.length+(NativeGoldBatchOpening.codec.encode c.opening).length+
      8*c.oracle.parameters.queries.val+25578 at growth
    rw [role,quota,same] at growth
    have space : before.parent.input.length ≤ limit := by omega
    simp only [batchBytes,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at room
    have rest := ih (by rw [moved]; dsimp only [batchBytes]; omega)
    refine ⟨rest.1,?_⟩
    intro safe
    obtain ⟨h,v⟩ := head g o c before out ls computed ran space (safe_of_subset safe (List.subset_append_left ..))
    obtain ⟨hh,vv⟩ := rest.2 (safe_of_subset safe (List.subset_append_right ..))
    simp only [batchBytes] at hh vv
    simp only [batchBytes,List.flatMap_cons,List.length_append,join,List.length_cons,Nat.succ_mul gs.length]
    exact ⟨by omega,by omega⟩

/-- The retained parent from the last attempted batch, including the unchanged state on a seal failure. -/
def deferredParent {M : Type} : NativeDeferredBatchVerification.Outcome M → NativeTranscript.Transcript
  | .sealRejected state _ => state.parent
  | .verification result => result.progress.parent

/-- Ordered source batches charge each submitted opening once, including a stop partway through the list. -/
theorem deferred_batch_budget {M : Type} (ctx : Context) (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (maximum : ℕ)
    (arity : (parameters bundle stage).numVariables.val ≤ 19) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = []) (mem : M) (w : World)
    (quota : (parameters bundle stage).queries.val = 544)
    (roles : ∀ s ∈ ctx.registry.val, s.parameters = parameters bundle stage)
    (singleton : ∀ group, (groupClaims ctx.state group).length ≤ 1) (count : ctx.state.sources.val.length ≤ maximum) :
    let bytes := (ctx.proof.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := ctx.state.parent.input.length+bytes+(128+29930*maximum)
    let r := (run (NativeDeferredBatchVerification.program ctx choose mem) w).run
    (deferredParent r.1).input.length ≤ limit ∧ (¬Slow r.2 w →
      r.2.length ≤ 5*bytes+14*maximum ∧ observationWork r.2 ≤ (maximum*9844)*(limit+25291)+5*bytes) := by
  intro bytes limit r
  let groups := NativeDeferredOpeningBatch.usedGroups ctx.state
  let sealed := NativeDeferredOpeningBatch.sealBatch ctx.state ctx.proof.val.length
  have ng : groups.length ≤ maximum := by
    have filtered := List.length_filter_le (fun group => !(groupClaims ctx.state group).isEmpty)
      (List.finRange (NativeSourceRegistry.groupCount ctx.state.sources))
    rw [List.length_finRange] at filtered
    exact filtered.trans ((NativeDeferredOpeningBatch.groupCount_le _).trans count)
  have size : sealed.1.parent.input.length ≤ ctx.state.parent.input.length+128 :=
    NativeFinalReconstructionBudget.gold_deferred_seal_parent_growth _ _
  dsimp only [r,NativeDeferredBatchVerification.program]
  change (deferredParent (run (match sealed.2 with
    | .error reason => .pure (.sealRejected sealed.1 reason)
    | .ok () => OracleProgram.bind (NativeDeferredBatchVerification.loop ctx.tables ctx.registry ctx.state ctx.fieldFuel choose ctx.workerFuel
        groups ctx.proof.val ⟨sealed.1.parent,mem,[]⟩) (fun result => .pure (.verification result))) w).run.1).input.length ≤ limit ∧ _
  cases se : sealed.2 with
  | error reason =>
    simp only [run,CanonicalTranscriptSampler.run_pure,deferredParent]
    refine ⟨?_,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
    dsimp only [limit]; omega
  | ok value =>
    cases value
    let loop := (run (NativeDeferredBatchVerification.loop ctx.tables ctx.registry ctx.state ctx.fieldFuel choose ctx.workerFuel
      groups ctx.proof.val ⟨sealed.1.parent,mem,[]⟩) w).run
    have tr := NativeDeferredBatchVerification.loop_trace ctx.tables ctx.registry ctx.state ctx.fieldFuel choose ctx.workerFuel
      groups ctx.proof.val ⟨sealed.1.parent,mem,[]⟩ w
    have price := deferred_trace ctx bundle stage arity choose quiet quota roles singleton w tr limit (by
      dsimp only [limit,batchBytes,bytes]; omega)
    change loop.1.progress.parent.input.length ≤ limit ∧ (¬Slow loop.2 w →
      loop.2.length ≤ 5*bytes+14*groups.length ∧ observationWork loop.2 ≤ groups.length*(9844*(limit+25291))+5*bytes) at price
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil,deferredParent]
    refine ⟨price.1,?_⟩
    change ¬Slow loop.2 w → _
    intro safe
    obtain ⟨h,v⟩ := price.2 safe
    have scale := Nat.mul_le_mul_right (9844*(limit+25291)) ng
    change loop.2.length ≤ _ ∧ observationWork loop.2 ≤ _
    exact ⟨by omega,v.trans ((Nat.add_le_add_right scale _).trans_eq (by ring))⟩

theorem deferred_batch_cost {M : Type} (ctx : Context) (bundle : Bundle) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = []) (mem : M) (w : World)
    (quota : (parameters bundle .coefficients).queries.val = 544)
    (roles : ∀ s ∈ ctx.registry.val, s.parameters = parameters bundle .coefficients)
    (singleton : ∀ group, (groupClaims ctx.state group).length ≤ 1) (count : ctx.state.sources.val.length ≤ 17) :
    let bytes := (ctx.proof.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := ctx.state.parent.input.length+bytes+508938
    let r := (run (NativeDeferredBatchVerification.program ctx choose mem) w).run
    (deferredParent r.1).input.length ≤ limit ∧ (¬Slow r.2 w →
      r.2.length ≤ 5*bytes+238 ∧ observationWork r.2 ≤ 167348*(limit+25291)+5*bytes) :=
  deferred_batch_budget ctx bundle .coefficients 17 (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1.le
    choose quiet mem w quota roles singleton count

/-- Actual comparison source collection supplies the batch owners, singleton claim groups and their transcript. -/
theorem comparison_deferred_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle) (roles : Sources bundle ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (quota : (parameters bundle .coefficients).queries.val = 544) (quiet : ∀ p ws m v, (run (batch p ws m) v).run.2 = [])
    (prepared : NativeGoldLookupVerification.Prepared M) (progress : NativeSharedSourceClaims.Progress)
    (result : NativeDeferredBatchVerification.Outcome M) (phase : out.phase = .batches prepared progress result) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let bytes := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := prepared.helpers.lastAccepted.input.length+bytes+1065994
    let log := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
      batch prepared.helpers.memory) w).run.2
    (deferredParent result).input.length ≤ limit ∧ (¬Slow log w →
      log.length ≤ 5*bytes+238 ∧ observationWork log ≤ 167348*(limit+25291)+5*bytes) := by
  intro l bytes limit log
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have executed := (congrArg NativeGoldLookupVerification.Outcome.phase origin.2.2.2.2.2).trans phase
  have pipe := NativeGoldLookupVerification.program_batches_origin l single batch reached.linear.memory w prepared progress result executed
  have unique := SourceClaimGroupCardinality.prepared_keys_nodup l single reached.linear.memory w prepared progress pipe.1 pipe.2.1
  have singleton := SourceClaimGroupCardinality.group_le_one progress.state unique
  have assembly := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  have role (s) (member : s ∈ l.registry.val) : s.parameters = parameters bundle .coefficients := by
    change s ∈ reached.assembly.registry.val at member
    rw [assembly.2.2.2.1,assembly.2.1] at member
    rcases List.mem_append.mp member with digit | borrow
    · exact roles.digit _ digit
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp borrow
      exact roles.borrow
  have registry : l.registry.val.length ≤ 17 := (comparison_counts ctx bundle roles single batch mem w reached out ran).2
  obtain ⟨geom,registered⟩ := NativeGoldLookupVerification.prepared_metadata l single reached.linear.memory w prepared pipe.1
  have start := (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ registered).1
  have paired := NativeSourceRegistry.initialized_sources _ _ _ _ _ start
  have registryEq := NativeGoldLookupVerification.source_registry l prepared w
  rw [pipe.2.1] at registryEq
  change progress.state.sources = prepared.metadata.sources at registryEq
  have n : progress.state.sources.val.length ≤ 17 := by rw [registryEq,←paired.length_eq]; exact registry
  have growth := NativeFinalReconstructionBudget.gold_lookup_source_claim_parent_growth l.registry l.requests prepared.query
    l.proof.sources (NativeGoldLookupVerification.initial prepared) progress w (by
      intro s member
      rw [role s member]
      exact ⟨ClassicalGoldParameterBounds.stage_width _ _,(ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).1 ▸ (by decide : 19 < 64)⟩) pipe.2.1
  change progress.state.parent.input.length ≤ prepared.helpers.lastAccepted.input.length+l.registry.val.length*32768 at growth
  have price := deferred_batch_cost (NativeGoldLookupVerification.batchContext l progress) bundle batch quiet prepared.helpers.memory w
    quota role singleton n
  let cap := progress.state.parent.input.length+bytes+508938
  change (deferredParent _).input.length ≤ cap ∧ (¬Slow log w → log.length ≤ 5*bytes+238 ∧ observationWork log ≤
    167348*(cap+25291)+5*bytes) at price
  have limitEq : cap ≤ limit := by dsimp only [cap,limit]; omega
  rw [pipe.2.2.1] at price
  exact ⟨price.1.trans limitEq,fun safe => ⟨(price.2 safe).1, (price.2 safe).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 167348 (Nat.add_le_add_right limitEq 25291)) _)⟩⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
