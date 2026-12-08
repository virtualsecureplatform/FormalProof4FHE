module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDeferredCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

abbrev registeredRun {B : Type} (l : NativeGoldHelperVerification.Context B) (w : World) :=
  (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests
    l.proof l.lookupFuel l.equalityFuel l.scalarFuel) w).run

/-- Lift a bound for a scheduled helper loop to the original registered protocol,
including all executions on which there is no valid helper handoff. -/
theorem registered_helper_budget {M B : Type} (l : NativeGoldHelperVerification.Context B)
    (single : NativeGoldPcsProgram.Scheduler M) (memory : M) (w : World) (limit nh vh : ℕ) :
    let core := registeredRun l w
    let h := (run (NativeRegisteredLookup.helpers l single memory) w).run
    (∀ body plan, core.1.1 = some (.bound body) →
      NativeSharedLookupHelpers.handoff l.helper.width l.proof (some (.bound body)) = some plan →
      let loop := (run (NativeGoldHelperVerification.loop l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
        ⟨body.parent,memory,[]⟩) w).run
      loop.1.progress.lastAccepted.input.length ≤ limit ∧ (¬Slow loop.2 w → loop.2.length ≤ nh ∧ observationWork loop.2 ≤ vh)) →
    (∀ p, NativeGoldLookupVerification.prepare h.1 = some p → p.helpers.lastAccepted.input.length ≤ limit) ∧
      (¬Slow h.2 w → h.2.length ≤ core.2.length+nh ∧ observationWork h.2 ≤ observationWork core.2+vh) := by
  intro core h cost
  by_cases go : ∃ body plan, core.1.1 = some (.bound body) ∧
      NativeSharedLookupHelpers.handoff l.helper.width l.proof core.1.1 = some plan
  · obtain ⟨body,plan,closed,built⟩ := go
    let loop := (run (NativeGoldHelperVerification.loop l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
      ⟨body.parent,memory,[]⟩) w).run
    have handed := built
    rw [closed] at handed
    have price := cost body plan closed handed
    change loop.1.progress.lastAccepted.input.length ≤ limit ∧ (¬Slow loop.2 w →
      loop.2.length ≤ nh ∧ observationWork loop.2 ≤ vh) at price
    have eq : h = ((.helpers body plan loop.1,core.1.2),core.2++loop.2) := by
      dsimp only [h,NativeRegisteredLookup.helpers]
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
      dsimp only [core,registeredRun] at closed
      rw [closed,handed]
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      rfl
    rw [eq]
    constructor
    · intro p hp
      have value := congrArg Prod.fst (NativeGoldLookupVerification.prepare_spec _ p hp).1
      change NativeGoldHelperVerification.Outcome.helpers body plan loop.1 = .helpers p.body p.plan (.done p.helpers) at value
      have done := (NativeGoldHelperVerification.Outcome.helpers.inj value).2.2
      have size := price.1
      rw [done] at size
      exact size
    · intro safe
      obtain ⟨n,v⟩ := price.2 (safe_of_subset safe (List.subset_append_right ..))
      rw [List.length_append,join]
      exact ⟨by omega,by omega⟩
  · let packet := (core.1.1,NativeSharedLookupHelpers.handoff l.helper.width l.proof core.1.1)
    have eq : h = ((.prior packet,core.1.2),core.2) := by
      simp only [h,NativeRegisteredLookup.helpers,OracleProgram.run_bind,ObservationReplay.run_bind]
      change ( _,core.2 ++ _) = _
      cases hb : core.1.1 with
      | none => simp only [packet,hb,NativeSharedLookupHelpers.handoff,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; rfl
      | some body =>
        cases body with
        | suspended m => simp only [packet,hb,NativeSharedLookupHelpers.handoff,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; rfl
        | rejected err m => simp only [packet,hb,NativeSharedLookupHelpers.handoff,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; rfl
        | bound body =>
          cases hp : NativeSharedLookupHelpers.handoff l.helper.width l.proof (some (.bound body)) with
          | none => simp only [packet,hb,hp,run,CanonicalTranscriptSampler.run_pure,List.append_nil]; rfl
          | some plan => exact (go ⟨body,plan,hb,hb ▸ hp⟩).elim
    rw [eq]
    dsimp only
    exact ⟨fun p hp => by contradiction,fun _ => ⟨by omega,by omega⟩⟩

private theorem helpers_after_body {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle)
    (roles : Sources bundle ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (quota : (parameters bundle .helper).queries.val = 544) (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = []) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let core := registeredRun l w
    let h := (run (NativeRegisteredLookup.helpers l single reached.linear.memory) w).run
    let bytes := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let limit := l.parent.input.length+bytes+228573
    (∀ p, NativeGoldLookupVerification.prepare h.1 = some p → p.helpers.lastAccepted.input.length ≤ limit) ∧
      (¬Slow h.2 w → h.2.length ≤ core.2.length+5*bytes+112 ∧
        observationWork h.2 ≤ observationWork core.2+78752*limit+5*bytes) := by
  intro l core h bytes limit
  have charged := registered_helper_budget l single reached.linear.memory w limit (5*bytes+112) (78752*limit+5*bytes)
    (fun body plan closed handed => (comparison_helper_loop_cost ctx bundle roles bits one single batch mem w reached out ran quiet quota
      l.lookupFuel l.equalityFuel l.scalarFuel body plan closed handed).2)
  change (∀ p, NativeGoldLookupVerification.prepare h.1 = some p → p.helpers.lastAccepted.input.length ≤ limit) ∧
    (¬Slow h.2 w → h.2.length ≤ core.2.length+(5*bytes+112) ∧ observationWork h.2 ≤ observationWork core.2+(78752*limit+5*bytes)) at charged
  simpa only [Nat.add_assoc] using charged

/-- Compose source claims and deferred batches on the phases actually returned
by the lookup continuation. An unprepared or stopped source cannot run any batch. -/
theorem lookup_continuation_budget {M : Type}
    (l : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (batch : NativeGoldBatchPcsProgram.Scheduler M) (helpers : NativeGoldHelperVerification.Outcome M × Option NativeSourceRegistry.Initialized)
    (w : World) (sn sv bn bv : ℕ) :
    let tail := (run (NativeGoldLookupVerification.continuation l batch helpers) w).run
    (∀ p : NativeGoldLookupVerification.Prepared M, let src := (run (NativeGoldLookupVerification.sourceProgram l p) w).run
      src.2.length ≤ sn ∧ observationWork src.2 ≤ sv) →
    (∀ p progress r, tail.1.phase = .batches p progress r →
      let log := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
        batch p.helpers.memory) w).run.2
      ¬Slow log w → log.length ≤ bn ∧ observationWork log ≤ bv) →
    ¬Slow tail.2 w → tail.2.length ≤ sn+bn ∧ observationWork tail.2 ≤ sv+bv := by
  intro tail source_cost batch_cost tailSafe
  cases made : NativeGoldLookupVerification.prepare helpers with
  | none =>
    have empty : tail.2 = [] := by simp only [tail,NativeGoldLookupVerification.continuation,made,run,CanonicalTranscriptSampler.run_pure]
    rw [empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some p =>
    let src := (run (NativeGoldLookupVerification.sourceProgram l p) w).run
    have charge := source_cost p
    change src.2.length ≤ sn ∧ observationWork src.2 ≤ sv at charge
    cases source : src.1 with
    | stopped progress reason =>
      have eq : tail.2 = src.2 := by
        dsimp only [src] at source
        simp only [tail,NativeGoldLookupVerification.continuation,made,OracleProgram.run_bind,ObservationReplay.run_bind,
          source,NativeGoldLookupVerification.continueSources,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        rfl
      rw [eq]; exact ⟨by omega,by omega⟩
    | done progress =>
      let last := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
        batch p.helpers.memory) w).run
      have facts : tail.1.phase = .batches p progress last.1 ∧ tail.2 = src.2++last.2 := by
        dsimp only [src] at source
        simp only [tail,NativeGoldLookupVerification.continuation,made,OracleProgram.run_bind,ObservationReplay.run_bind,
          source,NativeGoldLookupVerification.continueSources,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        exact ⟨rfl,rfl⟩
      rw [facts.2] at tailSafe ⊢
      have cost := (batch_cost p progress last.1 facts.1) (safe_of_subset tailSafe (List.subset_append_right ..))
      change last.2.length ≤ bn ∧ observationWork last.2 ≤ bv at cost
      rw [List.length_append,join]
      exact ⟨by omega,by omega⟩

/-- The full comparison runs in the linear verifier's returned memory. The charge above its
registered protocol depends only on the parent length and the two disjoint opening lists. -/
theorem comparison_lookup_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle)
    (roles : Sources bundle ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (qs : (parameters bundle .coefficients).queries.val = 544) (qh : (parameters bundle .helper).queries.val = 544)
    (quietSingle : ∀ p ws m v, (run (single p ws m) v).run.2 = [])
    (quietBatch : ∀ p ws m v, (run (batch p ws m) v).run.2 = []) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let core := (registeredRun l w).2
    let h := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let s := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := l.parent.input.length+h+s+1294567
    let total := (run (NativeGoldLookupVerification.program l single batch reached.linear.memory) w).run
    (∀ p progress r, out.phase = .batches p progress r → (deferredParent r).input.length ≤ limit) ∧
      (¬Slow total.2 w → total.2.length ≤ core.length+5*(h+s)+367 ∧
        observationWork total.2 ≤ observationWork core+246100*(limit+25291)+5*(h+s)+8721) := by
  intro l core h s limit total
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have full : total.1 = out := origin.2.2.2.2.2
  let helpers := (run (NativeRegisteredLookup.helpers l single reached.linear.memory) w).run
  let tail := (run (NativeGoldLookupVerification.continuation l batch helpers.1) w).run
  have splitLog : total.2 = helpers.2++tail.2 := by simp only [total,NativeGoldLookupVerification.program,OracleProgram.run_bind,ObservationReplay.run_bind]; rfl
  have tailOut : tail.1 = out := by
    simpa only [total,NativeGoldLookupVerification.program,OracleProgram.run_bind,ObservationReplay.run_bind,tail,helpers] using full
  have hp := helpers_after_body ctx bundle roles bits one single batch mem w reached out ran qh quietSingle
  let hl := l.parent.input.length+h+228573
  change (∀ p, NativeGoldLookupVerification.prepare helpers.1 = some p → p.helpers.lastAccepted.input.length ≤ hl) ∧
    (¬Slow helpers.2 w → helpers.2.length ≤ core.length+5*h+112 ∧ observationWork helpers.2 ≤ observationWork core+78752*hl+5*h) at hp
  have batches (p progress r) (phase : out.phase = .batches p progress r) :
      (deferredParent r).input.length ≤ limit ∧
      let log := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
        batch p.helpers.memory) w).run.2
      ¬Slow log w → log.length ≤ 5*s+238 ∧ observationWork log ≤ 167348*(limit+25291)+5*s := by
    have pipe := NativeGoldLookupVerification.program_batches_origin l single batch reached.linear.memory w p progress r
      ((congrArg NativeGoldLookupVerification.Outcome.phase full).trans phase)
    have parent := hp.1 p pipe.1
    have cost := comparison_deferred_cost ctx bundle roles single batch mem w reached out ran qs quietBatch p progress r phase
    let cap := p.helpers.lastAccepted.input.length+s+1065994
    have le : cap ≤ limit := by dsimp only [cap,limit,hl] at *; omega
    change (deferredParent r).input.length ≤ cap ∧ _ at cost
    refine ⟨cost.1.trans le,?_⟩
    intro log safe
    obtain ⟨n,v⟩ := cost.2 safe
    exact ⟨n,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 167348 (Nat.add_le_add_right le 25291)) _)⟩
  refine ⟨fun p progress r phase => (batches p progress r phase).1,?_⟩
  rw [splitLog]
  intro safe
  have left := hp.2 (safe_of_subset safe (List.subset_append_left ..))
  have tailSafe := safe_of_subset safe (List.subset_append_right ..)
  have suffix : tail.2.length ≤ 5*s+255 ∧ observationWork tail.2 ≤ 167348*(limit+25291)+5*s+8721 := by
    have cost := lookup_continuation_budget l batch helpers.1 w 17 8721 (5*s+238) (167348*(limit+25291)+5*s)
      (comparison_source_claims_cost ctx bundle roles single batch mem w reached out ran)
      (fun p progress r phase => (batches p progress r (tailOut ▸ phase)).2) tailSafe
    change tail.2.length ≤ _ ∧ observationWork tail.2 ≤ _ at cost
    exact ⟨by omega,by omega⟩
  have hlLe : hl ≤ limit+25291 := by dsimp only [hl,limit]; omega
  have mul := Nat.mul_le_mul_left 78752 hlLe
  rw [List.length_append,join]
  exact ⟨by omega,by omega⟩

open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (prepare)
open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec)

/-- The linear proof and both opening lists occupy disjoint fields of the selected radix half. -/
theorem prepared_radix_opening_bytes {M : Type} (ctx : Context M) (p : Packet Unit) (half : ℕ) (call : NativeGoldPbsRadixLoop.Call)
    (payload : ctx.ntt.proof = p.proof) (selected : prepare (loopInput ctx) half = some call) :
    linearProofBytes call.proof + (call.proof.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length +
      (call.proof.comparisons.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length ≤ (requestCodec.encode p).length := by
  obtain ⟨_,_,_,_,proof,_,_,_,found,_,rfl⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  change ctx.ntt.proof.payload.decomposition.val[half]? = some proof at found
  rw [payload] at found
  have member := ConstructedGoldPbsExternalZeroGrowth.member_bytes radixCodec.encode _ proof (List.mem_of_getElem? found)
  have child : linearProofBytes proof + (proof.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length +
      (proof.comparisons.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length ≤
      (radixCodec.encode proof).length := by
    simp only [linearProofBytes,radixCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,
      SharedProofByteCodec.encode,NativePrefixCodec.vector,List.length_append]
    omega
  apply (child.trans member).trans
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega


/-- A body execution has a direct short allowance, or it already closed with smaller limits. -/
def shortComparison {B : Type} (l : NativeGoldHelperVerification.Context B) (w : World) : Prop :=
  (l.lookupFuel ≤ 1024 ∧ l.equalityFuel ≤ 8192 ∧ l.scalarFuel ≤ 512) ∨
  ∃ f g t, f ≤ 1024 ∧ g ≤ 8192 ∧ t ≤ 512 ∧ f ≤ l.lookupFuel ∧ g ≤ l.equalityFuel ∧ t ≤ l.scalarFuel ∧
    ∃ body, (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g t) w).run.1.1 = some (.bound body)

def bodyAllowance {B : Type} (l : NativeGoldHelperVerification.Context B) (b : ℕ) (w : World) : Prop :=
  let log := (registeredRun l w).2
  log.length ≤ b/2 ∧ observationWork log ≤ 1710000*(1+b)

/-- All outcomes of the first comparison, including malformed packets, source-claim failures and
stops in either opening loop, under the modeled sampling allowances. -/
theorem first_complete_comparison_cost {M : Type} (ctx : ConstructedGoldClassicalRadixEntry.Context M) (roots : Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M) (call : NativeGoldPbsRadixLoop.Call)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (selected : prepare (loopInput ctx) 0 = some call)
    (profile : (ClassicalGoldRoleBundle.parameters ctx.ntt.bundle .coefficients).queries.val = 544)
    (helperProfile : (ClassicalGoldRoleBundle.parameters ctx.ntt.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.ntt.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.ntt.batch p ws m) v).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program (call.context (loopInput ctx).runtime ntt.parent)
      ctx.ntt.single ctx.ntt.batch ntt.memory) w).run.1 = .lookup reached out) :
    let b := (requestCodec.encode p).length
    let l := NativeGoldRadixProgram.lookupContext (call.context (loopInput ctx).runtime ntt.parent) reached
    let openings := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length +
      (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let log := (run (NativeGoldLookupVerification.program l ctx.ntt.single ctx.ntt.batch reached.linear.memory) w).run.2
    (∀ prepared progress r, out.phase = .batches prepared progress r → (deferredParent r).input.length ≤ 5*b+2989966) ∧
      ((shortComparison l w ∨ bodyAllowance l b w) → ¬Slow log w → log.length ≤ b/2+5*openings+367 ∧ observationWork log ≤ 8400000*(1+b)) := by
  intro b l openings log
  let child := call.context (loopInput ctx).runtime ntt.parent
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum ctx.ntt p mem w prior shape ntt payload entered
  change 139264 ≤ b at minimum
  have start := (first_radix_handoff ctx roots p mem w prior shape ntt call setup id statement payload entered selected
    profile single batch safeNtt).2 reached out ran
  change l.parent.input.length ≤ 4*b+1695399 at start
  have fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 :=
    congrArg NativeGoldPbsSetupWire.Setup.config setup
  have roles := prepared_sources ctx 0 call fixed selected
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,NativeGoldPbsRadixLoop.Call.context]; rw [callEq]; simp only [fixed]; exact ⟨rfl,rfl⟩
  let h := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
  let s := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
  have disjoint : linearProofBytes call.proof+h+s ≤ b := prepared_radix_opening_bytes ctx p 0 call payload selected
  have paid : h+s ≤ b := by omega
  let limit := l.parent.input.length+h+s+1294567
  have whole := comparison_lookup_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch ntt.memory
    w reached out ran profile helperProfile single batch
  change (∀ prepared progress r, out.phase = .batches prepared progress r → (deferredParent r).input.length ≤ limit) ∧
    (¬Slow log w → log.length ≤ (registeredRun l w).2.length+5*(h+s)+367 ∧
      observationWork log ≤ observationWork (registeredRun l w).2+246100*(limit+25291)+5*(h+s)+8721) at whole
  have bound : limit ≤ 5*b+2989966 := by dsimp only [limit]; omega
  refine ⟨fun prep progress r phase => (whole.1 prep progress r phase).trans bound,?_⟩
  intro short safe
  let check := fun f g t => (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper
    l.parent l.requests l.proof f g t) w).run
  have low (f g t : ℕ) (hf : f ≤ 1024) (hg : g ≤ 8192) (ht : t ≤ 512) :
      (check f g t).2.length ≤ b/2 ∧ observationWork (check f g t).2 ≤ 1710000*(1+b) := by
    have count := (comparison_protocol_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch
      ntt.memory w reached out ran f g t).1.1
    change (check f g t).2.length ≤ 60+(4*f+3*g)+3*t at count
    exact ⟨by omega,(first_closed_lookup_packet_cost ctx roots p mem w prior shape ntt call setup id statement payload entered selected
      profile single batch safeNtt reached out ran f g t hf hg ht).1.2⟩
  have core : bodyAllowance l b w := by
    rcases short with short | covered
    · rcases short with ⟨hf,hg,ht⟩ | ⟨f,g,t,hf,hg,ht,lf,lg,lt,body,closed⟩
      · exact low _ _ _ hf hg ht
      · have same := closed_protocol_extra _ _ _ _ _ _ f g t (l.lookupFuel-f) (l.equalityFuel-g) (l.scalarFuel-t) w body closed
        change check (f+(l.lookupFuel-f)) (g+(l.equalityFuel-g)) (t+(l.scalarFuel-t)) = check f g t at same
        rw [show f+(l.lookupFuel-f) = l.lookupFuel by omega,show g+(l.equalityFuel-g) = l.equalityFuel by omega,
          show t+(l.scalarFuel-t) = l.scalarFuel by omega] at same
        change (check l.lookupFuel l.equalityFuel l.scalarFuel).2.length ≤ b/2 ∧
          observationWork (check l.lookupFuel l.equalityFuel l.scalarFuel).2 ≤ 1710000*(1+b)
        rw [same]; exact low f g t hf hg ht
    · exact covered
  change (registeredRun l w).2.length ≤ b/2 ∧ observationWork (registeredRun l w).2 ≤ 1710000*(1+b) at core
  change log.length ≤ b/2+5*(h+s)+367 ∧ observationWork log ≤ 8400000*(1+b)
  obtain ⟨n,v⟩ := whole.2 safe
  exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
