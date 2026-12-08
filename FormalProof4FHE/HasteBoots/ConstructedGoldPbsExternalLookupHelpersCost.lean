module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupBodyCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalZeroGrowth
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeGoldHelperVerification (Progress Result Trace)
open NativeSharedLookupHelpers (Call)
open NativeGoldPcsOpening (Opening)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset width_four_price single_opening_count)
open ConstructedGoldPbsExternalOpeningVolume (calibrated_single_volume accepted_single_growth)
open ConstructedGoldPbsExternalVerifier (observationWork)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private def openingBytes (call : Call Opening) := (NativeGoldPcsOpening.codec.encode call.opening).length
private def claimBytes (call : Call Opening) :=
  (NativeGoldPcsWire.queryCodec.encode call.query).length+(NativeLookupRequestWire.rowCodec.encode call.values).length

set_option maxRecDepth 4096 in
/-- Price each attempted helper opening exactly once. Earlier accepted
openings can enlarge the key used by every later opening. -/
private theorem helper_trace_cost {M : Type} (b : ClassicalGoldRoleBundle.Bundle)
    (stage : ClassicalGoldRoleBundle.Stage) (tables : NativeGoldBlockCode.Tables) (fieldFuel workerFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler M) (quiet : ∀ p ws m v, (run (choose p ws m) v).run.2 = [])
    (quota : (ClassicalGoldRoleBundle.parameters b stage).queries.val = 544) (w : World)
    {calls : List (Call Opening)} {before : Progress M} {out : Result M} {log : List Observation}
    (trace : Trace tables (ClassicalGoldRoleBundle.parameters b stage) fieldFuel choose workerFuel w calls before out log)
    (claims : ∀ c ∈ calls, claimBytes c ≤ 6858) (limit : ℕ)
    (room : before.lastAccepted.input.length+(calls.map openingBytes).sum+12000*calls.length ≤ limit) :
    out.progress.lastAccepted.input.length ≤ limit ∧
      (¬Slow log w → log.length ≤ 5*(calls.map openingBytes).sum+14*calls.length ∧
        observationWork log ≤ calls.length*(9844*limit)+5*(calls.map openingBytes).sum) := by
  let params := ClassicalGoldRoleBundle.parameters b stage
  have entry (c : Call Opening) (old : Progress M) (status : NativeGoldPcsProgram.Outcome M) (ls : List Observation)
      (ran : (run (NativeGoldPcsProgram.program (NativeGoldHelperVerification.context tables params fieldFuel old.lastAccepted c)
        choose workerFuel old.memory) w).run = (status,ls)) (safe : ¬Slow ls w) :
      ls.length ≤ 5*openingBytes c+14 ∧ observationWork ls ≤ 9844*(old.lastAccepted.input.length+claimBytes c+433)+5*openingBytes c := by
    let ctx := NativeGoldHelperVerification.context tables params fieldFuel old.lastAccepted c
    have h := single_opening_count ctx choose quiet workerFuel old.memory w
    have v := calibrated_single_volume b stage ctx rfl choose quiet workerFuel old.memory w
    dsimp only at h v
    change (run (NativeGoldPcsProgram.program ctx choose workerFuel old.memory) w).run = _ at ran
    rw [ran] at h v
    exact ⟨width_four_price _ _ _ (ClassicalGoldParameterBounds.stage_width b stage) (h safe),v safe⟩
  induction trace with
  | done before => exact ⟨by change before.lastAccepted.input.length ≤ limit; simpa using room,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | stopped before c tail status ls ran stopped =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at room ⊢
    have claim := claims c List.mem_cons_self
    refine ⟨by change before.lastAccepted.input.length ≤ limit; omega,?_⟩
    intro safe
    obtain ⟨h,v⟩ := entry c before status ls ran safe
    have available : before.lastAccepted.input.length+claimBytes c+433 ≤ limit := by omega
    have cost := v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 available) (5*openingBytes c))
    rw [Nat.succ_mul tail.length (9844*limit)]
    exact ⟨by omega,by omega⟩
  | passed before after c tail status ls result later ran advanced next ih =>
    have claim := claims c List.mem_cons_self
    obtain ⟨work,completion,parent,statusAt,accepted,afterAt⟩ := NativeGoldHelperVerification.advance_spec _ _ _ _ advanced
    have growth := accepted_single_growth (NativeGoldHelperVerification.context tables params fieldFuel before.lastAccepted c)
      choose workerFuel before.memory w work completion ((congrArg Prod.fst ran).trans statusAt) parent accepted
    change parent.input.length ≤ before.lastAccepted.input.length+_+_+openingBytes c+8*params.queries.val+700 at growth
    change parent.input.length ≤ (before.lastAccepted.input.length+((NativeGoldPcsWire.queryCodec.encode c.query).length))+
      (NativeLookupRequestWire.rowCodec.encode c.values).length+openingBytes c+8*params.queries.val+700 at growth
    rw [show params.queries.val = 544 from quota] at growth
    change (NativeGoldPcsWire.queryCodec.encode c.query).length+(NativeLookupRequestWire.rowCodec.encode c.values).length ≤ 6858 at claim
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at room ⊢
    have space : after.lastAccepted.input.length+(tail.map openingBytes).sum+12000*tail.length ≤ limit := by rw [afterAt]; dsimp only; omega
    have rest := ih (fun item h => claims item (List.mem_cons_of_mem c h)) space
    refine ⟨rest.1,?_⟩
    intro safe
    have cost := entry c before status ls ran (safe_of_subset safe (List.subset_append_left ..))
    have available : before.lastAccepted.input.length+claimBytes c+433 ≤ limit := by dsimp only [claimBytes]; omega
    have left := cost.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9844 available) (5*openingBytes c))
    have right := rest.2 (safe_of_subset safe (List.subset_append_right ..))
    rw [List.length_append,ConstructedGoldPbsExternalRadixCost.join,Nat.succ_mul tail.length (9844*limit)]
    exact ⟨by omega,by omega⟩

private theorem zipped_openings (query : NativeGoldPcsWire.Query) (roots : List NativeRootMessage.Digest)
    (values : List NativeLookupRequestWire.Row) (os : List Opening) :
    ((NativeSharedLookupHelpers.calls query roots values os).map openingBytes).sum ≤
      (os.flatMap NativeGoldPcsOpening.codec.encode).length := by
  induction roots generalizing values os with
  | nil => exact Nat.zero_le _
  | cons _ roots ih =>
    cases values with
    | nil => exact Nat.zero_le _
    | cons _ values =>
      cases os with
      | nil => rfl
      | cons o os => exact (Nat.add_le_add_left (ih values os) _).trans_eq (List.length_append ..).symm

/-- The native handoff supplies every helper query and the exact opening
list. Earlier rejection only shortens the prefix of that list being charged. -/
theorem comparison_helper_loop_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (quiet : ∀ p ws m v, (run (single p ws m) v).run.2 = [])
    (quota : (ClassicalGoldRoleBundle.parameters b .helper).queries.val = 544)
    (f g t : ℕ) (body : NativeSharedLookupBody.Bound) (plan : NativeSharedLookupHelpers.Plan Opening) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g t) w).run.1.1 = some (.bound body) →
    NativeSharedLookupHelpers.handoff l.helper.width l.proof (some (.bound body)) = some plan →
    let loop := (run (NativeGoldHelperVerification.loop l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
      ⟨body.parent,reached.linear.memory,[]⟩) w).run
    let bytes := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let limit := l.parent.input.length+bytes+228573
    plan.calls.length ≤ 8 ∧ loop.1.progress.lastAccepted.input.length ≤ limit ∧ (¬Slow loop.2 w →
      loop.2.length ≤ 5*bytes+112 ∧ observationWork loop.2 ≤ 78752*limit+5*bytes) := by
  intro l closed built loop bytes limit
  let row := NativeGoldBlockCode.description.row
  let earlier := (run (NativeRegisteredLookup.begin row l.registry l.helper l.parent l.requests l.proof f g) w).run
  have present : ∃ ready, earlier.1.1 = some ready := by
    cases atEntry : earlier.1.1 with
    | some ready => exact ⟨ready,rfl⟩
    | none =>
      dsimp only [earlier,row] at atEntry
      simp only [NativeRegisteredLookup.protocol,OracleProgram.run_bind,ObservationReplay.run_bind,atEntry,
        run,CanonicalTranscriptSampler.run_pure] at closed
      contradiction
  obtain ⟨ready,success⟩ := present
  have small := (comparison_close_frames ctx b roles bits one single batch mem w reached out ran f g ready success).2.2.2
  have parent := (comparison_protocol_cost ctx b roles bits one single batch mem w reached out ran f g t).2 body closed
  change body.parent.input.length ≤ l.parent.input.length+132573 at parent
  have erased := congrArg Prod.fst (NativeRegisteredLookup.protocol_erasure row l.registry l.helper l.parent
    l.requests l.proof f g t w)
  have geom := NativeSharedLookupHelpers.completed_geometry row l.registry l.helper l.parent l.requests l.proof
    f g t w body (erased.symm.trans closed)
  change NativeSharedLookupHelpers.build l.helper.width body.terminal.point l.proof = some plan at built
  have ordered := (NativeSharedLookupHelpers.build_spec _ _ _ _ built).ordered
  have cnt := (NativeSharedLookupHelpers.no_truncation _ _ _ _ built geom.2.2.2.1 geom.2.2.2.2).le.trans small
  have checked := NativeSharedLookupHelpers.calls_checked _ _ _ _ built geom.1 geom.2.1
  have role : l.helper = ClassicalGoldRoleBundle.parameters b .helper := roles.helper
  have width : l.helper.width.val ≤ 4 := role ▸ ClassicalGoldParameterBounds.stage_width _ _
  have vars : l.helper.numVariables.val = 21 := role ▸ (ClassicalGoldRoleBundle.stage_geometry b .helper).1
  have claims (c) (member : c ∈ plan.calls) : claimBytes c ≤ 6858 := by
    obtain ⟨n,k,matrices⟩ := (NativeGoldPcsBinding.check_iff ..).mp (checked _ member)
    have query := CheckedPcsMetadataSize.query_length _ _ width matrices
    have values := CheckedPcsMetadataSize.row_length c.values
    dsimp only [claimBytes]
    omega
  have packet : (plan.calls.map openingBytes).sum ≤ bytes := by rw [ordered]; exact zipped_openings ..
  have trace := NativeGoldHelperVerification.loop_trace l.tables l.helper l.fieldFuel single l.workerFuel plan.calls
    ⟨body.parent,reached.linear.memory,[]⟩ w
  change Trace l.tables l.helper l.fieldFuel single l.workerFuel w plan.calls ⟨body.parent,reached.linear.memory,[]⟩ loop.1 loop.2 at trace
  rw [role] at trace
  have cap := helper_trace_cost b .helper l.tables l.fieldFuel l.workerFuel single quiet quota w trace claims limit (by
    dsimp only [limit]; omega)
  refine ⟨cnt,cap.1,?_⟩
  intro safe
  obtain ⟨count,volume⟩ := cap.2 safe
  have scale := Nat.mul_le_mul_right (9844*limit) cnt
  exact ⟨by omega,volume.trans ((Nat.add_le_add scale (Nat.mul_le_mul_left 5 packet)).trans_eq (by ring))⟩

open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (prepare)
open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec)

/-- The encoded helper openings of the selected radix half occur once in the submitted packet. -/
theorem prepared_helper_bytes {M : Type} (ctx : Context M) (p : Packet Unit) (half : ℕ) (call : NativeGoldPbsRadixLoop.Call)
    (payload : ctx.ntt.proof = p.proof) (selected : prepare (loopInput ctx) half = some call) :
    (call.proof.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length ≤ (requestCodec.encode p).length := by
  obtain ⟨_,_,_,_,proof,_,_,_,found,_,rfl⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  change ctx.ntt.proof.payload.decomposition.val[half]? = some proof at found
  rw [payload] at found
  have member := ConstructedGoldPbsExternalZeroGrowth.member_bytes radixCodec.encode _ proof (List.mem_of_getElem? found)
  have child : (proof.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length ≤
      (radixCodec.encode proof).length := by
    simp only [radixCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,
      SharedProofByteCodec.encode,NativePrefixCodec.vector,List.length_append]
    omega
  apply (child.trans member).trans
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

/-- The charge covers registration, both samplers, scalar verification,
child close and all attempted helper openings on one submitted packet. -/
theorem first_lookup_helpers_packet_cost {M : Type} (ctx : Context M) (roots : Roots) (p : Packet Unit)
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
      ctx.ntt.single ctx.ntt.batch ntt.memory) w).run.1 = .lookup reached out)
    (f g t : ℕ) (hf : f ≤ 1024) (hg : g ≤ 8192) (ht : t ≤ 512)
    (body : NativeSharedLookupBody.Bound) (plan : NativeSharedLookupHelpers.Plan Opening) :
    let b := (requestCodec.encode p).length
    let l := NativeGoldRadixProgram.lookupContext (call.context (loopInput ctx).runtime ntt.parent) reached
    let core := fun x y z => (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry
      l.helper l.parent l.requests l.proof x y z) w).run
    (core f g t).1.1 = some (.bound body) → NativeSharedLookupHelpers.handoff l.helper.width l.proof (some (.bound body)) = some plan →
    let loop := (run (NativeGoldHelperVerification.loop l.tables l.helper l.fieldFuel ctx.ntt.single l.workerFuel plan.calls
      ⟨body.parent,reached.linear.memory,[]⟩) w).run
    loop.1.progress.lastAccepted.input.length ≤ 5*b+1923972 ∧ (¬Slow loop.2 w → ∀ df dg dt,
      let log := (run (NativeRegisteredLookup.helpers { l with lookupFuel := f+df, equalityFuel := g+dg, scalarFuel := t+dt }
        ctx.ntt.single reached.linear.memory) w).run.2
      log.length ≤ 7*(1+b) ∧ observationWork log ≤ 3200000*(1+b)) := by
  intro b l core closed built loop
  let child := call.context (loopInput ctx).runtime ntt.parent
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum ctx.ntt p mem w prior shape ntt payload entered
  change 139264 ≤ b at minimum
  have start := (first_radix_handoff ctx roots p mem w prior shape ntt call setup id statement payload entered
    selected profile single batch safeNtt).2 reached out ran
  change l.parent.input.length ≤ 4*b+1695399 at start
  have fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 :=
    congrArg NativeGoldPbsSetupWire.Setup.config setup
  have roles := prepared_sources ctx 0 call fixed selected
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ selected
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,NativeGoldPbsRadixLoop.Call.context]; rw [callEq]; simp only [fixed]; exact ⟨rfl,rfl⟩
  let bytes := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
  have paid : bytes ≤ b := prepared_helper_bytes ctx p 0 call payload selected
  have price := comparison_helper_loop_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch
    ntt.memory w reached out ran single helperProfile f g t body plan closed built
  let limit := l.parent.input.length+bytes+228573
  change _ ∧ loop.1.progress.lastAccepted.input.length ≤ limit ∧
    (¬Slow loop.2 w → loop.2.length ≤ 5*bytes+112 ∧ observationWork loop.2 ≤ 78752*limit+5*bytes) at price
  have growth : limit ≤ 5*b+1923972 := by dsimp only [limit]; omega
  refine ⟨price.2.1.trans growth,?_⟩
  intro safe df dg dt log
  have stability := closed_protocol_extra _ _ _ _ _ _ f g t df dg dt w body closed
  change core (f+df) (g+dg) (t+dt) = core f g t at stability
  have pre := (first_closed_lookup_packet_cost ctx roots p mem w prior shape ntt call setup id statement payload
    entered selected profile single batch safeNtt reached out ran f g t hf hg ht).1
  change (core f g t).2.length ≤ 1+b ∧ observationWork (core f g t).2 ≤ 1710000*(1+b) at pre
  have last := price.2.2 safe
  have eq : log = (core f g t).2++loop.2 := by
    dsimp only [log,NativeRegisteredLookup.helpers]
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    dsimp only [core] at stability closed ⊢
    rw [stability,closed,built]
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rfl
  rw [eq,List.length_append,ConstructedGoldPbsExternalRadixCost.join]
  exact ⟨by omega,by omega⟩

private theorem source_loop_cost (registry : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored))
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (query : NativeGoldPcsWire.Query)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Row) (slots : List (Fin registry.val.length))
    (before : NativeSharedSourceClaims.Progress) (w : World)
    (small : ∀ s ∈ registry.val, (NativeGoldPbsParameters.contextInput s.parameters).length ≤ 512) :
    let log := (run (NativeSharedSourceClaims.loop NativeGoldBlockCode.description.row registry requests query values slots before) w).run.2
    log.length ≤ slots.length ∧ observationWork log ≤ 513*slots.length := by
  induction slots generalizing before with
  | nil => exact ⟨Nat.le_refl 0,Nat.zero_le _⟩
  | cons slot rest ih =>
    let tick := (run (NativeSharedSourceClaims.step NativeGoldBlockCode.description.row registry requests query values slot before) w).run
    have one : tick.2.length ≤ 1 ∧ observationWork tick.2 ≤ 513 := by
      dsimp only [tick]
      rw [NativeSharedSourceClaims.step_observations]
      split
      · rw [NativeGoldPbsParameters.context_exact]
        have bytes := small (registry.val.get slot) (List.get_mem ..)
        exact ⟨Nat.le_refl 1,by change 1+((NativeGoldPbsParameters.contextInput _).length+0) ≤ 513; omega⟩
      · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    simp only [NativeSharedSourceClaims.loop,OracleProgram.run_bind,ObservationReplay.run_bind]
    dsimp only [tick] at one
    cases result : (run (NativeSharedSourceClaims.step NativeGoldBlockCode.description.row registry requests query values slot before) w).run.1 with
    | stopped after reason =>
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil,List.length_cons,Nat.mul_succ]
      exact ⟨by omega,by omega⟩
    | done after =>
      have next := ih after
      dsimp only at next
      simp only [List.length_append,join,List.length_cons,Nat.mul_succ]
      exact ⟨by omega,by omega⟩

/-- Source collection after the helpers recomputes at most one parameter context per original
registry slot. Aliases, unused slots and failures all obey the same bound. -/
theorem comparison_source_claims_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (prepared : NativeGoldLookupVerification.Prepared M) :
    let log := (run (NativeGoldLookupVerification.sourceProgram (NativeGoldRadixProgram.lookupContext ctx reached) prepared) w).run.2
    log.length ≤ 17 ∧ observationWork log ≤ 8721 := by
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have a := NativeGoldRadixConstruction.assemble_spec _ _ _ _ origin.2.1
  have short := (assembly_bounds b ctx.input roles ctx.parent w reached.bound origin.1 _ _ origin.2.1).2.2.2
  have count := (comparison_counts ctx b roles single batch mem w reached out ran).2
  let l := NativeGoldRadixProgram.lookupContext ctx reached
  have bound := source_loop_cost l.registry l.requests prepared.query l.proof.sources (List.finRange _) ⟨NativeGoldLookupVerification.initial prepared,[]⟩ w (by
    intro s member
    apply short
    rw [a.2.2.1,←a.2.2.2.1]
    exact List.mem_cons_of_mem _ member)
  dsimp only at bound
  rw [List.length_finRange] at bound
  change l.registry.val.length ≤ 17 at count
  exact ⟨bound.1.trans count,bound.2.trans (Nat.mul_le_mul_left 513 count)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
