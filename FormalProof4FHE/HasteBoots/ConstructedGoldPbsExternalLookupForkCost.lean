module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixLookupCost
import all FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
import all FormalProof4FHE.HasteBoots.NativeFinalReconstructionBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
open NativeTranscript (Transcript Observation)
open NativeSharedLookupParent (Oracle models)
open NativeSharedLookupChild (start)
open NativeFinalReconstructionBudget (gold_lookup_child_start_input_work_budget gold_radix_lookup_request_origin)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem rows_bounded {rows : List (List NativeFieldRepresentation.GoldWord)}
    {jobs : List NativeSharedLookupStatement.Request}
    (paired : List.Forall₂ (fun r (j : NativeSharedLookupStatement.Request) => r.length = j.table.length) rows jobs)
    (short : ∀ j ∈ jobs, j.table.length ≤ 512) : ∀ r ∈ rows, r.length ≤ 512 := by
  induction paired with
  | nil => simp
  | cons equal tail ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact equal.le.trans (short _ List.mem_cons_self)
    · exact ih (fun j h => short j (List.mem_cons_of_mem _ h)) row later

/-- Both multiplicity frames are materialized from the same checked table in
the submitted comparison proof. A zero multiplicity still occupies a word. -/
theorem checked_multiplicity_bytes {S B : Type}
    (registry : List NativeLookupBindGeometry.Parameters) (jobs : List NativeSharedLookupStatement.Request)
    (geometry : NativeSharedLookupPreflight.Output) (proof : NativeSharedLookupProofData.Proof S B)
    (accepted : NativeSharedLookupProofShape.Accepted registry jobs geometry proof.helperOpenings.val.length proof.values)
    (count : jobs.length ≤ 8) (short : ∀ j ∈ jobs, j.table.length ≤ 512) (p : Transcript) :
    (NativeLookupMultiplicityWire.grouped proof.multiplicities).length ≤ 36945 ∧
      (NativeSharedLookupChild.prepare p proof.multiplicities).input.length ≤ p.input.length+74000 := by
  have paired := accepted.multiplicities
  change List.Forall₂ (fun row (j : NativeSharedLookupStatement.Request) => row.length = j.table.length)
    (proof.multiplicities.groups.val.map Subtype.val) jobs at paired
  have n := paired.length_eq
  rw [List.length_map] at n
  have table := NativeLookupCheckedMessageBounds.table_length proof.multiplicities.groups 512
    (fun row mem => rows_bounded paired short row.val (List.mem_map_of_mem mem))
  change (NativeLookupMultiplicityWire.grouped proof.multiplicities).length ≤ 9+(9+9*512)*_ at table
  have grouped : (NativeLookupMultiplicityWire.grouped proof.multiplicities).length ≤ 36945 := by omega
  have flat := SharedProofSerializationDomain.flattened_le_grouped proof.multiplicities
  rw [NativeSharedLookupChild.prepare_input]
  simp only [List.length_append,TranscriptFrame.encode_length]
  have labels : NativeSharedLookupChild.groupedLabel.length+NativeSharedLookupChild.flatLabel.length = 67 := by decide +kernel
  exact ⟨grouped,by omega⟩

/-- The suffix in this split is exactly the sampler and equality collector
for this lookup. A failed registration or shape check has no suffix. -/
theorem comparison_begin_split {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) (f g : ℕ) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let full := (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g) w).run.2
    ∃ pre post, full = pre++post ∧ pre.length ≤ 56 ∧ observationWork pre ≤ 4*l.parent.input.length+559068 ∧
      (post = [] ∨ ∃ (geometry : NativeSharedLookupPreflight.Output) (retained : NativeSharedLookupChild.State) (child : Transcript),
        (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run.1.2.map Prod.fst = some geometry ∧
        (run (start (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run.1.1
          l.proof.multiplicities) w).run.1 = (retained,child) ∧
        retained.parent.input.length ≤ l.parent.input.length+132457 ∧ child.input.length ≤ 2048 ∧
        l.proof.values.roots.length ≤ 8*ctx.input.config.repetitions.val ∧
        post = (run (NativeSharedLookupPrelude.protocol l.requests.property.le (models l.requests) geometry.geometry.1
          l.proof.values.multiplicities l.proof.values.roots l.proof.roots.property 7 f g child) w).run.2) := by
  intro l full
  let prep := (run (NativeRegisteredLookup.prepare NativeGoldBlockCode.description.row l.registry l.helper l.parent l.requests) w).run
  have charge := comparison_prepare_cost ctx b roles single batch mem w reached out ran
  change prep.2.length ≤ 49 ∧ observationWork prep.2 ≤ 25137 at charge
  have growth := comparison_prepare_growth ctx b roles bits single batch mem w reached out ran
  change prep.1.1.input.length ≤ l.parent.input.length+57433 at growth
  have cheap : prep.2.length ≤ 56 ∧ observationWork prep.2 ≤ 4*l.parent.input.length+559068 := ⟨by omega,by omega⟩
  dsimp only [full,NativeRegisteredLookup.begin]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  cases status : prep.1.2 with
  | none => exact ⟨prep.2,[],rfl,cheap.1,cheap.2,Or.inl rfl⟩
  | some registered =>
    obtain ⟨geometry,metadata⟩ := registered
    let reg := l.registry.val.map Oracle.geometry
    let jobs := List.ofFn (models l.requests)
    by_cases ok : NativeSharedLookupValidated.checks .retain reg jobs geometry l.proof.helperOpenings.val.length l.proof.values = true
    · have accepted := NativeSharedLookupProofShape.check_spec _ _ _ _ _ ((NativeSharedLookupValidated.checks_iff ..).mp ok).1
      have counts := (comparison_counts ctx b roles single batch mem w reached out ran).1
      have size : jobs.length ≤ 8 := by simp only [jobs,List.length_ofFn]; exact counts
      have formed := (NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran).2.2.2.2.1
      have radial : NativeGoldPbsDigits.radix ctx.input.config.bits = 256 := by unfold NativeGoldPbsDigits.radix; rw [bits]; decide
      have short (j) (h : j ∈ jobs) : j.table.length ≤ 512 := by
        change j ∈ List.ofFn (models reached.requests) at h
        rw [NativeSharedLookupParent.models_list] at h
        obtain ⟨request,mem,rfl⟩ := List.mem_map.mp h
        obtain ⟨limb,table,_⟩ := gold_radix_lookup_request_origin _ _ formed request mem
        change (request.config.table.val.map Subtype.val).length ≤ 512
        rw [List.length_map,table,NativeGoldRadixConstruction.tableRows_length,radial]
      have prepAt := (NativeRegisteredLookup.prepare_origin _ _ _ _ _ _ _ _ status).2.2
      have numeric := NativeSharedLookupParent.preflight_numeric _ _ _ _ _ _ _ prepAt
      have reps := (NativeSharedLookupPreflight.preflight_spec _ _ _ _ numeric).repetitions
      obtain ⟨digits,_,n,related⟩ := NativeGoldRadixConstruction.requests_spec _ _ formed
      have total := NativeGoldRadixChildFrames.sum_repetitions _ _ related
      rw [List.length_range,←n] at total
      change geometry.repetitions.val = ((reached.requests.val.map NativeLookupRequestWire.Request.toModel).map _).sum at reps
      simp only [List.map_map] at reps
      change geometry.repetitions.val = (reached.requests.val.map (fun j => j.config.repetitions.val)).sum at reps
      have rootCount := accepted.roots.trans (reps.trans total)
      have before := (checked_multiplicity_bytes reg jobs geometry l.proof accepted size short prep.1.1).2
      let fork := (run (start prep.1.1 l.proof.multiplicities) w).run
      have forkCost := gold_lookup_child_start_input_work_budget prep.1.1 l.proof.multiplicities w (l.parent.input.length+131433)
        (by omega)
      change (fork.2.length ≤ 7 ∧ ClosedByteMachineRootBudget.inputWork fork.2 ≤ 4*(l.parent.input.length+131433)+2^13) ∧
        fork.1.1.parent.input.length ≤ l.parent.input.length+131433+2^10 ∧ fork.1.2.input.length ≤ 2^11 at forkCost
      let rest := (run (NativeSharedLookupPrelude.protocol l.requests.property.le (models l.requests) geometry.geometry.1
        l.proof.values.multiplicities l.proof.values.roots l.proof.roots.property 7 f g fork.1.2) w).run.2
      have actual := NativeSharedLookupValidated.withChildState_accepted l.requests.property.le (models l.requests) .retain reg geometry
        l.proof.helperOpenings.val.length l.proof.values l.proof.roots.property 7 f g (start prep.1.1 l.proof.multiplicities) w ok
      refine ⟨prep.2++fork.2,rest,?_,?_,?_,Or.inr ⟨geometry,fork.1.1,fork.1.2,?_,rfl,by omega,forkCost.2.2,rootCount.le.trans (Nat.mul_le_mul_right _ counts),rfl⟩⟩
      · simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
        change prep.2++(run (NativeSharedLookupValidated.withChildState ..) w).run.2 = (prep.2++fork.2)++rest
        rw [actual,List.append_assoc]
      · rw [List.length_append]; omega
      · rw [show observationWork (prep.2++fork.2) = observationWork prep.2+observationWork fork.2 from
          ConstructedGoldPbsExternalRadixCost.join ..]
        change observationWork prep.2+(fork.2.length+ClosedByteMachineRootBudget.inputWork fork.2) ≤ _
        omega
      · rfl
    · have failed := NativeSharedLookupChild.launch_rejected l.requests.property.le (models l.requests) .retain reg geometry
        l.proof f g prep.1.1 w (Bool.eq_false_iff.mpr ok)
      refine ⟨prep.2,[],?_,cheap.1,cheap.2,Or.inl rfl⟩
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      change prep.2++_ = prep.2
      rw [failed,List.append_nil]

/-- The original Goldilocks batch and equality collectors on a bounded child
transcript. Thirteen digest roots fit in the shared 841-byte root frame. -/
theorem registered_collector_cost {B : Type} (l : NativeGoldHelperVerification.Context B)
    (geometry : NativeSharedLookupPreflight.Output) (f g : ℕ) (child : Transcript) (w : World)
    (small : child.input.length ≤ 2048) (rootBytes : (NativeRootMessage.encode l.proof.roots.val l.proof.roots.property).length ≤ 841) :
    let log := (run (NativeSharedLookupPrelude.protocol l.requests.property.le (models l.requests) geometry.geometry.1
      l.proof.values.multiplicities l.proof.values.roots l.proof.roots.property 7 f g child) w).run.2
    log.length ≤ 4*f+3*g ∧ observationWork log ≤ (4*f+3*g)*(4096+1470*f+760*g) := by
  dsimp only
  have meter := NativeFinalReconstructionBudget.gold_lookup_prelude_input_work_budget l.requests.property.le
    (models l.requests) geometry.geometry.1 l.proof.values.multiplicities l.proof.values.roots l.proof.roots.property
    7 f g child w 2048 841 small rootBytes
  have batchGrowth : NativeBabyBearLookupLogBudget.batchTickGrowth 3 7 = 1470 := by decide +kernel
  have eqGrowth : NativeBabyBearLookupLogBudget.equalityTickGrowth 3 7 = 760 := by decide +kernel
  have label : NativeLookupEquality.rootsLabel.length = 26 := by decide +kernel
  have domain : (NativeTranscript.utf8 "HasteBoots consumed field bytes v1").length = 34 := by decide +kernel
  have word : CanonicalByteSampler.byteCount NativeFields.goldilocksModulus = 8 := by decide +kernel
  dsimp only at meter
  simp only [NativeBabyBearLookupLogBudget.batchTickCap,NativeBabyBearLookupLogBudget.equalityTickCap,
    batchGrowth,eqGrowth,label,domain,word] at meter
  let ticks := 4*f+3*g
  let cap := 4095+1470*f+760*g
  have left : max (2048+f*1470+1470) (34+f*8+8) ≤ cap := by
    dsimp only [cap]; apply max_le <;> omega
  have right : max (2048+f*1470+(17+26+841)+g*760+760)
      (34+g*8+8) ≤ cap := by
    dsimp only [cap]; apply max_le <;> omega
  have total := meter.2.trans (Nat.add_le_add
    (Nat.mul_le_mul_left f (Nat.mul_le_mul_left 4 left))
    (Nat.mul_le_mul_left g (Nat.mul_le_mul_left 3 right)))
  have product : f*(4*cap)+g*(3*cap) = ticks*cap := by dsimp only [ticks]; ring
  rw [product] at total
  have units : ticks*(4096+1470*f+760*g) = ticks + ticks*cap := by dsimp only [cap]; ring
  rw [units]
  have count := meter.1
  change _ ≤ ticks at count
  exact ⟨count,Nat.add_le_add count total⟩

/-- Meter the complete registered comparison prelude, including rejected
samples and either collector exhausting its supplied fuel. -/
theorem comparison_begin_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (roles : Sources b ctx.input) (bits : ctx.input.config.bits.val = 8)
    (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M)
    (mem : M) (w : World) (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out) (f g : ℕ) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let history := (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper l.parent
      l.requests l.proof f g) w).run.2
    let ticks := 4*f+3*g
    history.length ≤ 56+ticks ∧ observationWork history ≤ 4*l.parent.input.length+559068+
      ticks*(4096+1470*f+760*g) := by
  intro l history ticks
  obtain ⟨pre,post,splitAt,preH,preV,gate⟩ := comparison_begin_split ctx b roles bits single batch mem w reached out ran f g
  change observationWork pre ≤ 4*l.parent.input.length+559068 at preV
  change history = pre++post at splitAt
  rw [splitAt,List.length_append,ConstructedGoldPbsExternalRadixCost.join]
  rcases gate with empty | ⟨geometry,retained,child,_,_,_,small,roots,rfl⟩
  · rw [empty]
    change pre.length+0 ≤ _ ∧ observationWork pre+0 ≤ _
    exact ⟨by omega,by omega⟩
  · rw [one,Nat.mul_one] at roots
    have rootBytes : (NativeRootMessage.encode l.proof.roots.val l.proof.roots.property).length ≤ 521 := by
      rw [NativeRootMessage.encode_length]
      have header := NativeUsizeMessage.encode_length (⟨_, l.proof.roots.property⟩ : NativeUsizeMessage.Usize)
      change l.proof.roots.val.length ≤ 8 at roots
      omega
    have meter := registered_collector_cost l geometry f g child w small (rootBytes.trans (by decide))
    exact ⟨Nat.add_le_add preH meter.1,Nat.add_le_add preV meter.2⟩

open NativeSharedLookupPrelude NativeExtensionFields in
/-- Once a smaller pair of fuel allowances returns the compiled statement,
extra ticks preserve both that statement and the entire ordered oracle log. -/
theorem completed_collector_extra {count : ℕ} (fits : count ≤ 2^64)
    (requests : Fin count → NativeSharedLookupStatement.Request) (n : NativeUsizeMessage.Usize)
    (multiplicities : List (List NativeFieldRepresentation.GoldWord)) (roots : List NativeRootMessage.Digest)
    (rootFits : roots.length < 2^64) (width f g extraF extraG : ℕ) (child : Transcript) (w : World)
    (ready : Ready n.val)
    (finished : (run (protocol fits requests n multiplicities roots rootFits width f g child) w).run.1 = some ready) :
    (run (protocol fits requests n multiplicities roots rootFits width (f+extraF) (g+extraG) child) w).run =
      (run (protocol fits requests n multiplicities roots rootFits width f g child) w).run := by
  let initial := NativeLookupBatch.initial (K := Goldilocks3) (NativeLookupBatch.schedule fits (fun i => (requests i).sampling)) child
  let batch := NativeLookupBatch.execute goldilocksBasis width f initial w
  have c := protocol_contract fits requests n multiplicities roots rootFits width f g child w ready finished
  obtain ⟨parent,done,atEq,_⟩ := c.lookup
  change batch.1.control = .finished parent at done
  have stableBatch : NativeLookupBatch.execute goldilocksBasis width (f+extraF) initial w = batch := by
    rw [NativeLookupBatch.execute_add]
    change ((NativeLookupBatch.execute goldilocksBasis width extraF batch.1 w).1,
      batch.2 ++ (NativeLookupBatch.execute goldilocksBasis width extraF batch.1 w).2) = batch
    rw [NativeLookupBatch.execute_finished _ _ _ _ _ _ done,List.append_nil]
  have eqDone := c.complete
  rw [atEq] at eqDone
  have stableEq := NativeLookupEquality.request_add goldilocksBasis width n.val g extraG parent roots rootFits w
  simp only [NativeLookupEquality.run_steps,NativeLookupEquality.execute_complete _ _ _ _ _ eqDone,
    List.append_nil,Prod.mk.eta] at stableEq
  have same : (run (compile fits requests n multiplicities roots rootFits width (g+extraG) batch.1) w).run =
      (run (compile fits requests n multiplicities roots rootFits width g batch.1) w).run := by
    have prepared := c.prepared
    change NativeSharedLookupPrepared.prepare batch.1.completed (NativeSharedLookupStatement.tags fits requests) = some ready.jobs at prepared
    simp only [compile,done,prepared,c.rootCount,ite_true,OracleProgram.run_bind,ObservationReplay.run_bind,stableEq]
  dsimp only [initial] at stableBatch
  simp only [run_protocol,stableBatch]
  change ((run (compile fits requests n multiplicities roots rootFits width (g+extraG) batch.1) w).run.1,
      batch.2 ++ (run (compile fits requests n multiplicities roots rootFits width (g+extraG) batch.1) w).run.2) =
    ((run (compile fits requests n multiplicities roots rootFits width g batch.1) w).run.1,
      batch.2 ++ (run (compile fits requests n multiplicities roots rootFits width g batch.1) w).run.2)
  rw [same]

/-- Apply completion stability at the registered entry point. The caller
retains the identical source metadata, child state, compiled statement and log. -/
theorem completed_registration_extra {C S B : Type} (row : NativeBrakedownContext.RowDescription C)
    (registry : NativePrefixCodec.Vector (Oracle C)) (helper : NativeBrakedownContext.Parameters C)
    (parent : Transcript) (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (proof : NativeSharedLookupProofData.Proof S B) (f g extraF extraG : ℕ) (w : World)
    (ready : NativeSharedLookupExecution.Preparation)
    (success : (run (NativeRegisteredLookup.begin row registry helper parent requests proof f g) w).run.1.1 = some ready) :
    (run (NativeRegisteredLookup.begin row registry helper parent requests proof (f+extraF) (g+extraG)) w).run =
      (run (NativeRegisteredLookup.begin row registry helper parent requests proof f g) w).run := by
  obtain ⟨_,geometry,_,registered⟩ := NativeRegisteredLookup.begin_metadata _ _ _ _ _ _ _ _ _ _ success
  simp only [NativeRegisteredLookup.begin,OracleProgram.run_bind,ObservationReplay.run_bind,registered,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil] at success ⊢
  obtain ⟨result,launched,_⟩ := Option.map_eq_some_iff.mp success
  obtain ⟨state,compiled⟩ := result
  have atChild := (NativeSharedLookupValidated.withChildState_spec requests.property.le (models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof.helperOpenings.val.length proof.values proof.roots.property
    7 f g _ w state compiled launched)
  have ok : NativeSharedLookupValidated.checks .retain (registry.val.map Oracle.geometry) (List.ofFn (models requests))
      geometry proof.helperOpenings.val.length proof.values = true := by
    apply Bool.eq_true_of_not_eq_false
    intro failed
    rw [NativeSharedLookupChild.launch_rejected _ _ _ _ _ _ _ _ _ _ failed] at launched
    contradiction
  have same := completed_collector_extra _ _ _ _ _ _ _ _ _ extraF extraG _ _ compiled atChild.2.2.2
  simp only [NativeSharedLookupChild.launch,NativeSharedLookupValidated.withChildState,ok,ite_true,
    OracleProgram.run_bind,ObservationReplay.run_bind,same]

open ConstructedGoldClassicalRadixEntry (Context loopInput)
open NativeGoldPbsRadixLoop (Call prepare)
open ConstructedGoldPbsExternalSetup (Packet Roots publicSetup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec)
open ConstructedGoldPbsExternalRetryRisk (Slow)

/-- Price the actual first comparison prelude against the encoded packet.
A short successful execution also prices every larger pair of allowances. -/
theorem first_comparison_packet_cost {M : Type} (ctx : Context M) (roots : Roots) (p : Packet Unit)
    (mem : M) (w : World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (ntt : NativeGoldPbsNttLoop.Progress M) (call : Call)
    (setup : (ConstructedGoldClassicalPbsEntry.expected ctx.ntt.id ctx.ntt.lutStep ctx.ntt.repetitions
      ctx.ntt.binary ctx.ntt.switching).inner = publicSetup roots)
    (id : ctx.ntt.id = roots.id) (statement : ctx.ntt.statement = p.statement) (payload : ctx.ntt.proof = p.proof)
    (entered : (run (ConstructedGoldClassicalNttEntry.program ctx.ntt mem) w).run.1 = .verification prior shape (.done ntt))
    (prepared : prepare (loopInput ctx) 0 = some call)
    (profile : (ClassicalGoldRoleBundle.parameters ctx.ntt.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m w, (run (ctx.ntt.single p ws m) w).run.2 = [])
    (batch : ∀ p ws m w, (run (ctx.ntt.batch p ws m) w).run.2 = [])
    (safeNtt : ¬Slow (run (ConstructedGoldClassicalNttEntry.tailProgram ctx.ntt prior shape) w).run.2 w)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program (call.context (loopInput ctx).runtime ntt.parent)
      ctx.ntt.single ctx.ntt.batch ntt.memory) w).run.1 = .lookup reached out) (f g : ℕ)
    (hf : f ≤ 1024) (hg : g ≤ 8192) :
    let b := (requestCodec.encode p).length
    let l := NativeGoldRadixProgram.lookupContext (call.context (loopInput ctx).runtime ntt.parent) reached
    let check := fun x y => (run (NativeRegisteredLookup.begin NativeGoldBlockCode.description.row l.registry l.helper
      l.parent l.requests l.proof x y) w).run
    let budget := fun x y => (check x y).2.length ≤ 1+b ∧ observationWork (check x y).2 ≤ 1600000*(1+b)
    budget f g ∧ ((check f g).1.1.isSome → ∀ extraF extraG, budget (f+extraF) (g+extraG)) := by
  intro b l check budget
  let child := call.context (loopInput ctx).runtime ntt.parent
  have minimum := ConstructedGoldPbsExternalNttLoopCost.handoff_request_minimum ctx.ntt p mem w prior shape ntt payload entered
  change 139264 ≤ b at minimum
  have parent := (first_radix_handoff ctx roots p mem w prior shape ntt call setup id statement payload entered
    prepared profile single batch safeNtt).2 reached out ran
  change l.parent.input.length ≤ 4*b+1695399 at parent
  have fixed : (loopInput ctx).setup.config = ConstructedGoldPbsHadamardEntry.config 1 1 :=
    congrArg NativeGoldPbsSetupWire.Setup.config setup
  have roles := prepared_sources ctx 0 call fixed prepared
  obtain ⟨_,_,_,_,_,_,_,_,_,_,callEq⟩ := NativeGoldPbsRadixLoop.prepare_spec _ _ _ prepared
  have params : child.input.config.bits.val = 8 ∧ child.input.config.repetitions.val = 1 := by
    dsimp only [child,NativeGoldPbsRadixLoop.Call.context]
    rw [callEq]
    simp only [fixed]
    exact ⟨rfl,rfl⟩
  have cost := comparison_begin_cost child ctx.ntt.bundle roles params.1 params.2 ctx.ntt.single ctx.ntt.batch
    ntt.memory w reached out ran f g
  change (check f g).2.length ≤ 56+(4*f+3*g) ∧ observationWork (check f g).2 ≤
    4*l.parent.input.length+559068+(4*f+3*g)*(4096+1470*f+760*g) at cost
  have product := Nat.mul_le_mul (show 4*f+3*g ≤ 28672 by omega)
    (show 4096+1470*f+760*g ≤ 4096+1470*1024+760*8192 by omega)
  have low : budget f g := by
    dsimp only [budget]
    exact ⟨by omega,by omega⟩
  refine ⟨low,?_⟩
  intro finished extraF extraG
  obtain ⟨ready,success⟩ := Option.isSome_iff_exists.mp finished
  have stable := completed_registration_extra _ _ _ _ _ _ f g extraF extraG w ready success
  change check (f+extraF) (g+extraG) = check f g at stable
  simpa only [budget,stable] using low

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
