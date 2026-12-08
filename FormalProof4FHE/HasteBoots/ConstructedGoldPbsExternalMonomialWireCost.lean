module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec monomialCodec decode)
open ConstructedGoldPbsExternalRadixCost (shortRadixBodies radixBodyLogs)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

abbrev monomialRun {M : Type} (call : Context M) (prior : ConstructedGoldClassicalMonomialEntry.Prefix M) (w : World) :=
  (run (ConstructedGoldClassicalMonomialEntry.afterAccumulator (original call).monomial prior.outcome) w).run

def monomialOpeningBytes (proof : NativeGoldMonomialWire.Proof) :=
  (proof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
    ((proof.values.val.flatMap NativeLookupRequestWire.rowCodec.encode).length+
      (proof.openings.val.flatMap NativeGoldPcsOpening.codec.encode).length)

theorem monomial_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPackedZeroWire.instanceCodec.encode p.monomial.product).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,monomialCodec,monomialOpeningBytes,
    NativeLookupRequestWire.tableCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

/-- The native monomial continuation is charged to the exact proof fields extracted by the byte decoder. -/
theorem monomial_tail_cost {M : Type} (call : Context M) (mem : M) (w : World) (prior : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (atAcc : (run (ConstructedGoldClassicalAccumulatorEntry.program (original call).monomial.accumulator mem) w).run.1 = prior.outcome)
    (quota : (ClassicalGoldRoleBundle.parameters call.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (call.single p ws m) v).run.2 = []) (batch : ∀ p ws m v, (run (call.batch p ws m) v).run.2 = []) :
    let result := monomialRun call prior w
    let B := monomialOpeningBytes call.monomialProof
    let cap := prior.progress.parent.input.length+B+183653
    ¬Slow result.2 w → result.2.length ≤ 5*B+4420 ∧ observationWork result.2 ≤ 65000*(cap+90000)+
      180000*(NativeGoldPackedZeroWire.instanceCodec.encode call.monomialProof.product).length+5*B ∧
      ∀ final, result.1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final → final.progress.parent.input.length ≤ cap := by
  intro result B cap
  let ctx := (original call).monomial
  change (¬Slow (monomialRun call prior w).2 w → _)
  dsimp only [result,monomialRun,ConstructedGoldClassicalMonomialEntry.Prefix.outcome,ConstructedGoldClassicalMonomialEntry.afterAccumulator]
  cases made : ConstructedGoldClassicalMonomialEntry.nativeContext ctx prior with
  | none =>
    exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _,fun _ eq => by contradiction⟩
  | some native =>
    have form := ConstructedGoldClassicalMonomialEntry.nativeContext_spec ctx prior native made
    have inputs := ConstructedGoldPbsExternalMonomialPreparationCost.handoff_inputs ctx mem w prior native atAcc made
    have proof : native.proof = call.monomialProof := form.2.2.2.2.2.1
    have paid := ConstructedGoldPbsExternalMonomialCost.monomial_cost native call.bundle inputs w call.batch call.single prior.progress.memory quota batch single
    simp only [ConstructedGoldPbsExternalMonomialCost.nttBytes,ConstructedGoldPbsExternalMonomialCost.openingBytes,
      ConstructedGoldPbsExternalMonomialCost.zeroBytes,proof,form.2.1] at paid
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    intro safe
    obtain ⟨h,v,p⟩ := paid safe
    refine ⟨h,v,?_⟩
    intro final eq
    cases final with
    | mk pre context work progress =>
      change ConstructedGoldClassicalMonomialEntry.Outcome.verification prior native _ = .verification pre context (.verification work (.done progress)) at eq
      obtain ⟨_,_,done⟩ := ConstructedGoldClassicalMonomialEntry.Outcome.verification.inj eq
      exact p _ _ done

/-- The remaining ordinary path reaches the key-switch verifier after completing monomial verification. -/
def monomialRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix entry final, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
        (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final

theorem monomial_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2
    let mono := monomialRun call entry w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow (before++mono.2) w → (before++mono.2).length ≤ 10*bytes.length+5*fields+body.length+14921 ∧
      (before++mono.2).length ≤ 16*(1+bytes.length) ∧ observationWork (before++mono.2) ≤ 64000000*(1+bytes.length) ∧
      ∀ final, mono.1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final →
        final.progress.parent.input.length ≤ 3*bytes.length+fields+5328256 := by
  intro body before mono fields cover safe
  have prev := accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota
    single batch cover (safe_of_subset safe (List.subset_append_left ..))
  let D := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
    (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length
  let A := monomialOpeningBytes call.monomialProof
  let Z := (NativeGoldPackedZeroWire.instanceCodec.encode call.monomialProof.product).length
  obtain ⟨minimum,bodyLimit,front,_,volume,parents⟩ := prev
  change body.length ≤ bytes.length/2 at bodyLimit
  change before.length ≤ 10*bytes.length+5*D+body.length+10501 at front
  change observationWork before ≤ 60000000*(1+bytes.length) at volume
  have parent := parents entry accAt
  change entry.progress.parent.input.length ≤ 3*bytes.length+D+5144603 at parent
  obtain ⟨p,roots,same,bundle,_,_,_,proof,_,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have disjoint : D+A+Z ≤ bytes.length := by
    dsimp only [D,A,Z]; rw [proof,later.1,later.2.1,←same]; exact monomial_packet_bytes p
  have acc := accumulator_program_run call mem w prior shape ntt radix entered passed
  have reached : (run (ConstructedGoldClassicalAccumulatorEntry.program (original call).monomial.accumulator mem) w).run.1 = entry.outcome := by
    rw [acc]; exact accAt
  obtain ⟨h,v,completed⟩ := monomial_tail_cost call mem w entry reached (bundle ▸ quota) (one ▸ single) (many ▸ batch)
    (safe_of_subset safe (List.subset_append_right ..))
  change mono.2.length ≤ 5*A+4420 at h
  change observationWork mono.2 ≤ 65000*(entry.progress.parent.input.length+A+183653+90000)+180000*Z+5*A at v
  rw [List.length_append,join]
  change before.length+mono.2.length ≤ 10*bytes.length+5*(D+A)+body.length+14921 ∧ _
  refine ⟨by omega,by omega,by omega,?_⟩
  intro final ok
  have last := completed final ok
  change final.progress.parent.input.length ≤ entry.progress.parent.input.length+A+183653 at last
  change final.progress.parent.input.length ≤ 3*bytes.length+(D+A)+5328256
  omega

theorem monomial_program_run {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    : let tail := monomialRun call entry w
    (run (ConstructedGoldClassicalMonomialEntry.program (original call).monomial mem) w).run =
      (tail.1,(nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++tail.2) := by
  intro tail
  have acc := accumulator_program_run call mem w prior shape ntt radix entered passed
  simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,acc,accAt]
  rfl

private theorem after_monomial_stop {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (stop : ∀ final, (monomialRun call entry w).1 ≠ ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final) :
    let tail := monomialRun call entry w
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.prior tail.1,(nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++tail.2) := by
  intro tail
  have switched : ConstructedGoldClassicalKeySwitchEntry.afterMonomial (original call) tail.1 = .pure (.prior tail.1) := by
    cases eq : tail.1 <;> try rfl
    rename_i pre context out
    cases out <;> try rfl
    rename_i work res
    cases res <;> try rfl
    exact (stop ⟨_,_,_,_⟩ eq).elim
  have mono := monomial_program_run call mem w prior shape ntt radix entry entered passed accAt
  change (run (ConstructedGoldClassicalMonomialEntry.program (original call).monomial mem) w).run =
      (tail.1,(nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++tail.2) at mono
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,OracleProgram.run_bind,
    ObservationReplay.run_bind,mono,switched,run,CanonicalTranscriptSampler.run_pure,List.append_nil]

/-- Every covered ordinary wire rejection through monomial verification stays within the byte charges. -/
theorem wire_through_monomial {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬monomialRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix entry,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix ∧
      (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry
  case neg =>
    apply wire_through_accumulator ctx key initial w bytes quota helperQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,excess|⟨radix,entry,passed,accAt⟩⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
    · exact seen ⟨call,mem,prior,shape,ntt,radix,entry,loaded,entered,passed,accAt⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,entry,loaded,entered,passed,accAt⟩ := seen
  let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2
  let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra h; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl h⟩
  have done := after_monomial_stop call mem w prior shape ntt radix entry entered passed accAt (fun final eq =>
    covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr ⟨radix,entry,final,passed,accAt,eq⟩⟩)
  intro result
  have verdict : result.1 = false ∧ result.2 = before++(monomialRun call entry w).2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,done,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [done],rfl⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  obtain ⟨_,h,v,_⟩ := monomial_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry loaded entered passed accAt
    quota helperQuota single batch cover safe
  rw [verdict.2]
  exact ⟨verdict.1,h,v.trans (Nat.mul_le_mul_right _ (by decide : 64000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
