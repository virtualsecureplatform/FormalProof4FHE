module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalMonomialWorkRisk
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchGate
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsExternalPacketCodec (requestCodec radixCodec monomialCodec switchingCodec decode)
open ConstructedGoldPbsExternalRadixCost (shortRadixBodies radixBodyLogs)
open ConstructedGoldPbsExternalKeySwitchGate (Gate)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

abbrev switchContext {M : Type} (call : Context M) (entry : ConstructedGoldClassicalKeySwitchEntry.Prefix M) :=
  ConstructedGoldClassicalKeySwitchEntry.nativeContext (original call) entry
abbrev switchGateRun {M : Type} (call : Context M) (entry : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (w : World) :=
  (run (ConstructedGoldPbsExternalKeySwitchGate.program (switchContext call entry).front call.single entry.progress.memory) w).run

theorem switch_input_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,monomialCodec,monomialOpeningBytes,switchingCodec,
    NativeLookupRequestWire.tableCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

def switchInputRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix entry final prep, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
        (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧
        (switchGateRun call final w).1 = .ready prep

/-- Cumulative cost through the key switch's public input, also when the first final transform starts. -/
theorem switch_input_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let gate := switchGateRun call final w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
      (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow (before++gate.2) w → (before++gate.2).length ≤ 10*bytes.length+5*fields+body.length+15094 ∧
      (before++gate.2).length ≤ 16*(1+bytes.length) ∧ observationWork (before++gate.2) ≤ 64500000*(1+bytes.length) ∧
      ∀ prep, gate.1 = .ready prep → prep.input.parent.input.length ≤ 3*bytes.length+fields+5386099 ∧
        prep.bound.digits.val = 13 ∧ call.keySwitchProof.ntt.val.length = 14 := by
  intro body before gate fields cover safe
  have left := safe_of_subset safe (List.subset_append_left ..)
  have accSafe := safe_of_subset left (List.subset_append_left ..)
  have details := accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota
    single batch cover accSafe
  have minimum := details.1
  have bodyLimit : body.length ≤ bytes.length/2 := details.2.1
  have prev := monomial_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry loaded entered passed accAt quota helperQuota
    single batch cover left
  let D := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
    (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof
  let B := (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length
  have count : before.length ≤ 10*bytes.length+5*D+body.length+14921 := prev.1
  have volume : observationWork before ≤ 64000000*(1+bytes.length) := prev.2.2.1
  have parent : final.progress.parent.input.length ≤ 3*bytes.length+D+5328256 := prev.2.2.2 final monoAt
  obtain ⟨p,roots,same,bundle,_,_,_,proof,_,one,_⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have disjoint : D+B ≤ bytes.length := by
    dsimp only [D,B]; rw [proof,later.1,later.2.1,later.2.2,←same]; exact switch_input_packet_bytes p
  have cost := ConstructedGoldPbsExternalKeySwitchGate.gate_cost (switchContext call final).front call.bundle
    (ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final) w call.single (one ▸ single) final.progress.memory (bundle ▸ finalQuota)
  obtain ⟨h,v⟩ := cost.2 (safe_of_subset safe (List.subset_append_right ..))
  change gate.2.length ≤ 5*B+173 at h
  change observationWork gate.2 ≤ 10000*(final.progress.parent.input.length+B+57843)+5*B+7182 at v
  rw [List.length_append,join]
  change before.length+gate.2.length ≤ 10*bytes.length+5*(D+B)+body.length+15094 ∧ _
  refine ⟨by omega,by omega,by omega,?_⟩
  intro prep ok
  obtain ⟨moved,digits,children⟩ := cost.1 _ ok
  change prep.input.parent.input.length ≤ final.progress.parent.input.length+B+57843 at moved
  change prep.input.parent.input.length ≤ 3*bytes.length+(D+B)+5386099 ∧ _
  exact ⟨by omega,digits,children⟩

private theorem gate_stopped {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (out : NativeGoldKeySwitchPrefix.Outcome M) (early : ConstructedGoldPbsExternalKeySwitchGate.Early out)
    (stopped : (switchGateRun call final w).1 = .stopped out early) :
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.verification final (.front out),before++(switchGateRun call final w).2) := by
  intro before
  let native := switchContext call final
  have cut := ConstructedGoldPbsExternalKeySwitchGate.split_run native.front call.single call.batch final.progress.memory w
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at cut
  change _ = ((run (ConstructedGoldPbsExternalKeySwitchGate.resume native.front call.single call.batch (switchGateRun call final w).1) w).run.1,
    (switchGateRun call final w).2++_) at cut
  rw [stopped] at cut
  change (run (NativeGoldKeySwitchPrefix.program native.front call.single call.batch final.progress.memory) w).run =
    (out,(switchGateRun call final w).2++[]) at cut
  rw [List.append_nil] at cut
  have stop : NativeGoldKeySwitchProgram.afterPrefix native call.single call.batch out = .pure (.front out) := by
    cases out <;> first | rfl | contradiction
  have ks : (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run =
      (.front out,(switchGateRun call final w).2) := by
    simp only [NativeGoldKeySwitchProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,cut,stop,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
  have mono := monomial_program_run call mem w prior shape ntt radix entry entered passed accAt
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    OracleProgram.run_bind,ObservationReplay.run_bind,mono,monoAt,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial]
  change ((ConstructedGoldClassicalKeySwitchEntry.Outcome.verification final (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.1),
    before++((run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.2++[])) = _
  rw [ks,List.append_nil]

theorem wire_through_switch_input {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬switchInputRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix entry final,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix ∧
      (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
      (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final
  case neg =>
    apply wire_through_monomial ctx key initial w bytes quota helperQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,excess|⟨radix,entry,final,r,a,m⟩⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
    · exact seen ⟨call,mem,prior,shape,ntt,radix,entry,final,loaded,entered,r,a,m⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,entry,final,loaded,entered,r,a,m⟩ := seen
  let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
  let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra excess; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  cases gate : (switchGateRun call final w).1 with
  | ready prep => exact (covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr ⟨radix,entry,final,prep,r,a,m,gate⟩⟩).elim
  | stopped out early =>
    intro result
    have done := gate_stopped call mem w prior shape ntt radix entry final entered r a m out early gate
    have verdict : result.1 = false ∧ result.2 = before++(switchGateRun call final w).2 := by
      dsimp only [result]
      simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,done,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨by simp [done],rfl⟩
    change ¬Slow result.2 w at safe
    rw [verdict.2] at safe
    obtain ⟨_,h,v,_⟩ := switch_input_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m quota helperQuota
      finalQuota single batch cover safe
    rw [verdict.2]
    exact ⟨verdict.1,h,v.trans (Nat.mul_le_mul_right _ (by decide : 64500000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
