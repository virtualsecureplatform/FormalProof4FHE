module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchInputWireCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttCost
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

abbrev switchNttRun {M : Type} (call : Context M) (entry : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (w : World) :=
  (run (NativeGoldKeySwitchPrefix.nttProgram (switchContext call entry).front prep call.batch) w).run

theorem switch_ntt_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,monomialCodec,monomialOpeningBytes,switchingCodec,
    NativeLookupRequestWire.tableCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

def switchNttRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix entry final prep transformed, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
        (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧
        (switchGateRun call final w).1 = .ready prep ∧ (switchNttRun call final prep w).1 = .done transformed

/-- Cumulative cost through all final transforms, including rejection inside any child. -/
theorem switch_ntt_prefix_details {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let gate := switchGateRun call final w
    let transforms := switchNttRun call final prep w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
      (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
      (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow ((before++gate.2)++transforms.2) w → ((before++gate.2)++transforms.2).length ≤ 10*bytes.length+5*fields+body.length+18118 ∧
      ((before++gate.2)++transforms.2).length ≤ 16*(1+bytes.length) ∧ observationWork ((before++gate.2)++transforms.2) ≤ 80000000*(1+bytes.length) ∧
      (253952 ≤ bytes.length → observationWork ((before++gate.2)++transforms.2) ≤ 73000000*(1+bytes.length)) ∧
      ∀ transformed, transforms.1 = .done transformed → transformed.parent.input.length ≤ 3*bytes.length+fields+6266895 := by
  intro body before gate transforms fields cover safe
  let F := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
    (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
    (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length
  let T := (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
  have left := safe_of_subset safe (List.subset_append_left ..)
  have prev := switch_input_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered passed accAt monoAt
    quota helperQuota finalQuota single batch cover left
  have count : (before++gate.2).length ≤ 10*bytes.length+5*F+body.length+15094 := prev.1
  have volume : observationWork (before++gate.2) ≤ 64500000*(1+bytes.length) := prev.2.2.1
  have parent : prep.input.parent.input.length ≤ 3*bytes.length+F+5386099 := (prev.2.2.2 _ ready).1
  obtain ⟨p,roots,same,bundle,_,_,_,proof,_,one,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have disjoint : F+T ≤ bytes.length := by
    dsimp only [F,T]; rw [proof,later.1,later.2.1,later.2.2,←same]; exact switch_ntt_packet_bytes p
  have budget := ConstructedGoldPbsExternalKeySwitchNttCost.transforms_cost (switchContext call final).front call.bundle
    (ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final) call.single call.batch
    (one ▸ single) (many ▸ batch) final.progress.memory w (bundle ▸ finalQuota) prep ready
    (safe_of_subset safe (List.subset_append_right ..))
  change transforms.2.length ≤ 5*T+3024 ∧ observationWork transforms.2 ≤ 280000*(prep.input.parent.input.length+T+880796+90000)+5*T ∧ _ at budget
  have details := accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota single batch
    cover (safe_of_subset (safe_of_subset left (List.subset_append_left ..)) (List.subset_append_left ..))
  have minimum := details.1
  have bodyLimit : body.length ≤ bytes.length/2 := details.2.1
  change _ ≤ 10*bytes.length+5*(F+T)+body.length+18118 ∧ _
  rw [List.length_append,join]
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro enough; omega
  intro finalState completed
  have growth : finalState.parent.input.length ≤ prep.input.parent.input.length+T+880796 := budget.2.2 _ completed
  change _ ≤ 3*bytes.length+(F+T)+6266895
  omega

theorem switch_ntt_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let gate := switchGateRun call final w
    let transforms := switchNttRun call final prep w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
      (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
      (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow ((before++gate.2)++transforms.2) w → ((before++gate.2)++transforms.2).length ≤ 10*bytes.length+5*fields+body.length+18118 ∧
      ((before++gate.2)++transforms.2).length ≤ 16*(1+bytes.length) ∧ observationWork ((before++gate.2)++transforms.2) ≤ 80000000*(1+bytes.length) ∧
      ∀ transformed, transforms.1 = .done transformed → transformed.parent.input.length ≤ 3*bytes.length+fields+6266895 := by
  intro body before gate transforms fields cover safe
  obtain ⟨count,bounded,volume,_,growth⟩ := switch_ntt_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final
    loaded entered passed accAt monoAt prep ready quota helperQuota finalQuota single batch cover safe
  exact ⟨count,bounded,volume,growth⟩

private theorem transforms_stopped {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (old child result) (stopped : (switchNttRun call final prep w).1 = .stopped old child result) :
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.verification final (.front (.ntt prep (.stopped old child result))),(before++(switchGateRun call final w).2)++(switchNttRun call final prep w).2) := by
  intro before
  let native := switchContext call final
  have cut := ConstructedGoldPbsExternalKeySwitchGate.split_run native.front call.single call.batch final.progress.memory w
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at cut
  change _ = ((run (ConstructedGoldPbsExternalKeySwitchGate.resume native.front call.single call.batch (switchGateRun call final w).1) w).run.1,
    (switchGateRun call final w).2++_) at cut
  rw [ready] at cut
  simp only [ConstructedGoldPbsExternalKeySwitchGate.resume,OracleProgram.run_bind,ObservationReplay.run_bind] at cut
  change _ = ((run (NativeGoldKeySwitchPrefix.afterNTT native.front prep call.single (switchNttRun call final prep w).1) w).run.1,
    (switchGateRun call final w).2++((switchNttRun call final prep w).2++_)) at cut
  rw [stopped] at cut
  let out : NativeGoldKeySwitchPrefix.Outcome M := .ntt prep (.stopped old child result)
  change _ = (out,(switchGateRun call final w).2++((switchNttRun call final prep w).2++[])) at cut
  rw [List.append_nil] at cut
  have ks : (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run =
      (.front out,(switchGateRun call final w).2++(switchNttRun call final prep w).2) := by
    simp only [NativeGoldKeySwitchProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,cut,out,
      NativeGoldKeySwitchProgram.afterPrefix,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  have mono := monomial_program_run call mem w prior shape ntt radix entry entered passed accAt
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    OracleProgram.run_bind,ObservationReplay.run_bind,mono,monoAt,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial]
  change ((ConstructedGoldClassicalKeySwitchEntry.Outcome.verification final (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.1),
    before++((run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.2++[])) = _
  simp only [ks,List.append_nil,List.append_assoc,out]

theorem wire_through_switch_ntts {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬switchNttRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix entry final prep,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix ∧
      (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
      (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧ (switchGateRun call final w).1 = .ready prep
  case neg =>
    apply wire_through_switch_input ctx key initial w bytes quota helperQuota finalQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,excess|⟨radix,entry,final,prep,r,a,m,g⟩⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
    · exact seen ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,loaded,entered,r,a,m,g⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,loaded,entered,r,a,m,g⟩ := seen
  let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
  let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra excess; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  cases status : (switchNttRun call final prep w).1 with
  | done transformed =>
    exact (covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr ⟨radix,entry,final,prep,transformed,r,a,m,g,status⟩⟩).elim
  | stopped old child outcome =>
    intro result
    have done := transforms_stopped call mem w prior shape ntt radix entry final entered r a m prep g old child outcome status
    have verdict : result.1 = false ∧ result.2 = (before++(switchGateRun call final w).2)++(switchNttRun call final prep w).2 := by
      dsimp only [result]
      simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,done,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact ⟨by simp [done],rfl⟩
    change ¬Slow result.2 w at safe
    rw [verdict.2] at safe
    obtain ⟨_,h,v,_⟩ := switch_ntt_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m prep g quota helperQuota
      finalQuota single batch cover safe
    rw [verdict.2]
    exact ⟨verdict.1,h,v.trans (Nat.mul_le_mul_right _ (by decide : 80000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
