module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchNttWireCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductCost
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

open ConstructedGoldPbsExternalKeySwitchProductOpenings (openingBytes)
open ConstructedGoldPbsExternalKeySwitchProductCost (zeroBytes)

abbrev keyProductRun {M : Type} (call : Context M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ntt : NativeGoldPbsNttLoop.Progress M) (w : World) :=
  (run (NativeGoldKeySwitchPrefix.afterNTT (switchContext call final).front prep call.single (.done ntt)) w).run

theorem key_product_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      openingBytes p.switching.product+zeroBytes p.switching.product ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,monomialCodec,monomialOpeningBytes,switchingCodec,
    ConstructedGoldPbsExternalPacketCodec.relationCodec,openingBytes,zeroBytes,NativeGoldPackedZeroWire.firstCodec,
    NativeLookupRequestWire.tableCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  rw [show NativeGoldPackedZeroWire.rowCodec.encode = NativeLookupRequestWire.rowCodec.encode from rfl]
  omega

def keyProductRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix entry final prep transformed prod, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
        (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧
        (switchGateRun call final w).1 = .ready prep ∧ (switchNttRun call final prep w).1 = .done transformed ∧
        (keyProductRun call final prep transformed w).1 = NativeGoldKeySwitchProgram.Product.outcome prod

/-- Cumulative cost through the final key product, including rejection at its last opening. -/
theorem key_product_prefix_details {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let gate := switchGateRun call final w
    let transforms := switchNttRun call final prep w
    let product := keyProductRun call final prep transformed w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
      (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
      (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+openingBytes call.keySwitchProof.product
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow (((before++gate.2)++transforms.2)++product.2) w → (((before++gate.2)++transforms.2)++product.2).length ≤ 10*bytes.length+5*fields+body.length+22480 ∧
      (((before++gate.2)++transforms.2)++product.2).length ≤ 16*(1+bytes.length) ∧ observationWork (((before++gate.2)++transforms.2)++product.2) ≤ 95000000*(1+bytes.length) ∧
      (253952 ≤ bytes.length → observationWork (((before++gate.2)++transforms.2)++product.2) ≤ 82000000*(1+bytes.length)) ∧
      ∀ prod : NativeGoldKeySwitchProgram.Product M, product.1 = prod.outcome → prod.progress.parent.input.length ≤ 3*bytes.length+fields+6502802 := by
  intro body before gate transforms product fields cover safe
  let F := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
    (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
    (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
    (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length
  let B := openingBytes call.keySwitchProof.product
  let Z := zeroBytes call.keySwitchProof.product
  have left := safe_of_subset safe (List.subset_append_left ..)
  have prev := switch_ntt_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered passed accAt monoAt
    prep ready quota helperQuota finalQuota single batch cover left
  have count : ((before++gate.2)++transforms.2).length ≤ 10*bytes.length+5*F+body.length+18118 := prev.1
  have volume : observationWork ((before++gate.2)++transforms.2) ≤ 80000000*(1+bytes.length) := prev.2.2.1
  have tighter : 253952 ≤ bytes.length → observationWork ((before++gate.2)++transforms.2) ≤ 73000000*(1+bytes.length) := prev.2.2.2.1
  have parent : transformed.parent.input.length ≤ 3*bytes.length+F+6266895 := prev.2.2.2.2 _ advanced
  obtain ⟨p,roots,same,bundle,_,_,_,proof,_,one,_⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have disjoint : F+B+Z ≤ bytes.length := by
    dsimp only [F,B,Z]; rw [proof,later.1,later.2.1,later.2.2,←same]; exact key_product_packet_bytes p
  have price := ConstructedGoldPbsExternalKeySwitchProductCost.after_ntt_cost (switchContext call final).front call.bundle
    (ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final) call.single (one ▸ single) final.progress.memory w
    (bundle ▸ finalQuota) prep ready transformed
  obtain ⟨h,v⟩ := price.2 (safe_of_subset safe (List.subset_append_right ..))
  change product.2.length ≤ 5*B+4362 at h
  change observationWork product.2 ≤ 270000*(transformed.parent.input.length+B+235907+14000)+180000*Z+5*B at v
  have accSafe := safe_of_subset (safe_of_subset (safe_of_subset left (List.subset_append_left ..)) (List.subset_append_left ..)) (List.subset_append_left ..)
  have details := accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota single batch cover accSafe
  have minimum := details.1
  have bodyLimit : body.length ≤ bytes.length/2 := details.2.1
  change _ ≤ 10*bytes.length+5*(F+B)+body.length+22480 ∧ _
  rw [List.length_append,join]
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro enough; have earlier := tighter enough; omega
  intro prod done
  have growth : prod.progress.parent.input.length ≤ transformed.parent.input.length+B+235907 := price.1 _ done
  change _ ≤ 3*bytes.length+(F+B)+6502802
  omega

theorem key_product_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let gate := switchGateRun call final w
    let transforms := switchNttRun call final prep w
    let product := keyProductRun call final prep transformed w
    let fields := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
      (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
      (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+openingBytes call.keySwitchProof.product
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ¬Slow (((before++gate.2)++transforms.2)++product.2) w → (((before++gate.2)++transforms.2)++product.2).length ≤ 10*bytes.length+5*fields+body.length+22480 ∧
      (((before++gate.2)++transforms.2)++product.2).length ≤ 16*(1+bytes.length) ∧ observationWork (((before++gate.2)++transforms.2)++product.2) ≤ 95000000*(1+bytes.length) ∧
      ∀ prod : NativeGoldKeySwitchProgram.Product M, product.1 = prod.outcome → prod.progress.parent.input.length ≤ 3*bytes.length+fields+6502802 := by
  intro body before gate transforms product fields cover safe
  obtain ⟨count,bounded,volume,_,growth⟩ := key_product_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final
    loaded entered passed accAt monoAt prep ready transformed advanced quota helperQuota finalQuota single batch cover safe
  exact ⟨count,bounded,volume,growth⟩

theorem key_product_native_run {M : Type} (call : Context M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) {w : World} (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed) :
    let native := switchContext call final
    let product := keyProductRun call final prep transformed w
    (run (NativeGoldKeySwitchPrefix.program native.front call.single call.batch final.progress.memory) w).run =
      (product.1,(switchGateRun call final w).2++((switchNttRun call final prep w).2++product.2)) := by
  intro native product
  have cut := ConstructedGoldPbsExternalKeySwitchGate.split_run native.front call.single call.batch final.progress.memory w
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at cut
  change _ = ((run (ConstructedGoldPbsExternalKeySwitchGate.resume native.front call.single call.batch (switchGateRun call final w).1) w).run.1,
    (switchGateRun call final w).2++_) at cut
  rw [ready] at cut
  simp only [ConstructedGoldPbsExternalKeySwitchGate.resume,OracleProgram.run_bind,ObservationReplay.run_bind] at cut
  change _ = ((run (NativeGoldKeySwitchPrefix.afterNTT native.front prep call.single (switchNttRun call final prep w).1) w).run.1,
    (switchGateRun call final w).2++((switchNttRun call final prep w).2++_)) at cut
  rw [advanced] at cut
  change _ = (product.1,(switchGateRun call final w).2++((switchNttRun call final prep w).2++product.2)) at cut
  exact cut

theorem product_program_run {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed) :
    let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
    let product := keyProductRun call final prep transformed w
    let rest := (run (NativeGoldKeySwitchProgram.afterPrefix (switchContext call final) call.single call.batch product.1) w).run
    (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
      (.verification final rest.1,((((before++(switchGateRun call final w).2)++(switchNttRun call final prep w).2)++product.2)++rest.2)) := by
  intro before product rest
  let native := switchContext call final
  have cut := key_product_native_run call final prep ready transformed advanced
  change (run (NativeGoldKeySwitchPrefix.program native.front call.single call.batch final.progress.memory) w).run =
    (product.1,(switchGateRun call final w).2++((switchNttRun call final prep w).2++product.2)) at cut
  have ks : (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run =
      (rest.1,((switchGateRun call final w).2++((switchNttRun call final prep w).2++product.2))++rest.2) := by
    simp only [NativeGoldKeySwitchProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,cut]
    rfl
  have mono := monomial_program_run call mem w prior shape ntt radix entry entered passed accAt
  simp only [ConstructedGoldClassicalStandardEntry.program,ConstructedGoldClassicalKeySwitchEntry.program,
    OracleProgram.run_bind,ObservationReplay.run_bind,mono,monoAt,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial]
  change ((ConstructedGoldClassicalKeySwitchEntry.Outcome.verification final (run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.1),
    before++((run (NativeGoldKeySwitchProgram.program native call.single call.batch final.progress.memory) w).run.2++[])) = _
  simp only [ks,List.append_nil,List.append_assoc]

theorem wire_through_key_product {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬keyProductRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix entry final prep transformed,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix ∧
      (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
      (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧ (switchGateRun call final w).1 = .ready prep ∧
      (switchNttRun call final prep w).1 = .done transformed
  case neg =>
    apply wire_through_switch_ntts ctx key initial w bytes quota helperQuota finalQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,excess|⟨radix,entry,final,prep,transformed,r,a,m,g,t⟩⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
    · exact seen ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,transformed,loaded,entered,r,a,m,g,t⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,transformed,loaded,entered,r,a,m,g,t⟩ := seen
  let before := (nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2
  let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra excess; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  let product := keyProductRun call final prep transformed w
  have noProduct (prod : NativeGoldKeySwitchProgram.Product M) : product.1 ≠ prod.outcome :=
    fun completed => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr ⟨radix,entry,final,prep,transformed,prod,r,a,m,g,t,completed⟩⟩
  have stop : NativeGoldKeySwitchProgram.afterPrefix (switchContext call final) call.single call.batch product.1 = .pure (.front product.1) := by
    unfold NativeGoldKeySwitchProgram.afterPrefix
    split
    next p nt rel pr machine claim q parent progress eq =>
      exact (noProduct ⟨p,nt,rel,pr,machine,claim,q,parent,progress⟩ eq).elim
    next => rfl
  have done := product_program_run call mem w prior shape ntt radix entry final entered r a m prep g transformed t
  change _ = (ConstructedGoldClassicalKeySwitchEntry.Outcome.verification final (run (NativeGoldKeySwitchProgram.afterPrefix (switchContext call final) call.single call.batch product.1) w).run.1,_) at done
  rw [stop] at done
  simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil] at done
  intro result
  have verdict : result.1 = false ∧ result.2 = (((before++(switchGateRun call final w).2)++(switchNttRun call final prep w).2)++product.2) := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,done,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ⟨by simp [done],rfl⟩
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe
  obtain ⟨_,h,v,_⟩ := key_product_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m prep g transformed t
    quota helperQuota finalQuota single batch cover safe
  rw [verdict.2]
  exact ⟨verdict.1,h,v.trans (Nat.mul_le_mul_right _ (by decide : 95000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
