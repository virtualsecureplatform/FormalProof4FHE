module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixPreparation
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttMinimum
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalNttLoopCost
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

def extractionOpeningBytes (x : NativeGoldKeySwitchWire.Extraction) := (NativeGoldPcsOpening.codec.encode x.opening).length
def extractionZeroBytes (x : NativeGoldKeySwitchWire.Extraction) := (NativeGoldPackedZeroWire.instanceCodec.encode x.zero).length

theorem key_radix_extraction_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      openingBytes p.switching.product+zeroBytes p.switching.product+
      (radixCodec.encode p.switching.decomposition).length+extractionOpeningBytes p.switching.extraction+extractionZeroBytes p.switching.extraction ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    ConstructedGoldPbsExternalPacketCodec.extractionCodec,extractionOpeningBytes,extractionZeroBytes,NativeGoldAccumulatorWire.proofCodec,NativeGoldAccumulatorWire.proofEquiv,monomialCodec,monomialOpeningBytes,switchingCodec,
    ConstructedGoldPbsExternalPacketCodec.relationCodec,openingBytes,zeroBytes,NativeGoldPackedZeroWire.firstCodec,
    NativeLookupRequestWire.tableCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  rw [show NativeGoldPackedZeroWire.rowCodec.encode = NativeLookupRequestWire.rowCodec.encode from rfl]
  omega

theorem key_radix_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      openingBytes p.switching.product+zeroBytes p.switching.product+
      (radixCodec.encode p.switching.decomposition).length ≤ (requestCodec.encode p).length := by
  have room := key_radix_extraction_packet_bytes p
  omega

def keyComparisonOpeningBytes (p : NativeGoldRadixProgram.Proof) :=
  (p.comparisons.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length+
    (p.comparisons.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length

theorem key_comparison_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      openingBytes p.switching.product+ConstructedGoldPbsExternalRadixCost.linearProofBytes p.switching.decomposition+keyComparisonOpeningBytes p.switching.decomposition+
      extractionOpeningBytes p.switching.extraction+extractionZeroBytes p.switching.extraction ≤ (requestCodec.encode p).length := by
  have allBytes := key_radix_extraction_packet_bytes p
  have lin : ConstructedGoldPbsExternalRadixCost.linearProofBytes p.switching.decomposition+keyComparisonOpeningBytes p.switching.decomposition ≤
      (radixCodec.encode p.switching.decomposition).length := by
    simp only [keyComparisonOpeningBytes,SharedProofByteCodec.encode,NativePrefixCodec.vector,ConstructedGoldPbsExternalRadixCost.linearProofBytes,radixCodec,NativePrefixCodec.transport,
      NativePrefixCodec.product,Equiv.coe_fn_symm_mk,List.length_append]; omega
  omega

theorem key_linear_packet_bytes (p : Packet Unit) :
    (p.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
      (p.accumulator.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+
      monomialOpeningBytes p.monomial+(NativeGoldPcsOpening.codec.encode p.switching.inputOpening).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      openingBytes p.switching.product+ConstructedGoldPbsExternalRadixCost.linearProofBytes p.switching.decomposition ≤
      (requestCodec.encode p).length := by
  have room := key_comparison_packet_bytes p
  omega

abbrev keyProductPrefixLog {M : Type} (call : Context M) (mem : M) (w : World) (prior shape ntt radix)
    (entry : ConstructedGoldClassicalMonomialEntry.Prefix M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (transformed : NativeGoldPbsNttLoop.Progress M) :=
  ((((nttRun call mem w).2++(radixRun call ntt w).2++(accumulatorRun call prior shape ntt radix w).2++(monomialRun call entry w).2)++
    (switchGateRun call final w).2)++(switchNttRun call final prep w).2)++(keyProductRun call final prep transformed w).2

/-- The fourteen completed final transforms have two four-lane tables of length
1,024 each. Read the shape and root counts from the executed native prefix. -/
theorem final_transform_bytes {M : Type} (ctx : NativeGoldKeySwitchPrefix.Context) (b : ClassicalGoldRoleBundle.Bundle)
    (i : ConstructedGoldPbsExternalKeySwitchBindingCost.Inputs b ctx.input)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (prod : NativeGoldKeySwitchProgram.Product M)
    (executed : (run (NativeGoldKeySwitchPrefix.program ctx single batch mem) w).run.1 = prod.outcome) :
    114688 ≤ (ctx.input.proof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length := by
  have o := NativeGoldKeySwitchPrefix.program_origin ctx single batch mem w prod.front prod.ntt prod.context _ executed
  have digits := (ConstructedGoldPbsExternalKeySwitchBindingCost.binding_growth b ctx.input i ctx.parent w prod.front.bound o.bound).1
  have checked := NativeGoldKeySwitchBindingFrames.checked_counts _ _ _ _ o.bound
  have nttCount := NativeGoldKeySwitchWire.nttCounts_spec _ _ o.counts
  have link := NativeGoldKeySwitchPrefix.links_origin _ _ _ _ _ _ _ o.links
  have dims := NativeGoldNttRelationWire.construct_spec _ _ _ _ link.2.2.2.2.2
  have role : ctx.input.parameters 0 = ClassicalGoldRoleBundle.parameters b .finalInput := i.roles 0
  have width : prod.front.shape.width.val = 4 := dims.2.1 ▸ role ▸ (ClassicalGoldRoleBundle.stage_geometry b .finalInput).2.1
  let items := NativeGoldKeySwitchWire.nttItems ctx.input
  have number : items.length = 14 := by
    simp only [items,NativeGoldKeySwitchWire.nttItems,NativeGoldKeySwitchWire.sources,NativeGoldKeySwitchWire.evaluations,
      NativeGoldPbsParameters.publicSources,List.length_zip,List.length_map,checked.2.2.2.1,checked.2.2.2.2.1,nttCount,digits,Nat.min_self]
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables prod.front.shape ctx.fieldFuel batch ctx.workerFuel 0 items
    ⟨prod.front.input.parent,prod.front.input.memory,[]⟩ w
  have size := ConstructedGoldPbsExternalNttLoopCost.completed_tables trace (dims.1 ▸ i.polynomial) width prod.ntt o.transformed
  rw [number] at size
  exact size.trans (ConstructedGoldPbsExternalNttLoopCost.item_sum _ _)

theorem transform_packet_bytes (p : Packet Unit) :
    (p.proof.payload.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+
      (p.switching.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length ≤ (requestCodec.encode p).length := by
  simp only [requestCodec,ConstructedGoldPbsExternalPacketCodec.proofCodec,ConstructedGoldPbsExternalPacketCodec.headerCodec,
    switchingCodec,NativePrefixCodec.transport,NativePrefixCodec.product,Equiv.coe_fn_symm_mk,NativePrefixCodec.vector,List.length_append]
  omega

theorem key_radix_linear_prefix_details {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed)
    (prod : NativeGoldKeySwitchProgram.Product M) (completed : (keyProductRun call final prep transformed w).1 = prod.outcome)
    (rc : NativeGoldRadixProgram.Context) (made : NativeGoldKeySwitchProgram.radixContext (switchContext call final) prod = some rc)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
    let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ∃ pre, full.2 = pre ++ ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 ∧
      (¬Slow (before++pre) w → 253952 ≤ bytes.length ∧
        (before++pre).length+5*keyComparisonOpeningBytes rc.proof+5*extractionOpeningBytes call.keySwitchProof.extraction ≤ 15*bytes.length+bytes.length/2+23060 ∧
        observationWork (before++pre) ≤ 91000000*(1+bytes.length) ∧ ∀ reached out, full.1 = .lookup reached out →
          reached.linear.parent.input.length ≤ 4*bytes.length+6739138) := by
  intro body before full cover
  obtain ⟨p,roots,same,bundle,_,_,_,proof,_,one,_⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have native := key_product_native_run call final prep ready transformed advanced
  have executed := (congrArg Prod.fst native).trans completed
  have inputs := ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final
  have sources := ConstructedGoldPbsExternalKeySwitchRadixPreparation.reached_sources call.bundle (switchContext call final)
    inputs call.single call.batch final.progress.memory w prod rc executed made
  have handoff := NativeGoldKeySwitchProgram.radixContext_spec _ _ _ made
  have parent := handoff.2.2.2.2.2.2.1
  have payload : rc.proof = call.keySwitchProof.decomposition := handoff.2.2.2.2.2.2.2
  obtain ⟨pre,split,priced⟩ := ConstructedGoldPbsExternalKeySwitchRadixPreparation.before_lookup call.bundle rc sources w
    (bundle ▸ finalQuota) call.single (one ▸ single) call.batch prod.progress.memory
  refine ⟨pre,split,?_⟩
  intro safe
  have first := safe_of_subset safe (List.subset_append_left ..)
  have prev := key_product_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered passed accAt monoAt
    prep ready transformed advanced quota helperQuota finalQuota single batch cover first
  let F := (call.proof.payload.decomposition.val.flatMap radixCodec.encode).length+
    (call.accumulatorProof.openings.val.flatMap NativeGoldBatchOpening.codec.encode).length+monomialOpeningBytes call.monomialProof+
    (NativeGoldPcsOpening.codec.encode call.keySwitchProof.inputOpening).length+
    (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length+openingBytes call.keySwitchProof.product
  let B := ConstructedGoldPbsExternalRadixCost.linearProofBytes rc.proof
  have disjoint : F+B+keyComparisonOpeningBytes rc.proof+extractionOpeningBytes call.keySwitchProof.extraction+extractionZeroBytes call.keySwitchProof.extraction ≤ bytes.length := by
    dsimp only [F,B]; rw [payload,proof,later.1,later.2.1,later.2.2,←same]; exact key_comparison_packet_bytes p
  have h : before.length ≤ 10*bytes.length+5*F+body.length+22480 := prev.1
  have v : 253952 ≤ bytes.length → observationWork before ≤ 82000000*(1+bytes.length) := prev.2.2.2.1
  have growth : rc.parent.input.length ≤ 3*bytes.length+F+6502802 := parent ▸ prev.2.2.2.2 prod completed
  obtain ⟨hh,vv⟩ := priced (safe_of_subset safe (List.subset_append_right ..))
  change pre.length ≤ 5*B+580 at hh
  change observationWork pre ≤ 276000*(rc.parent.input.length+B+236338)+5*B at vv
  have accSafe := safe_of_subset (safe_of_subset (safe_of_subset (safe_of_subset first
    (List.subset_append_left ..)) (List.subset_append_left ..)) (List.subset_append_left ..)) (List.subset_append_left ..)
  have details := accumulator_prefix_details ctx key initial w bytes call mem prior shape ntt radix loaded entered passed quota helperQuota single batch cover accSafe
  have initialTables := ConstructedGoldPbsExternalNttLoopCost.handoff_tables_minimum (radixCtx call).ntt mem w prior shape ntt entered
  change 139264 ≤ (call.proof.payload.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length at initialTables
  have finalTables := final_transform_bytes (switchContext call final).front call.bundle inputs call.single call.batch final.progress.memory w prod executed
  change 114688 ≤ (call.keySwitchProof.ntt.val.flatMap NativeGoldNttRelationWire.proofCodec.encode).length at finalTables
  rw [proof] at initialTables
  rw [later.2.2] at finalTables
  have paidTransforms := transform_packet_bytes p
  rw [same] at paidTransforms
  have minimum : 253952 ≤ bytes.length := by omega
  have previousVolume := v minimum
  have allowance : body.length ≤ bytes.length/2 := details.2.1
  rw [List.length_append,join]
  refine ⟨minimum,by omega,by omega,?_⟩
  intro reached out ran
  have price := ConstructedGoldPbsExternalKeySwitchRadixPreparation.lookup_parent call.bundle rc sources w
    (bundle ▸ finalQuota) call.single (one ▸ single) call.batch prod.progress.memory reached out ran
  change reached.linear.parent.input.length ≤ rc.parent.input.length+B+236336 at price
  omega

theorem key_radix_linear_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (passed : (radixRun call ntt w).1 = .done radix)
    (accAt : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (monoAt : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (ready : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (advanced : (switchNttRun call final prep w).1 = .done transformed)
    (prod : NativeGoldKeySwitchProgram.Product M) (completed : (keyProductRun call final prep transformed w).1 = prod.outcome)
    (rc : NativeGoldRadixProgram.Context) (made : NativeGoldKeySwitchProgram.radixContext (switchContext call final) prod = some rc)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
    let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    ∃ pre, full.2 = pre ++ ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 ∧
      (¬Slow (before++pre) w → (before++pre).length ≤ 16*(1+bytes.length) ∧
        observationWork (before++pre) ≤ 104000000*(1+bytes.length)) := by
  intro body before full cover
  obtain ⟨pre,split,price⟩ := key_radix_linear_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final
    loaded entered passed accAt monoAt prep ready transformed advanced prod completed rc made quota helperQuota finalQuota single batch cover
  refine ⟨pre,split,?_⟩
  intro safe
  obtain ⟨minimum,h,v,_⟩ := price safe
  change (before++pre).length+5*keyComparisonOpeningBytes rc.proof+5*extractionOpeningBytes call.keySwitchProof.extraction ≤ 15*bytes.length+bytes.length/2+23060 at h
  exact ⟨by omega,v.trans (Nat.mul_le_mul_right _ (by decide : 91000000 ≤ 104000000))⟩

def keyRadixLinearRemainder {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
  ∃ call mem prior shape ntt,
    ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
    (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧
    let rc := radixCtx call
    let body := radixBodyLogs rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    (¬(shortRadixBodies rc w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
        (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)))) ∨
      ∃ radix entry final prep transformed prod rc reached result, (radixRun call ntt w).1 = .done radix ∧
        (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
        (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧
        (switchGateRun call final w).1 = .ready prep ∧ (switchNttRun call final prep w).1 = .done transformed ∧
        (keyProductRun call final prep transformed w).1 = NativeGoldKeySwitchProgram.Product.outcome prod ∧
        NativeGoldKeySwitchProgram.radixContext (switchContext call final) prod = some rc ∧
        (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run.1 = .lookup reached result

theorem wire_through_key_radix_linear {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬keyRadixLinearRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases seen : ∃ call mem prior shape ntt radix entry final prep transformed prod,
      ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem) ∧
      (nttRun call mem w).1 = .verification prior shape (.done ntt) ∧ (radixRun call ntt w).1 = .done radix ∧
      (accumulatorRun call prior shape ntt radix w).1 = ConstructedGoldClassicalMonomialEntry.Prefix.outcome entry ∧
      (monomialRun call entry w).1 = ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome final ∧ (switchGateRun call final w).1 = .ready prep ∧
      (switchNttRun call final prep w).1 = .done transformed ∧
      (keyProductRun call final prep transformed w).1 = NativeGoldKeySwitchProgram.Product.outcome prod
  case neg =>
    apply wire_through_key_product ctx key initial w bytes quota helperQuota finalQuota single batch _ safe
    rintro ⟨call,mem,prior,shape,ntt,loaded,entered,excess|⟨radix,entry,final,prep,transformed,prod,r,a,m,g,t,c⟩⟩
    · exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
    · exact seen ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,transformed,prod,loaded,entered,r,a,m,g,t,c⟩
  obtain ⟨call,mem,prior,shape,ntt,radix,entry,final,prep,transformed,prod,loaded,entered,r,a,m,g,t,c⟩ := seen
  let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
  let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
  have cover : shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length)) := by
    by_contra excess; exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  let native := switchContext call final
  let rest := (run (NativeGoldKeySwitchProgram.afterPrefix native call.single call.batch prod.outcome) w).run
  have total := product_program_run call mem w prior shape ntt radix entry final entered r a m prep g transformed t
  change (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
    (.verification final (run (NativeGoldKeySwitchProgram.afterPrefix native call.single call.batch
      (keyProductRun call final prep transformed w).1) w).run.1,before++(run (NativeGoldKeySwitchProgram.afterPrefix native
        call.single call.batch (keyProductRun call final prep transformed w).1) w).run.2) at total
  rw [c] at total
  change (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run = (.verification final rest.1,before++rest.2) at total
  intro result
  have stopped (verdict : ∀ reached out, rest.1 ≠ .verification reached out) :
      result.1 = false ∧ result.2 = before++rest.2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,total,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    refine ⟨?_,True.intro⟩
    simp only [decide_eq_false_iff_not]
    rintro ⟨_,_,_,p',reached,work,progress,eq⟩
    rw [total] at eq
    exact verdict reached _ (ConstructedGoldClassicalKeySwitchEntry.Outcome.verification.inj eq).2
  change ¬Slow result.2 w at safe
  cases made : NativeGoldKeySwitchProgram.radixContext native prod with
  | none =>
    have done : rest = (.radixUnavailable prod,[]) := by
      simp only [rest,NativeGoldKeySwitchProgram.Product.outcome,NativeGoldKeySwitchProgram.afterPrefix,made,run,CanonicalTranscriptSampler.run_pure]
    obtain ⟨reject,log⟩ := stopped (by rw [done]; intro reached out h; cases h)
    rw [done,List.append_nil] at log
    rw [log] at safe ⊢
    obtain ⟨_,h,v,_⟩ := key_product_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m
      prep g transformed t quota helperQuota finalQuota single batch cover safe
    exact ⟨reject,h,v.trans (Nat.mul_le_mul_right _ (by decide : 95000000 ≤ 112000000))⟩
  | some rc =>
    let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
    have closed : (∀ reached out, full.1 ≠ .lookup reached out) := by
      intro reached out hit
      exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr
        ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit⟩⟩
    have tail : NativeGoldKeySwitchProgram.afterRadix native prod rc call.single full.1 = .pure (.radixStopped prod rc full.1) ∧
        ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 = [] := by
      cases eq : full.1 <;> try exact ⟨rfl,rfl⟩
      exact (closed _ _ eq).elim
    have done : rest = (.radixStopped prod rc full.1,full.2) := by
      dsimp only [rest]
      simp only [NativeGoldKeySwitchProgram.Product.outcome,NativeGoldKeySwitchProgram.afterPrefix,made,OracleProgram.run_bind,ObservationReplay.run_bind]
      change ((run (NativeGoldKeySwitchProgram.afterRadix native prod rc call.single full.1) w).run.1,
        full.2++(run (NativeGoldKeySwitchProgram.afterRadix native prod rc call.single full.1) w).run.2) = _
      rw [tail.1]
      simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    obtain ⟨reject,log⟩ := stopped (by rw [done]; intro reached out h; cases h)
    obtain ⟨pre,split,price⟩ := key_radix_linear_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final
      loaded entered r a m prep g transformed t prod c rc made quota helperQuota finalQuota single batch cover
    change full.2 = pre++ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 at split
    rw [tail.2,List.append_nil] at split
    rw [done] at log
    change result.2 = before++full.2 at log
    rw [split] at log
    rw [log] at safe ⊢
    obtain ⟨h,v⟩ := price safe
    exact ⟨reject,h,v.trans (Nat.mul_le_mul_right _ (by decide : 104000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
