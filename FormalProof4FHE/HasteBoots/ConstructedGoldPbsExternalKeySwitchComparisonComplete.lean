module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalRadixCost (shortRadixBodies radixBodyLogs shortComparison registeredRun deferredParent)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

/-- Cumulative charge from submission to the end of the final comparison.
The returned parent bound also applies to the extraction handoff. -/
theorem key_comparison_prefix_cost {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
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
    (qh : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalHelper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = []) :
    ∀ (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M),
    let body := radixBodyLogs (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩
    let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
    let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
    let l := NativeGoldRadixProgram.lookupContext rc reached
    (shortRadixBodies (radixCtx call) w 0 2 ⟨ntt.parent,ntt.memory,[]⟩ ∨
      (body.length ≤ bytes.length/2 ∧ observationWork body ≤ 3420000*(1+bytes.length))) →
    full.1 = .lookup reached out → (shortComparison l w ∨ keyBodyAllowance l w bytes.length) →
    ¬Slow (before++full.2) w →
    253952 ≤ bytes.length ∧ (before++full.2).length+5*extractionOpeningBytes call.keySwitchProof.extraction+3971 ≤ 16*(1+bytes.length) ∧ observationWork (before++full.2) ≤ 108000000*(1+bytes.length) ∧
      ∀ p progress result, out.phase = .batches p progress result → (deferredParent result).input.length ≤ 5*bytes.length+8627785 := by
  intro reached out body before full l cover hit allowed safe
  obtain ⟨pre,split,charge⟩ := key_radix_linear_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final
    loaded entered passed accAt monoAt prep ready transformed advanced prod completed rc made quota helperQuota finalQuota single batch cover
  let total := (run (NativeGoldLookupVerification.program l call.single call.batch reached.linear.memory) w).run
  change full.2 = pre++ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 at split
  rw [hit] at split
  change full.2 = pre++total.2 at split
  have sum : before++full.2 = (before++pre)++total.2 := (congrArg (before ++ ·) split).trans (List.append_assoc ..).symm
  rw [sum] at safe ⊢
  obtain ⟨minimum,h,v,bound⟩ := charge (safe_of_subset safe (List.subset_append_left ..))
  let O := keyComparisonOpeningBytes rc.proof
  change (before++pre).length+5*O+5*extractionOpeningBytes call.keySwitchProof.extraction ≤ 15*bytes.length+bytes.length/2+23060 at h
  change observationWork (before++pre) ≤ 91000000*(1+bytes.length) at v
  have parent : l.parent.input.length ≤ 4*bytes.length+6739138 := bound reached out hit
  obtain ⟨roles,one⟩ := key_lookup_inputs ctx key initial w bytes call mem final loaded prep ready transformed advanced prod completed rc made
  have paid := allowed.elim (short_key_body rc call.bundle roles one call.single call.batch prod.progress.memory w reached out hit _ minimum parent) id
  obtain ⟨p,roots,same,bundle,_,_,_,_,_,quiet,many⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have cost := ConstructedGoldPbsExternalKeySwitchComparisonCost.lookup_cost rc call.bundle roles one call.single call.batch prod.progress.memory w
    reached out hit (bundle ▸ finalQuota) (bundle ▸ qh) (quiet ▸ single) (many ▸ batch)
  let helperBytes := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
  let sourceBytes := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
  let cap := l.parent.input.length+helperBytes+sourceBytes+1888647
  have openings : helperBytes+sourceBytes = O := rfl
  change (registeredRun l w).2.length ≤ bytes.length/4 ∧ observationWork (registeredRun l w).2 ≤ 1000000*(1+bytes.length) at paid
  obtain ⟨localH,localV⟩ := cost.2 (safe_of_subset safe (List.subset_append_right ..))
  change total.2.length ≤ (registeredRun l w).2.length+5*O+587 at localH
  change observationWork total.2 ≤ observationWork (registeredRun l w).2+393760*(cap+25291)+5*O+13851 at localV
  have fields : O ≤ bytes.length := by
    have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
    have payload := (NativeGoldKeySwitchProgram.radixContext_spec _ _ _ made).2.2.2.2.2.2.2
    change rc.proof = call.keySwitchProof.decomposition at payload
    have room := key_comparison_packet_bytes p
    dsimp only [O]; rw [payload,later.2.2,←same]; omega
  have limit : cap ≤ 5*bytes.length+8627785 := by dsimp only [cap]; omega
  rw [List.length_append,join]
  exact ⟨minimum,by omega,by omega,fun p progress result phase => (cost.1 p progress result phase).trans limit⟩

abbrev keyComparisonRemainder {M : Type} :=
  @keyComparisonRemainderAt M (fun _ _ out => NativeGoldRadixProgram.completion out ≠ none)

theorem wire_through_key_comparison {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (qh : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalHelper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬keyComparisonRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.1 = false ∧ result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases old : keyRadixLinearRemainder ctx key initial w bytes
  case neg => exact wire_through_key_radix_linear ctx key initial w bytes quota helperQuota finalQuota single batch old safe
  obtain ⟨call,mem,prior,shape,ntt,loaded,entered,excess|seen⟩ := old
  · exact (covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩).elim
  obtain ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit⟩ := seen
  let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
  let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
  let l := NativeGoldRadixProgram.lookupContext rc reached
  have cut : ¬(NativeGoldRadixProgram.completion out ≠ none ∨ ¬(shortComparison l w ∨ keyBodyAllowance l w bytes.length)) :=
    fun beyond => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr
      ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit,beyond⟩⟩
  have cover := fun excess => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  have stop := not_not.mp (not_or.mp cut).1
  intro result
  have verdict := key_lookup_stopped ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m
    prep g transformed t prod c rc made reached out hit stop
  change result.1 = false ∧ result.2 = before++full.2 at verdict
  change ¬Slow result.2 w at safe
  rw [verdict.2] at safe ⊢
  have cost := key_comparison_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m
    prep g transformed t prod c rc made quota helperQuota finalQuota qh single batch reached out (not_not.mp cover) hit
    (not_not.mp (not_or.mp cut).2) safe
  have budget : (before++full.2).length+5*extractionOpeningBytes call.keySwitchProof.extraction+3971 ≤ 16*(1+bytes.length) := cost.2.1
  exact ⟨verdict.1,by omega,cost.2.2.1.trans (Nat.mul_le_mul_right _ (by decide : 108000000 ≤ 112000000))⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
