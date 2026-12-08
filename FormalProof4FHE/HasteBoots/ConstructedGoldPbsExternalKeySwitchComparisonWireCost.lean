module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonBody
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHadamardWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalRadixCost (shortRadixBodies radixBodyLogs registeredRun shortComparison closed_protocol_extra)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

def keyBodyAllowance {B : Type} (l : NativeGoldHelperVerification.Context B) (w : World) (b : ℕ) : Prop :=
  (registeredRun l w).2.length ≤ b/4 ∧ observationWork (registeredRun l w).2 ≤ 1000000*(1+b)

theorem short_key_body {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : ClassicalGoldRoleBundle.Bundle)
    (roles : ConstructedGoldPbsExternalKeySwitchRadixPreparation.Sources bundle ctx.input)
    (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (b : ℕ) (minimum : 253952 ≤ b) (parent : reached.linear.parent.input.length ≤ 4*b+6739138) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    shortComparison l w → keyBodyAllowance l w b := by
  intro l short
  let check := fun f g t => (run (NativeRegisteredLookup.protocol NativeGoldBlockCode.description.row l.registry l.helper l.parent
    l.requests l.proof f g t) w).run
  have low (f g t : ℕ) (hf : f ≤ 1024) (hg : g ≤ 8192) (ht : t ≤ 512) :
      (check f g t).2.length ≤ b/4 ∧ observationWork (check f g t).2 ≤ 1000000*(1+b) := by
    have cost := (ConstructedGoldPbsExternalKeySwitchComparisonBody.protocol_cost ctx bundle roles one single batch mem w reached out ran f g t).1
    let init := 4096+1470*f+760*g
    let key := 4608+1470*f+760*g+8192*t
    change (check f g t).2.length ≤ 90+(4*f+3*g)+3*t ∧ observationWork (check f g t).2 ≤
      6*l.parent.input.length+285578+(4*f+3*g)*init+3*t*(key+2)+2*key at cost
    change l.parent.input.length ≤ 4*b+6739138 at parent
    have ci : init ≤ 7735296 := by dsimp only [init]; omega
    have ck : key ≤ 11930112 := by dsimp only [key]; omega
    have pre := Nat.mul_le_mul (show 4*f+3*g ≤ 28672 by omega) ci
    have tail := Nat.mul_le_mul (show 3*t ≤ 1536 by omega) (show key+2 ≤ 11930114 by omega)
    exact ⟨by omega,by omega⟩
  change (check l.lookupFuel l.equalityFuel l.scalarFuel).2.length ≤ _ ∧ observationWork (check l.lookupFuel l.equalityFuel l.scalarFuel).2 ≤ _
  rcases short with ⟨hf,hg,ht⟩ | ⟨f,g,t,hf,hg,ht,lf,lg,lt,r,closed⟩
  · exact low _ _ _ hf hg ht
  · have same := closed_protocol_extra _ _ _ _ _ _ f g t (l.lookupFuel-f) (l.equalityFuel-g) (l.scalarFuel-t) w r closed
    change check (f+(l.lookupFuel-f)) (g+(l.equalityFuel-g)) (t+(l.scalarFuel-t)) = check f g t at same
    rw [show f+(l.lookupFuel-f) = l.lookupFuel by omega, show g+(l.equalityFuel-g) = l.equalityFuel by omega,
      show t+(l.scalarFuel-t) = l.scalarFuel by omega] at same
    rw [same]; exact low _ _ _ hf hg ht

def keyHelperHandoff {B : Type} (l : NativeGoldHelperVerification.Context B) (w : World) : Prop :=
  ∃ body plan, (registeredRun l w).1.1 = some (.bound body) ∧ NativeSharedLookupHelpers.handoff l.helper.width l.proof
    (registeredRun l w).1.1 = some plan

private theorem before_helpers {M : Type} (l : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (stopped : ¬keyHelperHandoff l w) :
    let result := (run (NativeGoldLookupVerification.program l single batch mem) w).run
    NativeGoldRadixProgram.completion result.1 = none ∧ result.2 = (registeredRun l w).2 := by
  let core := registeredRun l w
  let packet := (core.1.1,NativeSharedLookupHelpers.handoff l.helper.width l.proof core.1.1)
  have eq : (run (NativeRegisteredLookup.helpers l single mem) w).run = ((.prior packet,core.1.2),core.2) := by
    simp only [NativeRegisteredLookup.helpers,OracleProgram.run_bind,ObservationReplay.run_bind]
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
        | some plan => exact (stopped ⟨body,plan,hb,hb ▸ hp⟩).elim
  simp only [NativeGoldLookupVerification.program,OracleProgram.run_bind,ObservationReplay.run_bind,eq,
    NativeGoldLookupVerification.continuation,NativeGoldLookupVerification.prepare,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact ⟨rfl,rfl⟩

def keyComparisonRemainderAt {M : Type}
    (continues : NativeGoldHelperVerification.Context (NativePrefixCodec.Vector NativeGoldBatchOpening.Opening) →
      World → NativeGoldLookupVerification.Outcome M → Prop) (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input) : Prop :=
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
        (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run.1 = .lookup reached result ∧
        let l := NativeGoldRadixProgram.lookupContext rc reached
        continues l w result ∨ ¬(shortComparison l w ∨ keyBodyAllowance l w bytes.length)

abbrev keyComparisonBodyRemainder {M : Type} := @keyComparisonRemainderAt M (fun l w _ => keyHelperHandoff l w)

theorem key_lookup_inputs {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (g : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (t : (switchNttRun call final prep w).1 = .done transformed)
    (prod : NativeGoldKeySwitchProgram.Product M) (c : (keyProductRun call final prep transformed w).1 = prod.outcome)
    (rc : NativeGoldRadixProgram.Context) (made : NativeGoldKeySwitchProgram.radixContext (switchContext call final) prod = some rc) :
    ConstructedGoldPbsExternalKeySwitchRadixPreparation.Sources call.bundle rc.input ∧ rc.input.config.repetitions.val = 1 := by
  obtain ⟨_,roots,_,_,trusted,_⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have rep : call.switchingRepetitions.val = 1 := congrArg (fun s : NativeGoldPbsSetupWire.Setup => s.ks.config.repetitions.val) trusted
  obtain ⟨_,_,config⟩ := Option.map_eq_some_iff.mp (NativeGoldKeySwitchProgram.radixContext_spec _ _ _ made).1
  have one : rc.input.config.repetitions.val = 1 := by rw [←config]; exact rep
  have executed := (congrArg Prod.fst (key_product_native_run call final prep g transformed t)).trans c
  have roles := ConstructedGoldPbsExternalKeySwitchRadixPreparation.reached_sources call.bundle (switchContext call final)
    (ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final) call.single call.batch final.progress.memory w prod rc executed made
  exact ⟨roles,one⟩

theorem key_lookup_stopped {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (call : Context M) (mem : M) (prior shape ntt radix) (entry : ConstructedGoldClassicalMonomialEntry.Prefix M)
    (final : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (loaded : ((run (setup ctx key (decode initial)) w).run.1).decode bytes = some (call,mem))
    (entered : (nttRun call mem w).1 = .verification prior shape (.done ntt))
    (r : (radixRun call ntt w).1 = .done radix)
    (a : (accumulatorRun call prior shape ntt radix w).1 = entry.outcome)
    (m : (monomialRun call entry w).1 = final.outcome)
    (prep : NativeGoldKeySwitchPrefix.Prepared M) (g : (switchGateRun call final w).1 = .ready prep)
    (transformed : NativeGoldPbsNttLoop.Progress M) (t : (switchNttRun call final prep w).1 = .done transformed)
    (prod : NativeGoldKeySwitchProgram.Product M) (c : (keyProductRun call final prep transformed w).1 = prod.outcome)
    (rc : NativeGoldRadixProgram.Context) (made : NativeGoldKeySwitchProgram.radixContext (switchContext call final) prod = some rc)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (hit : (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run.1 = .lookup reached out)
    (stop : NativeGoldRadixProgram.completion out = none) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
    let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
    result.1 = false ∧ result.2 = before++full.2 := by
  intro result before full
  have tail : NativeGoldKeySwitchProgram.afterRadix (switchContext call final) prod rc call.single full.1 =
      .pure (.radixStopped prod rc full.1) := by
    change full.1 = _ at hit
    rw [hit]; simp only [NativeGoldKeySwitchProgram.afterRadix,stop]
  have done : (run (NativeGoldKeySwitchProgram.afterPrefix (switchContext call final) call.single call.batch prod.outcome) w).run =
      (.radixStopped prod rc full.1,full.2) := by
    simp only [NativeGoldKeySwitchProgram.Product.outcome,NativeGoldKeySwitchProgram.afterPrefix,made,OracleProgram.run_bind,ObservationReplay.run_bind]
    change ((run (NativeGoldKeySwitchProgram.afterRadix _ _ _ _ full.1) w).run.1,
      full.2++(run (NativeGoldKeySwitchProgram.afterRadix _ _ _ _ full.1) w).run.2) = _
    rw [tail]; simp only [run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  have total := product_program_run call mem w prior shape ntt radix entry final entered r a m prep g transformed t
  change (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
    (.verification final (run (NativeGoldKeySwitchProgram.afterPrefix (switchContext call final) call.single call.batch
      (keyProductRun call final prep transformed w).1) w).run.1,before++(run (NativeGoldKeySwitchProgram.afterPrefix
      (switchContext call final) call.single call.batch (keyProductRun call final prep transformed w).1) w).run.2) at total
  rw [c] at total
  rw [done] at total
  dsimp only [result]
  simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,total,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact ⟨by simp [total],True.intro⟩

theorem wire_through_key_comparison_body {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬keyComparisonBodyRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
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
  let core := registeredRun l w
  have cut : ¬(keyHelperHandoff l w ∨ ¬(shortComparison l w ∨ keyBodyAllowance l w bytes.length)) :=
    fun beyond => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr
      ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit,beyond⟩⟩
  have cover := fun excess => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  have priorClosed := before_helpers l call.single call.batch reached.linear.memory w (not_or.mp cut).1
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ hit
  have stop : NativeGoldRadixProgram.completion out = none := origin.2.2.2.2.2 ▸ priorClosed.1
  intro result
  have verdict := key_lookup_stopped ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m
    prep g transformed t prod c rc made reached out hit stop
  change result.1 = false ∧ result.2 = before++full.2 at verdict
  obtain ⟨pre,split,price⟩ := key_radix_linear_prefix_details ctx key initial w bytes call mem prior shape ntt radix entry final
    loaded entered r a m prep g transformed t prod c rc made quota helperQuota finalQuota single batch (not_not.mp cover)
  change full.2 = pre++ConstructedGoldPbsExternalRadixCost.lookupLog rc call.single call.batch w full.1 at split
  change full.1 = _ at hit
  rw [hit] at split
  change full.2 = pre++(run (NativeGoldLookupVerification.program l call.single call.batch reached.linear.memory) w).run.2 at split
  rw [priorClosed.2] at split
  have log : result.2 = (before++pre)++core.2 := by
    calc result.2 = before++full.2 := verdict.2
         _ = before++(pre++core.2) := congrArg (before ++ ·) split
         _ = _ := (List.append_assoc ..).symm
  change ¬Slow result.2 w at safe
  rw [log] at safe
  obtain ⟨minimum,h,v,parent⟩ := price (safe_of_subset safe (List.subset_append_left ..))
  change (before++pre).length+5*keyComparisonOpeningBytes rc.proof+5*extractionOpeningBytes call.keySwitchProof.extraction ≤ 15*bytes.length+bytes.length/2+23060 at h
  change observationWork (before++pre) ≤ 91000000*(1+bytes.length) at v
  have paid : keyBodyAllowance l w bytes.length := by
    rcases not_not.mp (not_or.mp cut).2 with short | measured
    · obtain ⟨roles,one⟩ := key_lookup_inputs ctx key initial w bytes call mem final loaded prep g transformed t prod c rc made
      exact short_key_body rc call.bundle roles one call.single call.batch prod.progress.memory w reached out hit _ minimum (parent reached out hit) short
    · exact measured
  change core.2.length ≤ bytes.length/4 ∧ observationWork core.2 ≤ 1000000*(1+bytes.length) at paid
  rw [log,List.length_append,join]
  exact ⟨verdict.1,by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
