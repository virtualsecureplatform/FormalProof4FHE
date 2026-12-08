module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonComplete
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalRadixCost (shortRadixBodies shortComparison registeredRun)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open InputIndexedOracle (Input World)
open OracleProgram (run)
noncomputable section

/-- The remaining lookup exception depends only on the effective fuel or actual
measured work in the original registered protocols. It applies to every verdict. -/
abbrev lookupBodyRemainder {M : Type} := @keyComparisonRemainderAt M (fun _ _ _ => False)

/-- Whole-request bound through the final output extraction, including acceptance,
under the three lookup body allowances and the per-stream rejection bound. -/
theorem wire_work_through_extraction {M : Type} (ctx : Context M) (key : Key) (initial : M) (w : World) (bytes : Input)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (helperQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .helper).queries.val = 544)
    (finalQuota : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalInput).queries.val = 544)
    (qh : (ClassicalGoldRoleBundle.parameters ctx.bundle .finalHelper).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (covered : ¬lookupBodyRemainder ctx key initial w bytes) (safe : ¬Slow (wireLog ctx key initial w bytes) w) :
    let result := (run (verifyProgram ctx.bundle (run (setup ctx key (decode initial)) w).run.1 bytes) w).run
    result.2.length ≤ 16*(1+bytes.length) ∧ observationWork result.2 ≤ 112000000*(1+bytes.length) := by
  by_cases old : keyComparisonRemainder ctx key initial w bytes
  case neg => exact (wire_through_key_comparison ctx key initial w bytes quota helperQuota finalQuota qh single batch old safe).2
  obtain ⟨call,mem,prior,shape,ntt,loaded,entered,excess|seen⟩ := old
  · exact (covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩).elim
  obtain ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit,beyond⟩ := seen
  let before := keyProductPrefixLog call mem w prior shape ntt radix entry final prep transformed
  let full := (run (NativeGoldRadixProgram.program rc call.single call.batch prod.progress.memory) w).run
  let l := NativeGoldRadixProgram.lookupContext rc reached
  have cover := fun excess => covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inl excess⟩
  have allowed : shortComparison l w ∨ keyBodyAllowance l w bytes.length := by
    by_contra bad
    exact covered ⟨call,mem,prior,shape,ntt,loaded,entered,Or.inr
      ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,r,a,m,g,t,c,made,hit,Or.inr bad⟩⟩
  change NativeGoldRadixProgram.completion out ≠ none ∨ ¬(shortComparison l w ∨ keyBodyAllowance l w bytes.length) at beyond
  obtain ⟨done,closed⟩ := Option.ne_none_iff_exists'.mp (beyond.resolve_right (not_not.mpr allowed))
  let native := switchContext call final
  change NativeGoldKeySwitchProgram.radixContext native prod = some rc at made
  let last : NativeGoldKeySwitchProgram.Reached M := ⟨prod,rc,reached,out,done⟩
  let ex := NativeGoldKeySwitchProgram.extractionContext native last
  let tail := (run (NativeGoldKeySwitchExtraction.program ex call.single done.batches.memory) w).run
  have ending : (run (NativeGoldKeySwitchProgram.afterPrefix native call.single call.batch prod.outcome) w).run =
      (.verification last tail.1,full.2++tail.2) := by
    simp only [NativeGoldKeySwitchProgram.Product.outcome,NativeGoldKeySwitchProgram.afterPrefix,made,OracleProgram.run_bind,ObservationReplay.run_bind]
    change ((run (NativeGoldKeySwitchProgram.afterRadix native prod rc call.single full.1) w).run.1,
      full.2++(run (NativeGoldKeySwitchProgram.afterRadix native prod rc call.single full.1) w).run.2) = _
    change full.1 = _ at hit
    rw [hit]
    simp only [NativeGoldKeySwitchProgram.afterRadix,closed,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil]
    rfl
  have total := product_program_run call mem w prior shape ntt radix entry final entered r a m prep g transformed t
  change (run (ConstructedGoldClassicalStandardEntry.program call mem) w).run =
    (.verification final (run (NativeGoldKeySwitchProgram.afterPrefix native call.single call.batch
      (keyProductRun call final prep transformed w).1) w).run.1,before++(run (NativeGoldKeySwitchProgram.afterPrefix
      native call.single call.batch (keyProductRun call final prep transformed w).1) w).run.2) at total
  rw [c,ending] at total
  intro result
  have log : result.2 = (before++full.2)++tail.2 := by
    dsimp only [result]
    simp only [verifyProgram,loaded,OracleProgram.run_bind,ObservationReplay.run_bind,total,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact (List.append_assoc ..).symm
  change ¬Slow result.2 w at safe
  rw [log] at safe
  have price := key_comparison_prefix_cost ctx key initial w bytes call mem prior shape ntt radix entry final loaded entered r a m
    prep g transformed t prod c rc made quota helperQuota finalQuota qh single batch reached out (not_not.mp cover) hit allowed
    (safe_of_subset safe (List.subset_append_left ..))
  let B := extractionOpeningBytes call.keySwitchProof.extraction
  let Z := extractionZeroBytes call.keySwitchProof.extraction
  have minimum := price.1
  have h : (before++full.2).length+5*B+3971 ≤ 16*(1+bytes.length) := price.2.1
  have v : observationWork (before++full.2) ≤ 108000000*(1+bytes.length) := price.2.2.1
  have parent : ex.parent.input.length ≤ 5*bytes.length+8627785 := price.2.2.2 _ _ _ (NativeGoldRadixProgram.completion_spec out done closed)
  obtain ⟨p,_,same,_,_,_,_,_,_,quiet,_⟩ := loaded_packet ctx key initial w bytes call mem loaded
  have later := loaded_later ctx key initial w p call mem (same ▸ loaded)
  have room : B+Z ≤ bytes.length := by
    dsimp only [B,Z]; rw [later.2.2,←same]; have paid := key_comparison_packet_bytes p; omega
  have params : ex.input.parameters 0 = ClassicalGoldRoleBundle.parameters call.bundle .finalInput :=
    (ConstructedGoldPbsExternalKeySwitchBindingCost.native_inputs call final).roles 0
  have cost := ConstructedGoldPbsExternalExtractionCost.program_cost ex call.bundle params call.single (quiet ▸ single) done.batches.memory w
    (safe_of_subset safe (List.subset_append_right ..))
  change tail.2.length ≤ 5*B+3971 ∧ observationWork tail.2 ≤ 13801*(ex.parent.input.length+45*(Z+296)+3403)+5*B at cost
  rw [log,List.length_append,join]
  exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
