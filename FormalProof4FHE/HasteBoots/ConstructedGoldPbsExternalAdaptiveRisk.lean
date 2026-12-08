module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPaidRelations
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalFundedSites
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

/-- The original lifetime experiment, including every rejected submission
and all caller queries. The calibrated canonical verifier pays for its own
ideal-oracle effects from attacker work, with no exceptional cost premise. -/
theorem calibrated_adaptive_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure Tape)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    (2 : ENNReal)^128*μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let dummy : Digest := fun _ => 0
  rcases cached_root_or_safe ctx key (decode initial) a cache reachable backend with primitive | empty
  · let W := expectedServiceWork ctx.bundle pre a μ
    let rare := {e : Tape × World | ∃ n, Slow (history ctx.bundle pre a e n) e.2}
    let opened := {e | FastHistory ctx key initial a e ∧ e ∈ primitiveOpening ctx key (decode initial) a dummy}
    let relations := {e | FastHistory ctx key initial a e ∧ e ∉ primitiveOpening ctx key (decode initial) a dummy ∧
      ∃ n, badAt ctx.bundle pre a e n}
    have cover : {e | ∃ n, badAt ctx.bundle pre a e n} ⊆ rare ∪ (opened ∪ relations) := by
      intro e bad
      by_cases encountered : e ∈ rare
      · exact Or.inl encountered
      have fast : FastHistory ctx key initial a e := fun n h => encountered ⟨n,h⟩
      by_cases op : e ∈ primitiveOpening ctx key (decode initial) a dummy
      · exact Or.inr (Or.inl ⟨fast,op⟩)
      · exact Or.inr (Or.inr ⟨fast,op,bad⟩)
    have retry := ConstructedGoldPbsExternalRetryRisk.lifetime_retry_paid ctx key initial a profile single batch small coins
    have openCost := clean_openings_paid ctx key a initial profile single batch small coins dummy
    have relationCost := clean_relations_paid ctx key initial a profile single batch small coins dummy primitive
    have priced := ((measure_mono (μ := μ) cover).trans (measure_union_le rare (opened ∪ relations))).trans
      (add_le_add retry ((measure_union_le opened relations).trans (add_le_add openCost relationCost)))
    apply (mul_le_mul' (le_rfl : (2 : ENNReal)^128 ≤ _) priced).trans
    change (2 : ENNReal)^128*((3438/2^247)*W+((1/2^130)*W+(1/2^129)*W)) ≤ W
    rw [←add_mul,←add_mul,←mul_assoc]
    conv_rhs => rw [←one_mul W]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow]
    norm_num
  · change (2 : ENNReal)^128*μ {e | ∃ n, badAt ctx.bundle (setup ctx key (decode initial)) a e n} ≤ _
    rw [empty,measure_empty,mul_zero]
    exact zero_le

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
