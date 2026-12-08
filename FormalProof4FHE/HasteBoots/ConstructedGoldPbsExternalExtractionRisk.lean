module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchProductRisk
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalWireExcess
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExtractionWireCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup deploy)
open ConstructedGoldPbsExternalRadixCost (short_radix_bodies_of_fuel)
open ConstructedGoldPbsExternalPacketCodec (decode)
open OracleProgram (run)
open MeasureTheory
noncomputable section

abbrev bodyWorkExceptions {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine) :=
  wireExceptions ctx key initial a (lookupBodyRemainder ctx key initial)

/-- If the residual work on slow-field or expensive lookup-body submissions satisfies the
two adaptive expectations, lifetime false acceptance costs at least 2^128 per unit probability. -/
theorem lookup_body_exception_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (counts : ∀ n, (∫⁻ e, (bodyWorkExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (bodyWorkExceptions ctx key initial a n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  have quota := calibrated_stage_quota ctx.bundle profile .coefficients
  have helperQuota := calibrated_stage_quota ctx.bundle profile .helper
  have finalQuota := calibrated_stage_quota ctx.bundle profile .finalInput
  have qh := calibrated_stage_quota ctx.bundle profile .finalHelper
  exact wire_exception_work_128 ctx key initial a (lookupBodyRemainder ctx key initial) coins dummy cache reachable backend
    quota single batch (fun w bytes absent safe => wire_work_through_extraction ctx key initial w bytes quota helperQuota finalQuota qh single batch absent safe)
    counts volumes

/-- The deployment obtains all three lookup fuel limits from the trusted context.
They apply to both early comparisons and to every reached final comparison. -/
theorem bounded_lookup_remainder_empty {M : Type} (ctx : Context M) (key : Key) (initial : M)
    (w : InputIndexedOracle.World) (bytes : InputIndexedOracle.Input)
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512) :
    ¬lookupBodyRemainder ctx key initial w bytes := by
  rintro ⟨call,mem,prior,shape,ntt,loaded,_,bad⟩
  have fuel : call.lookupFuel ≤ 1024 ∧ call.equalityFuel ≤ 8192 ∧ call.scalarFuel ≤ 512 := by
    simp only [setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
      run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy] at loaded
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp loaded
    cases eq
    exact small
  rcases bad with expensive | ⟨radix,entry,final,prep,transformed,prod,rc,reached,out,_,_,_,_,_,_,made,_,rest⟩
  · exact expensive (Or.inl (short_radix_bodies_of_fuel (radixCtx call) w 0 2 _ fuel.1 fuel.2.1 fuel.2.2))
  · obtain ⟨config,_,existsDigits⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨digits,_,eq⟩ := Option.map_eq_some_iff.mp existsDigits
    subst rc
    exact rest.elim id (fun long => long (Or.inl (Or.inl fuel)))

/-- At bounded lookup fuel, the remaining expectations charge only submissions
that encounter a slow field stream under the original adaptive experiment. -/
theorem bounded_lookup_retry_work_128 {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)
    (coins : Measure PrivateCoinReplay.Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
    (counts : ∀ n, (∫⁻ e, (wireExceptions ctx key initial a (fun _ _ => False) n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).1 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law)
    (volumes : ∀ n, (∫⁻ e, (wireExceptions ctx key initial a (fun _ _ => False) n).indicator
      (fun x => ((firstLookupExcess ctx key initial a n x).2 : ENNReal)) e ∂coins.prod InputIndexedOracle.law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod InputIndexedOracle.law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod InputIndexedOracle.law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod InputIndexedOracle.law) := by
  have eq (n : ℕ) : bodyWorkExceptions ctx key initial a n = wireExceptions ctx key initial a (fun _ _ => False) n := by
    ext e
    simp only [bodyWorkExceptions,wireExceptions,Set.mem_ofPred_eq,bounded_lookup_remainder_empty ctx key initial _ _ small,false_or]
  apply lookup_body_exception_work_128 ctx key initial a coins dummy cache reachable backend profile single batch
  · intro n; rw [eq]; exact counts n
  · intro n; rw [eq]; exact volumes n

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
