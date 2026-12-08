module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRetryRisk
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCachedSoundness
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalReceiptWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open InputIndexedOracle (Input law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- Ordinary oracle metering bounds all eligible opening reads, including on
exceptional streams. No parser-specific counter is needed at deployment. -/
theorem opening_excess_le_meter (μ : Measure (Tape × InputIndexedOracle.World)) :
    (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) ≤
      8 * ∫⁻ e, observationCount ctx key decode a e ∂μ := by
  have workMeas (n : ℕ) : Measurable (fun e => (paidWork ctx key decode a n e : ENNReal)) :=
    measurable_from_nat.comp (paidWork_measurable ctx key decode a n)
  have measured (n : ℕ) : Measurable (openingExcess ctx key decode a n) :=
    (openingReads_measurable ctx key decode a n).sub
      (measurable_const.mul (workMeas n))
  rw [←lintegral_tsum (fun n => (measured n).aemeasurable),←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro e
  apply (ENNReal.tsum_le_tsum (fun n => (tsub_le_self :
    openingExcess ctx key decode a n e ≤ openingReads ctx key decode a n e).trans
      (openingReads_le_observations ctx key decode a n e))).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (sum_ticks ctx key decode a e)

/-- Lifetime probability of either false acceptance or a slow field stream.
The three meters charge attacker work, all oracle input volume, and all
observations. The caller may adaptively inspect and reuse any stream. -/
theorem metered_external_risk (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | (∃ n, badAt ctx.bundle pre a e n) ∨
        ∃ n, ConstructedGoldPbsExternalRetryRisk.Slow (history ctx.bundle pre a e n) e.2} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^157) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      (openingRate * 8 + 1/(2 : ENNReal)^247) * (∫⁻ e, observationCount ctx key decode a e ∂μ) := by
  intro pre μ
  let bad := {e | ∃ n, badAt ctx.bundle pre a e n}
  let slow := {e | ∃ n, ConstructedGoldPbsExternalRetryRisk.Slow (history ctx.bundle pre a e n) e.2}
  change μ (bad ∪ slow) ≤ _
  apply (measure_union_le bad slow).trans
  have h := cached_external_risk ctx key decode a coins dummy cache reachable backend
  have price := mul_le_mul' (le_refl openingRate) (opening_excess_le_meter ctx key decode a μ)
  apply (add_le_add (h.trans (add_le_add le_rfl price))
    (ConstructedGoldPbsExternalRetryRisk.external_retry_risk ctx key decode a coins)).trans_eq
  simp only [add_mul (openingRate*8) _,mul_assoc openingRate 8,add_assoc]
  rfl

/-- A two-meter bound for false acceptance. Volume charges one plus the input
length per oracle observation, counting every retry on every submission. -/
theorem metered_false_acceptance (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^137) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) := by
  intro pre μ
  have counted : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
    apply lintegral_mono
    intro e
    exact iSup_mono (fun _ => Nat.cast_le.mpr (Nat.le_add_right _ _))
  have rate : 1/(2 : ENNReal)^157 + (openingRate*8+1/2^247) ≤ 1/2^137 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [openingRate,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    norm_num
  have h := metered_external_risk ctx key decode a coins dummy cache reachable backend
  apply (measure_mono (fun _ hex => Or.inl hex)).trans h |>.trans
  apply (add_le_add le_rfl (mul_le_mul' le_rfl counted)).trans
  rw [add_assoc,←add_mul]
  exact add_le_add le_rfl (mul_le_mul' rate le_rfl)

/-- Two lifetime meter limits suffice for the 128-bit attacker-work target
even when false acceptance and field-retry overflow are counted together. -/
theorem metered_external_work_128 (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ 2^28 * W →
    (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ 447 * W →
    (2 : ENNReal)^128 * μ {e | (∃ n, badAt ctx.bundle pre a e n) ∨
        ∃ n, ConstructedGoldPbsExternalRetryRisk.Slow (history ctx.bundle pre a e n) e.2} ≤ W := by
  intro pre μ W volume count
  have bounded := add_le_add (add_le_add (le_refl (1/(2 : ENNReal)^132 * W)) (mul_le_mul' (le_refl (1/(2 : ENNReal)^157)) volume))
    (mul_le_mul' (le_refl (openingRate*8+1/2^247)) count)
  have h := (metered_external_risk ctx key decode a coins dummy cache reachable backend).trans bounded
  apply (mul_le_mul' (le_refl ((2 : ENNReal)^128)) h).trans
  rw [←mul_assoc (1/(2 : ENNReal)^157),←mul_assoc (openingRate*8+1/2^247),←add_mul,←add_mul,←mul_assoc]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [openingRate,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
