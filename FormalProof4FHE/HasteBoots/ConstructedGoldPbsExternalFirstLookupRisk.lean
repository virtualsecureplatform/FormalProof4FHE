module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixWireCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalExpectedBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)

/-- Actual tick costs above the proved first-lookup allowance, truncated at zero. -/
def firstLookupExcess (n : ℕ) (e : Tape × World) : ℕ × ℕ :=
  let paid := paidWork ctx key (decode initial) a n e
  (tickObservations ctx key (decode initial) a n e - 16*paid,
    tickVolume ctx key (decode initial) a n e - 112000000*paid)

/-- Only a verifier tick that reaches comparison lookup or exposes a slow
field stream on this request can contribute to these two residual meters. -/
theorem first_lookup_excess_support (n : ℕ) (e : Tape × World)
    (quota : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).queries.val = 544)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (positive : firstLookupExcess ctx key initial a n e ≠ (0,0)) :
    let pre := setup ctx key (decode initial)
    let bytes := ((state ctx.bundle (run pre e.2).run.1 a e n).machine.tapes 0)
    e ∈ sent ctx.bundle pre a n ∧
      (reachesFirstLookup ctx key initial e.2 bytes ∨ Slow (wireLog ctx key initial e.2 bytes) e.2) := by
  intro pre bytes
  let d := (run pre e.2).run.1
  let s := state ctx.bundle d a e n
  have impossible (count : tickObservations ctx key (decode initial) a n e ≤ 16*paidWork ctx key (decode initial) a n e)
      (volume : tickVolume ctx key (decode initial) a n e ≤ 112000000*paidWork ctx key (decode initial) a n e) : False :=
    positive (by simp only [firstLookupExcess,Nat.sub_eq_zero_of_le count,Nat.sub_eq_zero_of_le volume])
  by_cases submit : e ∈ sent ctx.bundle pre a n
  · refine ⟨submit,?_⟩
    by_contra! h
    have paid := (wire_before_first_lookup_allowance ctx key initial e.2 bytes quota single batch h.1 h.2).2
    have yes : calls a s = true := submit
    apply impossible
    all_goals simp only [tickObservations,tickVolume,paidWork,prefix_value]
    · change (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2.length ≤ 16*tickPrice a d s
      simpa only [advanceProgram,tickPrice,yes,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,
        run,CanonicalTranscriptSampler.run_pure,List.append_nil] using paid.1
    · change observationWork (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2 ≤ 112000000*tickPrice a d s
      simpa only [advanceProgram,tickPrice,yes,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,
        run,CanonicalTranscriptSampler.run_pure,List.append_nil] using paid.2
  · exfalso
    have no : calls a s = false := Bool.eq_false_iff.mpr submit
    apply impossible
    · apply (ordinary_tick_observations ctx key (decode initial) a n e submit).trans
      exact Nat.le_mul_of_pos_left _ (by decide)
    · simp only [tickVolume,paidWork,prefix_value]
      change observationWork (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2 ≤ 112000000*tickPrice a d s
      simp only [advanceProgram,tickPrice,no,Bool.false_eq_true,↓reduceIte,observationWork]
      have bytes := PrivateCoinByteRootBudget.tick_inputWork_le a.code d.publicData e.1 s e.2
      have count := PrivateCoinByteLogWork.tick_log_le_cost a.code d.publicData e.1 s e.2
      exact (Nat.add_le_add count bytes).trans (by rw [←two_mul]; exact Nat.mul_le_mul_right _ (by decide))

private theorem mean_with_excess {E : Type} [MeasurableSpace E] (μ : Measure E) (actual work : E → ℕ)
    (rate extra : ℕ) (measured : Measurable (fun e => (work e : ENNReal)))
    (budget : (∫⁻ e, ((actual e-rate*work e : ℕ) : ENNReal) ∂μ) ≤ extra * ∫⁻ e, (work e : ENNReal) ∂μ) :
    (∫⁻ e, (actual e : ENNReal) ∂μ) ≤ (rate+extra : ℕ)*∫⁻ e, (work e : ENNReal) ∂μ := by
  calc
    _ ≤ ∫⁻ e, (rate : ENNReal)*(work e : ENNReal) + ((actual e-rate*work e : ℕ) : ENNReal) ∂μ := by
      apply lintegral_mono
      intro e
      change (actual e : ENNReal) ≤ (rate : ENNReal)*(work e : ENNReal) + ((actual e-rate*work e : ℕ) : ENNReal)
      rw [←Nat.cast_mul,←Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
    _ ≤ _ := by
      rw [lintegral_add_left (f := fun e => (rate : ENNReal)*(work e : ENNReal)) (measurable_const.mul measured)
        (fun e => ((actual e-rate*work e : ℕ) : ENNReal)),lintegral_const_mul' _ _ (by finiteness),Nat.cast_add,add_mul]
      exact add_le_add le_rfl budget

/-- The outstanding resource test is on the excess, in expectation under
the actual adaptive joint experiment. It permits individual expensive calls. -/
theorem first_lookup_excess_work_128 (coins : Measure Tape) (dummy : NativeRootMessage.Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (counts : ∀ n, (∫⁻ e, ((firstLookupExcess ctx key initial a n e).1 : ENNReal) ∂coins.prod law) ≤
      424 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod law)
    (volumes : ∀ n, (∫⁻ e, ((firstLookupExcess ctx key initial a n e).2 : ENNReal) ∂coins.prod law) ≤
      156435456 * ∫⁻ e, (paidWork ctx key (decode initial) a n e : ENNReal) ∂coins.prod law) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  apply cached_external_work_of_tick_means ctx key (decode initial) a coins dummy cache reachable backend
  · intro n
    exact mean_with_excess _ _ _ 16 424 (measurable_from_nat.comp (paidWork_measurable ctx key (decode initial) a n)) (counts n)
  · intro n
    have h := mean_with_excess _ (tickVolume ctx key (decode initial) a n) _ 112000000 156435456
      (measurable_from_nat.comp (paidWork_measurable ctx key (decode initial) a n)) (volumes n)
    simpa only [show (112000000+156435456 : ℕ) = 2^28 by decide,Nat.cast_pow,Nat.cast_ofNat] using h

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
