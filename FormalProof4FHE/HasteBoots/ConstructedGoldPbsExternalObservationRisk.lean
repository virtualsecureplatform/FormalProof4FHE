module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalReceiptWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- Setup observations are charged once across all future submissions. -/
theorem expected_observations_of_verifier_length (coins : Measure Tape) (factor : ℕ) (positive : 1 ≤ factor)
    (bounded : verifierLengthBound ctx key decode factor) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤
      (∫⁻ e, ((history ctx.bundle pre a e 0).length : ENNReal) ∂μ) +
        factor * expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let initial := fun e => ((history ctx.bundle pre a e 0).length : ENNReal)
  have measurable : Measurable initial := PrivateCoinScores.score_measurable
    (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle pre a t 0))
    (prefix_finite _ _ _ 0) (fun p => (p.2.length : ENNReal))
  change _ ≤ (∫⁻ e, initial e ∂μ) + _
  unfold expectedServiceWork
  rw [←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top factor),←lintegral_add_left measurable]
  apply lintegral_mono
  intro e
  have total (n) : (history ctx.bundle pre a e n).length =
      (history ctx.bundle pre a e 0).length + ∑ i ∈ Finset.range n, tickObservations ctx key decode a i e := by
    induction n with
    | zero => simp
    | succ n ih => rw [history_length_succ,ih,Finset.sum_range_succ,Nat.add_assoc]
  have per (n) : (tickObservations ctx key decode a n e : ENNReal) ≤
      factor * (paidWork ctx key decode a n e : ENNReal) := by
    exact_mod_cast tick_observations_of_verifier_length ctx key decode a factor positive bounded n e
  apply iSup_le
  intro n
  rw [total n,Nat.cast_add,Nat.cast_sum]
  apply add_le_add le_rfl
  apply (ENNReal.sum_le_tsum (Finset.range n)).trans
  apply (ENNReal.tsum_le_tsum per).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (paidWork_total ctx key decode a e)

/-- On an arbitrary service, both receipt modes are priced by observation count.
The remaining opening excess counts only the selected reads beyond the allowance. -/
theorem external_observation_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (∫⁻ t, ⨆ n, externalRootCharge ctx key decode a dummy t n ∂coins) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstStageFailure ctx key decode a dummy e} := by
  intro pre μ
  let stage := {e | firstStageFailure ctx key decode a dummy e}
  let openings := {e | openingFailure ctx key decode a dummy e}
  have sub : {e | ∃ n, badAt ctx.bundle pre a e n} ⊆ openings ∪ stage :=
    fun e => bad_opening_or_stage ctx key decode a dummy e primitive
  apply ((measure_mono sub).trans (measure_union_le _ _)).trans
  apply add_le_add _ le_rfl
  apply ((measure_mono (opening_failure_subset ctx key decode a dummy)).trans (measure_union_le _ _)).trans
  have secondary := (measure_union_le _ _).trans (add_le_add (external_early_receipts ctx key decode a coins)
    (opening_hits_lifetime ctx key decode a coins dummy))
  apply (add_le_add (external_root_bound ctx key decode a coins dummy) secondary).trans_eq
  ac_rfl

/-- On a service satisfying this byte-to-observation inequality, only the root
monitor and first remaining semantic stage require separate risk estimates. -/
theorem external_risk_of_verifier_length (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    let S := ∫⁻ e, ((history ctx.bundle pre a e 0).length : ENNReal) ∂μ
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * W + (1/(2 : ENNReal)^255) * (S + 57*W) +
        (∫⁻ t, ⨆ n, externalRootCharge ctx key decode a dummy t n ∂coins) +
        μ {e | firstStageFailure ctx key decode a dummy e} := by
  intro pre μ W S
  have risk := external_observation_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  apply risk.trans
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  exact mul_le_mul' le_rfl (expected_observations_of_verifier_length ctx key decode a coins 57 (by decide) bounded)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
