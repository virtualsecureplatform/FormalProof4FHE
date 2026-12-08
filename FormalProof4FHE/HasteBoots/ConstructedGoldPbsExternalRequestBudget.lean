module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCachedSoundness
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSetupVolume
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open PrivateCoinReplay (Tape)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- A byte machine pays at least five units at installation, even if it never submits. -/
private theorem installation_minimum : 5 ≤ (PrivateCoinByteMachine.initialise a.code a.privateData).work := by
  simp only [PrivateCoinByteMachine.initialise,PrivateCoinByteMachine.State.work,ClosedByteMachine.initialise,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

theorem setup_volume_paid (w : World) :
    observationWork (run (setup ctx key decode) w).run.2 ≤ 2^28*(PrivateCoinByteMachine.initialise a.code a.privateData).work := by
  apply (ConstructedGoldPbsExternalSetup.setup_volume ctx key decode w).trans
  exact (show 17190*73761 ≤ 2^28*5 by decide).trans (Nat.mul_le_mul_left _ (installation_minimum a))

theorem expected_opening_excess_of_length (μ : Measure (Tape × World)) (k extra : ℕ)
    (positive : 1 ≤ k) (price : 8*k ≤ 457+extra) (reads : verifierLengthBound ctx key decode k) :
    (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) ≤
      extra * expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  have tick (n : ℕ) : (∫⁻ e, openingExcess ctx key decode a n e ∂μ) ≤
      extra * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ := by
    rw [←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top extra)]
    apply lintegral_mono
    intro e
    apply tsub_le_iff_right.mpr
    apply (openingReads_le_observations ctx key decode a n e).trans
    have h := tick_observations_of_verifier_length ctx key decode a k positive reads n e
    have sum : 8*tickObservations ctx key decode a n e ≤
        extra*paidWork ctx key decode a n e + 457*paidWork ctx key decode a n e := by
      rw [←Nat.add_mul,Nat.add_comm extra 457]
      exact (Nat.mul_le_mul_left 8 h).trans (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ price)
    change 8 * (tickObservations ctx key decode a n e : ENNReal) ≤
      (extra : ENNReal) * (paidWork ctx key decode a n e : ENNReal) + 457 * (paidWork ctx key decode a n e : ENNReal)
    exact_mod_cast sum
  apply (ENNReal.tsum_le_tsum tick).trans
  have workMeas (n : ℕ) : Measurable (fun e => (paidWork ctx key decode a n e : ENNReal)) :=
    measurable_from_nat.comp (paidWork_measurable ctx key decode a n)
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun n => (workMeas n).aemeasurable)]
  exact mul_le_mul' le_rfl (lintegral_mono (paidWork_total ctx key decode a))

/-- With concrete setup already funded, checking these two caps on each
invocation, including rejections, implies the attacker-only lifetime bound. -/
theorem cached_external_work_of_request_costs (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (reads : verifierLengthBound ctx key decode 500)
    (bytes : verifierVolumeBound ctx key decode (2^28)) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  apply cached_external_work_128 ctx key decode a coins dummy cache reachable backend
  have volume := expected_volume_of_local_costs ctx key decode a μ (2^28) (by decide) bytes (setup_volume_paid ctx key decode a)
  have excess := expected_opening_excess_of_length ctx key decode a μ 500 3543 (by decide) (by decide) reads
  apply (add_le_add volume (mul_le_mul' le_rfl excess)).trans
  rw [←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
