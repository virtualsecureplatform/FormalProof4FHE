module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestBudget
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def tickVolume (n : ℕ) (e : Tape × World) : ℕ :=
  let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
  observationWork (run (advanceProgram ctx.bundle old.1 a e.1 old.2) e.2).run.2

theorem expected_volume_of_tick_means (μ : Measure (Tape × World))
    (bounded : ∀ n, (∫⁻ e, (tickVolume ctx key decode a n e : ENNReal) ∂μ) ≤
      2^28 * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ) :
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤
      2^28 * expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  let pre := setup ctx key decode
  let v := fun n (e : Tape × World) => (observationWork (history ctx.bundle pre a e n) : ENNReal)
  let w := fun n (e : Tape × World) => ((state ctx.bundle (run pre e.2).run.1 a e n).work : ENNReal)
  have mv (n : ℕ) : Measurable (v n) := PrivateCoinScores.score_measurable
    (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle pre a t n)) (prefix_finite _ _ _ n)
    (fun r => (observationWork r.2 : ENNReal))
  have mw (n : ℕ) : Measurable (w n) := by
    have m := PrivateCoinScores.score_measurable
      (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle pre a t n)) (prefix_finite _ _ _ n)
      (fun r => (r.1.2.work : ENNReal))
    simpa only [prefix_value] using m
  have nextV (n : ℕ) (e : Tape × World) : v (n+1) e = v n e + (tickVolume ctx key decode a n e : ENNReal) := by
    simp only [v,history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,
      List.append_nil,tickVolume,observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append,pre,Nat.cast_add]
    ac_rfl
  have nextW (n : ℕ) (e : Tape × World) : w (n+1) e = w n e + (paidWork ctx key decode a n e : ENNReal) := by
    simp only [w,paidWork,prefix_value,state,pre,←Nat.cast_add]
    congr 1
    unfold advance tickPrice
    split
    · rfl
    · exact PrivateCoinByteMachine.tick_work_eq _ _ _ _ _
  have finiteBound (n : ℕ) : (∫⁻ e, v n e ∂μ) ≤ 2^28 * ∫⁻ e, w n e ∂μ := by
    induction n with
    | zero =>
      rw [←lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_mono
      intro e
      have h := setup_volume_paid ctx key decode a e.2
      simp only [v,w,history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil,state,pre]
      exact_mod_cast h
    | succ n ih =>
      simp_rw [nextV,nextW]
      rw [lintegral_add_left (mv n),lintegral_add_left (mw n),mul_add]
      exact add_le_add ih (bounded n)
  have mono : Monotone v := monotone_nat_of_le_succ fun n e => by rw [nextV]; exact le_self_add
  change (∫⁻ e, ⨆ n, v n e ∂μ) ≤ 2^28 * ∫⁻ e, ⨆ n, w n e ∂μ
  rw [lintegral_iSup mv mono]
  exact iSup_le (fun n => (finiteBound n).trans (mul_le_mul' le_rfl (lintegral_mono fun e => le_iSup (fun j => w j e) n)))

/-- Average costs use the actual adaptive experiment, including prior responses
and prequeries. A long rejection-sampling path may exceed either ratio. -/
theorem cached_external_work_of_tick_means (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (calls : ∀ n, (∫⁻ e, (tickObservations ctx key decode a n e : ENNReal) ∂coins.prod law) ≤
      440 * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂coins.prod law)
    (volume : ∀ n, (∫⁻ e, (tickVolume ctx key decode a n e : ENNReal) ∂coins.prod law) ≤
      2^28 * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂coins.prod law) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  apply cached_external_work_128 ctx key decode a coins dummy cache reachable backend
  have excess (n : ℕ) : (∫⁻ e, openingExcess ctx key decode a n e ∂μ) ≤
      3520 * ∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ := by
    calc
      _ ≤ ∫⁻ e, 8 * (tickObservations ctx key decode a n e : ENNReal) ∂μ :=
        lintegral_mono fun e => tsub_le_self.trans (openingReads_le_observations ctx key decode a n e)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        exact (mul_le_mul' le_rfl (calls n)).trans_eq (by rw [←mul_assoc]; norm_num [μ])
  have measured (n : ℕ) : Measurable fun e => (paidWork ctx key decode a n e : ENNReal) :=
    measurable_from_nat.comp (paidWork_measurable ctx key decode a n)
  have total := ENNReal.tsum_le_tsum excess
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun n => (measured n).aemeasurable)] at total
  have budget : (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) ≤
      3520 * expectedServiceWork ctx.bundle pre a μ := total.trans (mul_le_mul' le_rfl (lintegral_mono (paidWork_total ctx key decode a)))
  apply (add_le_add (expected_volume_of_tick_means ctx key decode a μ volume) (mul_le_mul' le_rfl budget)).trans
  rw [←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
