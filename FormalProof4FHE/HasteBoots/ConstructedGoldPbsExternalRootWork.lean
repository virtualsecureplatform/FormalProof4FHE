module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalObservationRisk
public import FormalProof4FHE.HasteBoots.NativeRootFamilyMaskedRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

/-- One unit per observation, plus the byte length of each observed oracle input. -/
def observationWork (log : List Observation) : ℕ := log.length + ClosedByteMachineRootBudget.inputWork log

/-- The shared root failure of an arbitrary terminating oracle program is
priced by the expected size of its transcript. The cutoff is only used in
the proof, so large but infrequent executions remain covered. -/
theorem program_root_risk {A : Type} (prog : Program A) (dummy : Digest) :
    law {w | NativeRootFamilyLifetime.Bad dummy (run prog w).run.2} ≤
      (1/(2 : ENNReal)^159) * ∫⁻ w, (observationWork (run prog w).run.2 : ENNReal) ∂law := by
  let T : ℕ := 2^160
  let enc := NativeGoldColumnAuthentication.encoding
  let size := fun w => (observationWork (run prog w).run.2 : ENNReal)
  have measured : Measurable size :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay prog) (fun packet => (observationWork packet.2 : ENNReal))
  have cover : {w | NativeRootFamilyLifetime.Bad dummy (run prog w).run.2} ⊆
      {w | (T : ENNReal) ≤ size w} ∪ {w | NativeRootFamilyMaskedRisk.MaskedFailure enc prog dummy T w} := by
    intro w bad
    by_cases high : (T : ENNReal) ≤ size w
    · exact Or.inl high
    right
    apply NativeRootFamilyMaskedRisk.maskedFailure_of_small enc prog dummy T w
    · intro pos
      have prefixLog := OracleProgramMachine.log_prefix_run pos prog w
      rw [OracleProgramMachine.take_run] at prefixLog
      have small : observationWork (run prog w).run.2 < T := Nat.cast_lt.mp (lt_of_not_ge high)
      exact ⟨(prefixLog.length_le.trans (Nat.le_add_right _ _)).trans_lt small,
        ((ReferenceLowProbability.inputWork_mono prefixLog).trans (Nat.le_add_left _ _)).trans_lt small⟩
    · intro safe
      exact (NativeRootFamilyHashStep.safe_iff_not_bad enc dummy w _ ((OracleProgram.run_replay prog).truthful w)).mp safe bad
  have low : law {w | NativeRootFamilyMaskedRisk.MaskedFailure enc prog dummy T w} ≤
      NativeRootFamilyMaskedRisk.cutoffRate T * ∫⁻ w, size w ∂law := by
    apply (NativeRootFamilyMaskedRisk.maskedFailure_le_charge enc prog dummy T).trans
    rw [←lintegral_const_mul _ measured]
    apply lintegral_mono
    intro w
    apply (NativeRootFamilyMaskedRisk.maskedCharge_le_log enc prog dummy T w).trans
    rw [mul_comm]
    exact mul_le_mul' le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have high := meas_ge_le_lintegral_div (μ := law) measured.aemeasurable
    (by positivity : (T : ENNReal) ≠ 0) (ENNReal.natCast_ne_top T)
  apply (((measure_mono cover).trans (measure_union_le _ _)).trans (add_le_add high low)).trans
  rw [div_eq_mul_inv,mul_comm _ (T : ENNReal)⁻¹,←add_mul,←one_div]
  exact mul_le_mul' PrivateCoinByteRootWork.rate_160 le_rfl

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def externalOracleWork (e : Tape × World) : ENNReal :=
  ⨆ n : ℕ, (observationWork (history ctx.bundle (setup ctx key decode) a e n) : ENNReal)

theorem external_root_work (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} ≤
      (1/(2 : ENNReal)^159) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  intro pre μ
  let fail := fun n => {e | NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)}
  have grow : Monotone fail := by
    apply monotone_nat_of_le_succ
    intro n e bad
    apply NativeRootFamilyAudit.bad_persistent dummy e.2 _ _ ((OracleProgram.run_replay (prefixProgram ctx.bundle pre a e.1 (n+1))).truthful e.2) _ bad
    simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact ⟨_,rfl⟩
  rw [show {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} = ⋃ n, fail n by ext; simp [fail],grow.measure_iUnion]
  apply iSup_le
  intro n
  let prog := fun t => prefixProgram ctx.bundle pre a t n
  have replay := fun t => OracleProgram.run_replay (prog t)
  have finite := prefix_finite ctx.bundle pre a n
  have hm := PrivateCoinScores.event_measurable replay finite (fun packet => NativeRootFamilyLifetime.Bad dummy packet.2)
  let size := fun (e : Tape × World) => (observationWork (history ctx.bundle pre a e n) : ENNReal)
  have sm : Measurable size := PrivateCoinScores.score_measurable replay finite (fun packet => (observationWork packet.2 : ENNReal))
  apply le_trans _ (mul_le_mul' (le_rfl : (1/(2 : ENNReal)^159) ≤ _) (lintegral_mono (fun e => le_iSup
    (fun j => (observationWork (history ctx.bundle pre a e j) : ENNReal)) n)))
  change (coins.prod law) (fail n) ≤ (1/(2 : ENNReal)^159) * ∫⁻ e, size e ∂(coins.prod law)
  rw [Measure.prod_apply hm,lintegral_prod _ sm.aemeasurable,←lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono (fun t => program_root_risk (prog t) dummy)

/-- Direct adaptive risk bound. The root, receipt and opening terms are all
priced by execution quantities. The final event names the first residual stage. -/
theorem external_transcript_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstStageFailure ctx key decode a dummy e} := by
  intro pre μ
  have sub : {e | ∃ n, badAt ctx.bundle pre a e n} ⊆ {e | openingFailure ctx key decode a dummy e} ∪
      {e | firstStageFailure ctx key decode a dummy e} := fun e => bad_opening_or_stage ctx key decode a dummy e primitive
  apply ((measure_mono sub).trans (measure_union_le _ _)).trans
  apply add_le_add _ le_rfl
  apply ((measure_mono (opening_failure_subset ctx key decode a dummy)).trans (measure_union_le _ _)).trans
  have secondary := (measure_union_le _ _).trans (add_le_add (external_early_receipts ctx key decode a coins)
    (opening_hits_lifetime ctx key decode a coins dummy))
  apply (add_le_add (external_root_work ctx key decode a coins dummy) secondary).trans_eq
  ac_rfl

/-- A concrete sufficient budget. At most 57 verifier observations per paid byte
eliminates opening excess. A lifetime oracle-volume factor of 2^26 covers both
root and receipt risk within one sixteenth of the scaled work. -/
theorem work_128_of_transcript_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W →
    (2 : ENNReal)^128 * μ {e | firstStageFailure ctx key decode a dummy e} ≤ (7/8 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume stages
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W := by
    apply le_trans _ volume
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have risk := external_transcript_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  have priced := risk.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count))
    (mul_le_mul' le_rfl volume)) le_rfl)
  apply (mul_le_mul_of_nonneg_left priced (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add]
  apply (add_le_add le_rfl stages).trans
  change (2 : ENNReal)^128 * (1/2^132*W + 1/2^255*(2^26*W) + 1/2^159*(2^26*W)) + (7/8)*W ≤ W
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc,←add_mul]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
