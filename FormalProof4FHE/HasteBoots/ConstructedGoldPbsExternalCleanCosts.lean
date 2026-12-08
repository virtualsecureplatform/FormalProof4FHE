module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTraceAgreement
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open InputIndexedOracle (World law)
open NativeTranscript (Observation)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalSetup (Key setup)
open ConstructedGoldPbsExternalPacketCodec (decode)
open ConstructedGoldClassicalStandardEntry (Context)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (initial : M) (a : Machine)

abbrev FastHistory (e : Tape × World) := ∀ n, ¬Slow (history ctx.bundle (setup ctx key (decode initial)) a e n) e.2

variable (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
include profile single batch small

theorem clean_tick_count (n : ℕ) (e : Tape × World) (fast : FastHistory ctx key initial a e) :
    tickObservations ctx key (decode initial) a n e ≤ 16*paidWork ctx key (decode initial) a n e := by
  let pre := setup ctx key (decode initial)
  by_cases call : e ∈ sent ctx.bundle pre a n
  · let d := (run pre e.2).run.1
    let s := state ctx.bundle d a e n
    let bytes := s.machine.tapes 0
    have called : calls a s = true := call
    have logs : history ctx.bundle pre a e (n+1) = history ctx.bundle pre a e n ++ wireLog ctx key initial e.2 bytes := by
      simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value (e := e),advanceProgram,
        show calls a (state ctx.bundle (run pre e.2).run.1 a e n) = true from called,↓reduceIte,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil,wireLog,pre,bytes,s,d]
    have clean := fast (n+1)
    change ¬Slow (history ctx.bundle pre a e (n+1)) e.2 at clean
    rw [logs] at clean
    have safe : ¬Slow (wireLog ctx key initial e.2 bytes) e.2 :=
      ConstructedGoldPbsExternalOpeningCost.safe_of_subset clean (List.subset_append_right ..)
    have charge := (wire_work_through_extraction ctx key initial e.2 bytes (calibrated_stage_quota _ profile .coefficients)
      (calibrated_stage_quota _ profile .helper) (calibrated_stage_quota _ profile .finalInput)
      (calibrated_stage_quota _ profile .finalHelper) single batch (bounded_lookup_remainder_empty ctx key initial _ _ small) safe).1
    change (run (verifyProgram ctx.bundle d bytes) e.2).run.2.length ≤ _ at charge
    simp only [tickObservations,paidWork,prefix_value]
    change (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2.length ≤ 16*tickPrice a d s
    simpa only [advanceProgram,tickPrice,called,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil] using charge
  · have h := ordinary_tick_observations ctx key (decode initial) a n e call
    omega

/-- Histories large enough to have 2^180 earlier observations consume at
most 2^-152 of expected caller work in the lifetime probability estimate. -/
theorem large_clean_history_paid (coins : Measure Tape) :
    let pre := setup ctx key (decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ ∃ n, 2^180 ≤ (history ctx.bundle pre a e n).length} ≤
      ((1/(2 : ENNReal)^180)*2^28)*expectedServiceWork ctx.bundle pre a μ := by
  apply clean_volume_risk_on ctx key initial a profile single batch small coins _
    (fun log _ => 2^180 ≤ log.length) _ (fun _ h => h) _ _
  · intro e n _ h
    rw [history_length_succ]
    exact h.trans (Nat.le_add_right _ _)
  · intro p
    let cost := fun w => (observationWork (run p w).run.2 : ENNReal)
    have measured : Measurable cost := OracleExecutionLaw.score_measurable (OracleProgram.run_replay p)
      (fun packet => (observationWork packet.2 : ENNReal))
    have inc : {w | 2^180 ≤ (run p w).run.2.length} ⊆ {w | (2 : ENNReal)^180 ≤ cost w} := by
      intro w h
      change 2^180 ≤ (run p w).run.2.length at h
      change (2 : ENNReal)^180 ≤ (observationWork (run p w).run.2 : ENNReal)
      exact_mod_cast (show 2^180 ≤ observationWork (run p w).run.2 from h.trans (Nat.le_add_right _ _))
    apply ((measure_mono inc).trans (meas_ge_le_lintegral_div (μ := law) measured.aemeasurable
      (by positivity : (2 : ENNReal)^180 ≠ 0) (by finiteness))).trans_eq
    rw [div_eq_mul_inv,one_div,mul_comm]

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
