module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- The byte inputs to the oracle and the number of reads on a single request,
including requests that the verifier rejects. -/
def verifierVolumeBound (factor : ℕ) : Prop :=
  ∀ (w : World) (bytes : Input),
    observationWork (run (verifyProgram ctx.bundle (run (setup ctx key decode) w).run.1 bytes) w).run.2 ≤
      factor * (1 + bytes.length)

private theorem volume_append (xs ys : List Observation) :
    observationWork (xs ++ ys) = observationWork xs + observationWork ys := by
  simp only [observationWork,List.length_append,ClosedByteMachineRootBudget.inputWork_append]
  omega

/-- Setup is counted once. Ordinary machine instructions pay for both their
oracle input length and the observation itself, at a combined factor of two. -/
theorem prefix_volume_of_local_costs (factor : ℕ) (ordinary : 2 ≤ factor)
    (bounded : verifierVolumeBound ctx key decode factor) (e : Tape × World)
    (initial : observationWork (run (setup ctx key decode) e.2).run.2 ≤
      factor * (PrivateCoinByteMachine.initialise a.code a.privateData).work) (n : ℕ) :
    let pre := setup ctx key decode
    observationWork (history ctx.bundle pre a e n) ≤ factor * (state ctx.bundle (run pre e.2).run.1 a e n).work := by
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  have step (s : PrivateCoinByteMachine.State) :
      observationWork (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2 ≤ factor * tickPrice a d s := by
    by_cases send : calls a s = true
    · simp only [advanceProgram,tickPrice,send,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,run,
        CanonicalTranscriptSampler.run_pure,List.append_nil]
      exact bounded e.2 _
    · simp only [advanceProgram,tickPrice,send,observationWork]
      have bytes := PrivateCoinByteRootBudget.tick_inputWork_le a.code d.publicData e.1 s e.2
      have count := PrivateCoinByteLogWork.tick_log_le_cost a.code d.publicData e.1 s e.2
      exact (Nat.add_le_add count bytes).trans (by rw [←two_mul]; exact Nat.mul_le_mul_right _ ordinary)
  have cost (s : PrivateCoinByteMachine.State) : s.work + tickPrice a d s = (advance ctx.bundle d a e s).work := by
    unfold tickPrice advance
    split
    · rfl
    · rw [PrivateCoinByteMachine.tick_work_eq]
  change observationWork (history ctx.bundle pre a e n) ≤ factor * (state ctx.bundle d a e n).work
  induction n with
  | zero =>
    simpa only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,
      CanonicalTranscriptSampler.run_pure,List.append_nil,state] using initial
  | succ n ih =>
    have log : history ctx.bundle pre a e (n+1) = history ctx.bundle pre a e n ++
        (run (advanceProgram ctx.bundle d a e.1 (state ctx.bundle d a e n)) e.2).run.2 := by
      simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,prefix_value (e := e),run,
        CanonicalTranscriptSampler.run_pure,List.append_nil,d]
    rw [log,volume_append]
    exact (Nat.add_le_add ih (step _)).trans_eq (by rw [←Nat.mul_add,cost]; rfl)

theorem expected_volume_of_local_costs (μ : Measure (Tape × World)) (factor : ℕ) (ordinary : 2 ≤ factor)
    (bounded : verifierVolumeBound ctx key decode factor)
    (initial : ∀ w, observationWork (run (setup ctx key decode) w).run.2 ≤
      factor * (PrivateCoinByteMachine.initialise a.code a.privateData).work) :
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤
      factor * expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  unfold expectedServiceWork
  rw [←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top factor)]
  apply lintegral_mono
  intro e
  apply iSup_le
  intro n
  exact (by exact_mod_cast prefix_volume_of_local_costs ctx key decode a factor ordinary bounded e (initial e.2) n :
    (observationWork (history ctx.bundle (setup ctx key decode) a e n) : ENNReal) ≤
      (factor : ENNReal) * ((state ctx.bundle (run (setup ctx key decode) e.2).run.1 a e n).work : ENNReal)).trans
    (mul_le_mul' le_rfl (le_iSup (fun j => ((state ctx.bundle (run (setup ctx key decode) e.2).run.1 a e j).work : ENNReal)) n))

/-- Deployment-facing version with separate setup and per-request volume
budgets. Each budget refers to one program run. -/
theorem work_128_of_local_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (reads : verifierLengthBound ctx key decode 57)
    (bytes : verifierVolumeBound ctx key decode (2^26))
    (initial : ∀ w, observationWork (run (setup ctx key decode) w).run.2 ≤
      2^26 * (PrivateCoinByteMachine.initialise a.code a.privateData).work) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (2 : ENNReal)^128 * μ {e | firstBlindOrLookupFailure ctx key decode a dummy e} ≤ (13/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  apply work_128_of_blind_lookup_costs ctx key decode a coins dummy primitive reads
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    expected_volume_of_local_costs ctx key decode a (coins.prod law) (2^26) (by decide) bytes initial

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
