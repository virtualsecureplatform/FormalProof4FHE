module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningRates
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def openingReads (n : ℕ) (e : Tape × World) : ENNReal :=
  ∑' k, ∑' i : OpeningKind × Fin 4, (openingGate ctx key decode a i.1 i.2 n k).indicator (fun _ => 1) e

theorem openingReads_measurable (n : ℕ) : Measurable (openingReads ctx key decode a n) := by
  apply Measurable.tsum
  intro k
  apply Measurable.tsum
  exact fun i => measurable_const.indicator (openingGate_measurable ctx key decode a i.1 i.2 n k)

def openingExcess (n : ℕ) (e : Tape × World) : ENNReal :=
  openingReads ctx key decode a n e - 457 * paidWork ctx key decode a n e

def tickObservations (n : ℕ) (e : Tape × World) : ℕ :=
  let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
  (run (advanceProgram ctx.bundle old.1 a e.1 old.2) e.2).run.2.length

/-- A primitive observation can activate at most one gate for each parser and role. -/
theorem openingReads_le_observations (n : ℕ) (e : Tape × World) :
    openingReads ctx key decode a n e ≤ 8 * (tickObservations ctx key decode a n e : ENNReal) := by
  classical
  let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
  let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
  let len := (run prog e.2).run.2.length
  let unit := fun k (i : OpeningKind × Fin 4) => (openingGate ctx key decode a i.1 i.2 n k).indicator (fun _ => (1 : ENNReal)) e
  have absent (k) (after : len ≤ k) (i : OpeningKind × Fin 4) : unit k i = 0 := by
    apply Set.indicator_of_notMem
    have noRequest : CausalSeedExposure.request OracleProgramMachine.step (batchPacket ctx key decode a e n k).1 = none :=
      ProgramObservationClock.request_after_length prog e.2 k after
    have noRead : CausalStreamExposure.firstRead OracleProgramMachine.step (batchPacket ctx key decode a e n k) = none := by
      simp only [CausalStreamExposure.firstRead,noRequest]
    obtain ⟨kind,role⟩ := i
    cases kind <;> simp [openingGate,openingEligible,singleEligible,batchEligible,SingleOpeningFieldExposure.select,
      SingleOpeningProfileColumnExposure.select,NativeGoldBatchFieldExposure.select,NativeGoldBatchProfileColumnExposure.select,noRead]
  change (∑' k, ∑' i, unit k i) ≤ 8 * (len : ENNReal)
  rw [tsum_eq_sum (s := Finset.range len) (fun k hk => by simp [absent k (by simpa using hk)])]
  have each (k) : (∑' i, unit k i) ≤ 8 := by
    rw [tsum_fintype]
    apply (Finset.sum_le_sum (g := fun _ => (1 : ENNReal)) (fun i _ => ?_)).trans
    · simp [Fintype.card_prod,show Fintype.card OpeningKind = 2 by decide]
    · by_cases h : e ∈ openingGate ctx key decode a i.1 i.2 n k <;> simp [unit,h]
  apply (Finset.sum_le_sum (fun k _ => each k)).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_comm _ _).le

theorem ordinary_tick_observations (n : ℕ) (e : Tape × World)
    (ordinary : e ∉ sent ctx.bundle (setup ctx key decode) a n) :
    tickObservations ctx key decode a n e ≤ paidWork ctx key decode a n e := by
  let pre := setup ctx key decode
  let old := (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1
  have noCall : calls a old.2 = false := by
    change calls a (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1.2 = false
    rw [prefix_value (e := e)]
    simpa [sent] using ordinary
  change (run (advanceProgram ctx.bundle old.1 a e.1 old.2) e.2).run.2.length ≤ tickPrice a old.1 old.2
  simp only [advanceProgram,tickPrice,noCall,Bool.false_eq_true,ite_false]
  exact PrivateCoinByteLogWork.tick_log_le_cost _ _ _ _ _

theorem ordinary_opening_excess (n : ℕ) (e : Tape × World)
    (ordinary : e ∉ sent ctx.bundle (setup ctx key decode) a n) :
    openingExcess ctx key decode a n e = 0 := by
  apply tsub_eq_zero_of_le
  exact (openingReads_le_observations ctx key decode a n e).trans (mul_le_mul' (by norm_num)
    (Nat.cast_le.mpr (ordinary_tick_observations ctx key decode a n e ordinary)))

/-- A bound on the actual verification program for every request, including rejections. -/
def verifierLengthBound (factor : ℕ) : Prop :=
  ∀ (w : World) (bytes : Input), (run (verifyProgram ctx.bundle (run (setup ctx key decode) w).run.1 bytes) w).run.2.length ≤
    factor * (1 + bytes.length)

theorem tick_observations_of_verifier_length (factor : ℕ) (positive : 1 ≤ factor)
    (bounded : verifierLengthBound ctx key decode factor) (n : ℕ) (e : Tape × World) :
    tickObservations ctx key decode a n e ≤ factor * paidWork ctx key decode a n e := by
  by_cases call : e ∈ sent ctx.bundle (setup ctx key decode) a n
  · let d := (run (setup ctx key decode) e.2).run.1
    let s := state ctx.bundle d a e n
    have called : calls a s = true := call
    unfold tickObservations paidWork
    rw [prefix_value]
    change (run (advanceProgram ctx.bundle d a e.1 s) e.2).run.2.length ≤ factor * tickPrice a d s
    simp only [advanceProgram,tickPrice,called,↓reduceIte,OracleProgram.run_bind,ObservationReplay.run_bind,
      run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact bounded e.2 (s.machine.tapes 0)
  · exact (ordinary_tick_observations ctx key decode a n e call).trans (Nat.le_mul_of_pos_left _ positive)

/-- Even at eight tests per observation, 57 observations per paid byte fit the pooled allowance. -/
theorem opening_excess_of_verifier_length (bounded : verifierLengthBound ctx key decode 57)
    (n : ℕ) (e : Tape × World) : openingExcess ctx key decode a n e = 0 := by
  have bound := tick_observations_of_verifier_length ctx key decode a 57 (by decide) bounded n e
  have cost : 8 * tickObservations ctx key decode a n e ≤ 457 * paidWork ctx key decode a n e := by omega
  apply tsub_eq_zero_of_le
  apply (openingReads_le_observations ctx key decode a n e).trans
  exact_mod_cast cost

def openingHits (dummy : Digest) : Set (Tape × World) :=
  ⋃ n, ⋃ k, ⋃ i : OpeningKind × Fin 4, openingHit ctx key decode a i.1 i.2 n k dummy

/-- Single and batch openings draw on one allowance of 457 opportunities
per unit of attacker work. Any excess is counted on the actual execution. -/
theorem opening_hits_lifetime (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ (openingHits ctx key decode a dummy) ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle (setup ctx key decode) a μ +
      openingRate * ∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ := by
  intro μ
  let gate := openingGate ctx key decode a
  have measured (n k) (i : OpeningKind × Fin 4) : Measurable ((gate i.1 i.2 n k).indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator (openingGate_measurable ctx key decode a i.1 i.2 n k)
  have qty (n k) (i : OpeningKind × Fin 4) : μ (gate i.1 i.2 n k) =
      ∫⁻ e, (gate i.1 i.2 n k).indicator (fun _ => (1 : ENNReal)) e ∂μ := by
    rw [lintegral_indicator_const (openingGate_measurable ctx key decode a i.1 i.2 n k),one_mul]
  have count (n) : (∑' k, ∑' i : OpeningKind × Fin 4, μ (gate i.1 i.2 n k)) =
      ∫⁻ e, openingReads ctx key decode a n e ∂μ := by
    unfold openingReads
    rw [lintegral_tsum (fun k => (Measurable.tsum (measured n k)).aemeasurable)]
    simp_rw [qty,lintegral_tsum (fun i => (measured n _ i).aemeasurable)]
  have workMeas (n) : Measurable (fun e => (paidWork ctx key decode a n e : ENNReal)) :=
    measurable_from_nat.comp (paidWork_measurable ctx key decode a n)
  have total : (∑' n, ∫⁻ e, openingReads ctx key decode a n e ∂μ) ≤
      457 * expectedServiceWork ctx.bundle (setup ctx key decode) a μ + ∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ := by
    have split (n) : (∫⁻ e, openingReads ctx key decode a n e ∂μ) ≤
        457 * (∫⁻ e, (paidWork ctx key decode a n e : ENNReal) ∂μ) + ∫⁻ e, openingExcess ctx key decode a n e ∂μ := by
      rw [←lintegral_const_mul' _ _ (by finiteness),←lintegral_add_left (f := fun e => 457 * (paidWork ctx key decode a n e : ENNReal)) (measurable_const.mul (workMeas n)) (openingExcess ctx key decode a n)]
      exact lintegral_mono (fun _ => le_add_tsub)
    apply (ENNReal.tsum_le_tsum split).trans
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,←lintegral_tsum (fun n => (workMeas n).aemeasurable)]
    exact add_le_add (mul_le_mul' le_rfl (lintegral_mono (paidWork_total ctx key decode a))) le_rfl
  have risk (n k) : μ (⋃ i : OpeningKind × Fin 4, openingHit ctx key decode a i.1 i.2 n k dummy) ≤
      openingRate * ∑' i : OpeningKind × Fin 4, μ (gate i.1 i.2 n k) := by
    apply (measure_iUnion_le _).trans
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun i => opening_hit_rate ctx key decode a coins i.1 i.2 n k dummy)
  unfold openingHits
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (fun n => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (risk n)))).trans
  simp_rw [ENNReal.tsum_mul_left,count]
  apply (mul_le_mul' le_rfl total).trans
  rw [mul_add,←mul_assoc]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by unfold openingRate; finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [openingRate,div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
