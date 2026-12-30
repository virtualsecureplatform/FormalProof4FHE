module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalStageRisk
public import FormalProof4FHE.HasteBoots.ProgramEarlyReceiptWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run runPrefix)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def observationCount (e : Tape × World) : ENNReal :=
  ⨆ n : ℕ, ((history ctx.bundle (setup ctx key decode) a e n).length : ENNReal)

theorem observationCount_measurable : Measurable (observationCount ctx key decode a) :=
  Measurable.iSup (fun n => PrivateCoinScores.score_measurable
    (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle (setup ctx key decode) a t n))
    (prefix_finite _ _ _ n) (fun p => (p.2.length : ENNReal)))

theorem history_length_succ (n : ℕ) (e : Tape × World) :
    (history ctx.bundle (setup ctx key decode) a e (n+1)).length =
      (history ctx.bundle (setup ctx key decode) a e n).length + tickObservations ctx key decode a n e := by
  simp only [history,prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure,
    List.append_nil,List.length_append,tickObservations]

private theorem sum_ticks (e : Tape × World) :
    ∑' n, (tickObservations ctx key decode a n e : ENNReal) ≤ observationCount ctx key decode a e := by
  have total (n) : ∑ i ∈ Finset.range n, tickObservations ctx key decode a i e ≤
      (history ctx.bundle (setup ctx key decode) a e n).length := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,history_length_succ]; exact Nat.add_le_add_right ih _
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  exact (by exact_mod_cast total n : (∑ i ∈ Finset.range n, (tickObservations ctx key decode a i e : ENNReal)) ≤
    ((history ctx.bundle (setup ctx key decode) a e n).length : ENNReal)).trans
    (le_iSup (fun j => ((history ctx.bundle (setup ctx key decode) a e j).length : ENNReal)) n)

private theorem before_le_count (n k : ℕ) (e : Tape × World) :
    ((batchPacket ctx key decode a e n k).2.length : ENNReal) ≤ observationCount ctx key decode a e := by
  let pre := setup ctx key decode
  let old := (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1
  let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
  have shorter := OracleProgramMachine.log_prefix_run k prog e.2
  rw [OracleProgramMachine.take_run] at shorter
  apply le_trans _ (le_iSup (fun j => ((history ctx.bundle pre a e j).length : ENNReal)) (n+1))
  apply Nat.cast_le.mpr
  rw [history_length_succ]
  change (history ctx.bundle pre a e n ++ (runPrefix k prog e.2).run.2).length ≤ _ + (run prog e.2).run.2.length
  rw [List.length_append]
  exact Nat.add_le_add_left shorter.length_le _

private def receiptTest (kind : OpeningKind) (p : ExternalPacket) (w : World) : Prop :=
  match kind with
  | .single => SingleOpeningEarlyReceiptBound.event (fun _ => 0) OracleProgramMachine.step p w
  | .batch => NativeEarlyReceiptBound.event (fun _ => 0) OracleProgramMachine.step p w

private def receiptRisk (kind : OpeningKind) (p : ExternalPacket) : ENNReal :=
  match kind with
  | .single => SingleOpeningEarlyReceiptBound.risk OracleProgramMachine.step p
  | .batch => NativeEarlyReceiptBound.risk OracleProgramMachine.step p

private def lowReceiptScore (threshold : ℕ) (kind : OpeningKind) (p : ExternalPacket) : ENNReal :=
  if p.2.length < threshold then receiptRisk kind p else 0

private theorem low_score_le (threshold : ℕ) (kind : OpeningKind) (p : ExternalPacket) :
    lowReceiptScore threshold kind p ≤ PrivateCoinByteReceiptWork.rate threshold := by
  cases kind with
  | batch => exact ProgramEarlyReceiptWork.score_le threshold p
  | single =>
    unfold lowReceiptScore
    split
    next small =>
      cases h : SingleOpeningEarlyReceiptPrefixRisk.select OracleProgramMachine.step p with
      | none =>
        simp only [receiptRisk,SingleOpeningEarlyReceiptBound.risk,SingleOpeningEarlyReceiptPrefixRisk.risk,
          SingleOpeningFreshReceiptLifetime.risk,h,zero_add]
        exact zero_le
      | some v =>
        change SingleOpeningEarlyReceiptBound.risk _ p ≤ _
        rw [SingleOpeningEarlyReceiptBound.risk_selected _ _ v h]
        apply add_le_add _ le_rfl
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr ((PrivateCoinByteLogWork.guesses_le_log 72 _).trans small.le)) _
    next => exact zero_le

private theorem low_score_absent (threshold : ℕ) (kind : OpeningKind) (p : ExternalPacket)
    (absent : CausalSeedExposure.request OracleProgramMachine.step p.1 = none) :
    lowReceiptScore threshold kind p = 0 := by
  cases kind with
  | batch => exact ProgramEarlyReceiptWork.score_absent threshold p absent
  | single =>
    simp only [lowReceiptScore,receiptRisk,SingleOpeningEarlyReceiptBound.risk,SingleOpeningEarlyReceiptPrefixRisk.risk,
      SingleOpeningFreshReceiptLifetime.risk,SingleOpeningEarlyReceiptPrefixRisk.select,CausalStreamExposure.firstRead,
      absent,Option.bind_eq_bind,Option.bind_none,zero_add,ite_self]

private theorem low_receipt_bound (coins : Measure Tape) (threshold : ℕ) (kind : OpeningKind) (n k : ℕ) :
    let p := fun e => batchPacket ctx key decode a e n k
    let μ := coins.prod law
    μ {e | (p e).2.length < threshold ∧ receiptTest kind (p e) e.2} ≤
      ∫⁻ e, lowReceiptScore threshold kind (p e) ∂μ := by
  intro p μ
  let q := fun t => primitivePrefix ctx.bundle (setup ctx key decode) a t n k
  let replay := fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k
  have finite := primitive_finite ctx.bundle (setup ctx key decode) a n k
  have sm := PrivateCoinScores.score_measurable replay finite (lowReceiptScore threshold kind)
  have hm := measurable_packet_slices q replay finite (fun packet w => packet.2.length < threshold ∧ receiptTest kind packet w) (by
    intro t
    refine (OracleExecutionLaw.event_measurable (replay t) (fun packet => packet.2.length < threshold)).inter
      (s₂ := {w | receiptTest kind (q t w).run w}) ?_
    cases kind with
    | batch => exact NativeEarlyReceiptBound.event_measurable (replay t) _ _
    | single => exact SingleOpeningEarlyReceiptBound.event_measurable (replay t) _ _)
  rw [Measure.prod_apply hm,lintegral_prod _ sm.aemeasurable]
  apply lintegral_mono
  intro t
  apply MaskedOracleBound.bound (replay t) id (fun packet => packet.2.length < threshold)
    {w | receiptTest kind (q t w).run w} (receiptRisk kind)
  intro w
  cases kind with
  | batch => exact NativeEarlyReceiptBound.conditional_bound (replay t) _ _ w
  | single => exact SingleOpeningEarlyReceiptBound.conditional_bound (replay t) _ _ w

private theorem low_receipts_lifetime (coins : Measure Tape) (threshold : ℕ) (kind : OpeningKind) :
    let p := fun e n k => batchPacket ctx key decode a e n k
    let μ := coins.prod law
    μ {e | ∃ n k, (p e n k).2.length < threshold ∧ receiptTest kind (p e n k) e.2} ≤
      PrivateCoinByteReceiptWork.rate threshold * ∫⁻ e, observationCount ctx key decode a e ∂μ := by
  intro p μ
  let score := fun n k e => lowReceiptScore threshold kind (p e n k)
  have sm (n k) : Measurable (score n k) := PrivateCoinScores.score_measurable
    (fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k)
    (primitive_finite _ _ _ n k) (lowReceiptScore threshold kind)
  have per (n) (e : Tape × World) : (∑' k, score n k e) ≤
      PrivateCoinByteReceiptWork.rate threshold * (tickObservations ctx key decode a n e : ENNReal) := by
    let len := tickObservations ctx key decode a n e
    let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
    let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
    rw [tsum_eq_sum (s := Finset.range len) (fun k hk => by
      apply low_score_absent
      exact ProgramObservationClock.request_after_length prog e.2 k (show len ≤ k by simpa using hk))]
    apply (Finset.sum_le_sum (fun k _ => low_score_le threshold kind (p e n k))).trans_eq
    simp [len,nsmul_eq_mul,mul_comm]
  rw [show {e | ∃ n k, (p e n k).2.length < threshold ∧ receiptTest kind (p e n k) e.2} =
      ⋃ n, ⋃ k, {e | (p e n k).2.length < threshold ∧ receiptTest kind (p e n k) e.2} by ext; simp]
  apply (measure_iUnion_le _).trans
  apply (tsum_le_tsum (fun n => (measure_iUnion_le _).trans
    (tsum_le_tsum (fun k => low_receipt_bound ctx key decode a coins threshold kind n k)))).trans
  change (∑' n, ∑' k, ∫⁻ e, score n k e ∂μ) ≤ _
  simp_rw [←lintegral_tsum (fun k => (sm _ k).aemeasurable)]
  rw [←lintegral_tsum (fun n => (Measurable.tsum (sm n)).aemeasurable),
    ←lintegral_const_mul' _ _ (by unfold PrivateCoinByteReceiptWork.rate; finiteness)]
  apply lintegral_mono
  intro e
  apply (tsum_le_tsum (fun n => per n e)).trans
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (sum_ticks ctx key decode a e)

/-- The lifetime early-receipt probability of both opening modes is bounded by
the expected number of oracle observations, including setup and rejected calls.
The threshold used to prove the rate imposes no cap on execution. -/
theorem external_early_receipts (coins : Measure Tape) :
    let μ := coins.prod law
    μ {e | ∃ n k, singleEarlyAt ctx key decode a e n k ∨ earlyReceiptAt ctx key decode a e n k} ≤
      (1/(2 : ENNReal)^255) * ∫⁻ e, observationCount ctx key decode a e ∂μ := by
  intro μ
  let T : ℕ := 2^256
  let obs := observationCount ctx key decode a
  let low := fun kind => {e | ∃ n k, (batchPacket ctx key decode a e n k).2.length < T ∧
    receiptTest kind (batchPacket ctx key decode a e n k) e.2}
  have sub : {e | ∃ n k, singleEarlyAt ctx key decode a e n k ∨ earlyReceiptAt ctx key decode a e n k} ⊆
      {e | (T : ENNReal) ≤ obs e} ∪ (low .single ∪ low .batch) := by
    rintro e ⟨n,k,bad⟩
    by_cases high : (T : ENNReal) ≤ obs e
    · exact Or.inl high
    have small := Nat.cast_lt.mp (lt_of_le_of_lt (before_le_count ctx key decode a n k e) (lt_of_not_ge high))
    rcases bad with h | h
    · exact Or.inr (Or.inl ⟨n,k,small,h⟩)
    · exact Or.inr (Or.inr ⟨n,k,small,(ProfileMetadataErasure.receipt_event _ _ _ _ _).mp h⟩)
  have high := meas_ge_le_lintegral_div (μ := μ) (observationCount_measurable ctx key decode a).aemeasurable
    (by positivity : (T : ENNReal) ≠ 0) (ENNReal.natCast_ne_top T)
  have both := (measure_union_le (low .single) (low .batch)).trans (add_le_add
    (low_receipts_lifetime ctx key decode a coins T .single) (low_receipts_lifetime ctx key decode a coins T .batch))
  apply (((measure_mono sub).trans (measure_union_le _ _)).trans (add_le_add high both)).trans
  rw [div_eq_mul_inv,mul_comm _ (T : ENNReal)⁻¹,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have rate : ((2 : NNReal)^256)⁻¹ + ((2^256/2^576 + 1/2^512) + (2^256/2^576 + 1/2^512)) ≤
      1/(2 : NNReal)^255 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [show (2 : ℝ)^576 = ((2 : ℝ)^192)^3 by rw [← pow_mul],
      show (2 : ℝ)^512 = ((2 : ℝ)^128)^4 by rw [← pow_mul]]
    norm_num
  have cast := ENNReal.coe_le_coe.mpr rate
  have nz : (2 : NNReal) ≠ 0 := by norm_num
  simp only [ENNReal.coe_add,ENNReal.coe_div (pow_ne_zero 576 nz),ENNReal.coe_div (pow_ne_zero 512 nz),
    ENNReal.coe_div (pow_ne_zero 255 nz),ENNReal.coe_inv (pow_ne_zero 256 nz),ENNReal.coe_pow,ENNReal.coe_one,ENNReal.coe_ofNat] at cast
  simpa only [T,PrivateCoinByteReceiptWork.rate,Nat.cast_pow,Nat.cast_ofNat] using cast

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
