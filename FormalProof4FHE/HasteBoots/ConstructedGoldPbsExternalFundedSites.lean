module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalCleanCosts
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalReceiptWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory ProbabilityTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

private def paidSite (n k : ℕ) : Set (Tape × World) := {e | k < 16*paidWork ctx key decode a n e}

private theorem site_measurable (n k : ℕ) : MeasurableSet (paidSite ctx key decode a n k) :=
  measurableSet_lt measurable_const (measurable_const.mul (paidWork_measurable ctx key decode a n))

private theorem site_fixed (n k : ℕ) (t : Tape) (w other : World)
    (same : batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k) :
    (t,other) ∈ paidSite ctx key decode a n k ↔ (t,w) ∈ paidSite ctx key decode a n k := by
  simp only [paidSite,Set.mem_ofPred_eq,paidWork_fixed ctx key decode a n k t w other same]

private theorem gated_site (coins : Measure Tape) (n k : ℕ) (gate hit : Set (Tape × World)) (rate : ENNReal)
    (finiteRate : rate ≠ ⊤) (hm : MeasurableSet gate) (meas : MeasurableSet hit)
    (fixed : ∀ t w other, batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k →
      ((t,other) ∈ gate ↔ (t,w) ∈ gate))
    (charge : ∀ t w, (t,w) ∈ gate →
      (law[|{other | batchPacket ctx key decode a (t,other) n k = batchPacket ctx key decode a (t,w) n k}])
        (Prod.mk t ⁻¹' hit) ≤ rate) :
    (coins.prod law) (gate ∩ hit) ≤ rate*(coins.prod law) gate := by
  classical
  rw [Measure.prod_apply (hm.inter meas),Measure.prod_apply hm,←lintegral_const_mul' _ _ finiteRate]
  apply lintegral_mono
  intro t
  let p := primitivePrefix ctx.bundle (setup ctx key decode) a t n k
  let active := fun packet => ∃ w, (p w).run = packet ∧ (t,w) ∈ gate
  have eqn (w : World) : active (p w).run ↔ (t,w) ∈ gate :=
    ⟨fun ⟨other,s,h⟩ => (fixed t w other s).mp h,fun h => ⟨w,rfl,h⟩⟩
  have rep := primitive_replay ctx.bundle (setup ctx key decode) a t n k
  apply (OracleHistoryComposition.event_le_packetCharge rep law (Prod.mk t ⁻¹' (gate ∩ hit))
    (fun packet => if active packet then rate else 0) ?_).trans
  · have indicator : (fun w => if active (p w).run then rate else 0) = (Prod.mk t ⁻¹' gate).indicator (fun _ => rate) := by
      funext w; simp only [eqn,Set.indicator,Set.mem_preimage]
    change (∫⁻ w, (if active (p w).run then rate else 0) ∂law) ≤ rate*law (Prod.mk t ⁻¹' gate)
    rw [indicator]
    have slice : MeasurableSet (Prod.mk t ⁻¹' gate) := hm.preimage (measurable_const.prodMk measurable_id)
    exact (lintegral_indicator_const slice rate).le
  · intro w
    change _ ≤ if active (p w).run then rate else 0
    by_cases yes : (t,w) ∈ gate
    · rw [ite_eq_left ((eqn w).mpr yes)]
      exact (measure_mono (s := Prod.mk t ⁻¹' (gate ∩ hit)) (t := Prod.mk t ⁻¹' hit) (fun _ h => h.2)).trans (charge t w yes)
    · rw [ite_eq_right (fun h => yes ((eqn w).mp h))]
      change (law[|{o | (p o).run = (p w).run}]) {o | (t,o) ∈ gate ∧ (t,o) ∈ hit} ≤ 0
      rw [NativeShakeProjection.conditional_event_congr rep w (fun o => (t,o) ∈ gate ∧ (t,o) ∈ hit) (fun _ => False) (fun other same =>
        ⟨fun h => yes ((fixed t w other same).mp h.1),False.elim⟩)]
      simp

private theorem funded_opening_site (coins : Measure Tape) (n k : ℕ) (kind : OpeningKind) (role : Fin 4) (dummy : Digest) :
    let gate := paidSite ctx key decode a n k
    (coins.prod law) (gate ∩ openingHit ctx key decode a kind role n k dummy) ≤ openingRate*(coins.prod law) gate := by
  intro gate
  have hm := site_measurable ctx key decode a n k
  have fixed := site_fixed ctx key decode a n k
  cases kind with
  | batch => exact gated_batch_product ctx key decode a coins n k role dummy gate hm fixed
  | single =>
    let p := fun t => primitivePrefix ctx.bundle (setup ctx key decode) a t n k
    let target := singleTarget ctx role
    let o := singleOrigin ctx role
    let r := NativeBrakedownCalibration.radius .goldilocks (singleRole ctx role)
    let step := @OracleProgramMachine.step PrivateCoinByteMachine.State
    have replay := fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k
    have measured := measurable_packet_slices p replay (primitive_finite _ _ _ n k) (singleHazard ctx role dummy) (fun t =>
      (SingleOpeningFieldProximity.event_measurable dummy target o.primitive r target.transcript.profile step (replay t)).union
      (SingleOpeningProfileColumnExposure.event_measurable (replay t) dummy target o.primitive target.transcript.profile step r))
    apply gated_site ctx key decode a coins n k gate _ openingRate (by unfold openingRate; finiteness) hm measured fixed
    intro t w _
    apply (single_prefix_charge ctx key decode a t n k w role dummy).trans
    split <;> simp

private theorem funded_receipt_site (coins : Measure Tape) (n k threshold : ℕ) (kind : OpeningKind) :
    let gate := paidSite ctx key decode a n k
    let p := fun e => batchPacket ctx key decode a e n k
    (coins.prod law) (gate ∩ {e | (p e).2.length < threshold ∧ receiptTest kind (p e) e.2}) ≤
      PrivateCoinByteReceiptWork.rate threshold*(coins.prod law) gate := by
  intro gate p
  let small := {e : Tape × World | (p e).2.length < threshold}
  let hit := {e : Tape × World | receiptTest kind (p e) e.2}
  let past := fun t => primitivePrefix ctx.bundle (setup ctx key decode) a t n k
  have rep := fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k
  have finite := primitive_finite ctx.bundle (setup ctx key decode) a n k
  have sm : MeasurableSet small := PrivateCoinScores.event_measurable rep finite (fun v => v.2.length < threshold)
  have measured : MeasurableSet hit := measurable_packet_slices past rep finite (receiptTest kind) (by
    intro t
    cases kind with
    | batch => exact NativeEarlyReceiptBound.event_measurable (rep t) _ _
    | single => exact SingleOpeningEarlyReceiptBound.event_measurable (rep t) _ _)
  change (coins.prod law) (gate ∩ (small ∩ hit)) ≤ _
  rw [←Set.inter_assoc]
  apply (gated_site ctx key decode a coins n k (gate ∩ small) hit _ (by unfold PrivateCoinByteReceiptWork.rate; finiteness)
    ((site_measurable ctx key decode a n k).inter sm) measured ?_ ?_).trans
    (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left))
  · intro t w other eqn
    change (_ ∧ (p (t,other)).2.length < _) ↔ (_ ∧ (p (t,w)).2.length < _)
    rw [show p (t,other) = _ from eqn]
    exact and_congr_left' (site_fixed ctx key decode a n k t w other eqn)
  · intro t w yes
    have cap := low_score_le threshold kind (p (t,w))
    rw [lowReceiptScore,ite_eq_left (show (p (t,w)).2.length < threshold from yes.2)] at cap
    apply le_trans _ cap
    cases kind with
    | batch => exact NativeEarlyReceiptBound.conditional_bound (rep t) _ _ w
    | single => exact SingleOpeningEarlyReceiptBound.conditional_bound (rep t) _ _ w

/-- Summing the opportunities charges the exact price of the original
machine ticks. Stopped zero-cost ticks contribute no positions. -/
private theorem site_sum (coins : Measure Tape) :
    let μ := coins.prod law
    (∑' n, ∑' k, μ (paidSite ctx key decode a n k)) ≤
      16*expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  intro μ
  let gates := paidSite ctx key decode a
  have sm n k : Measurable ((gates n k).indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator (site_measurable ctx key decode a n k)
  have per (n) (e : Tape × World) : (∑' k, (gates n k).indicator (fun _ => (1 : ENNReal)) e) =
      16*(paidWork ctx key decode a n e : ENNReal) := by
    let cap := 16*paidWork ctx key decode a n e
    rw [tsum_eq_sum (s := Finset.range cap) (fun k hk => Set.indicator_of_notMem (by simpa [gates,paidSite,cap] using hk) _)]
    simp only [gates,paidSite,Set.indicator,Set.mem_ofPred_eq]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ENNReal)) (fun k hk => ite_eq_left (Finset.mem_range.mp hk))]
    simp [cap]
  have eqn n k : μ (gates n k) = ∫⁻ e, (gates n k).indicator (fun _ => (1 : ENNReal)) e ∂μ := by
    rw [lintegral_indicator_const (site_measurable ctx key decode a n k),one_mul]
  change (∑' n, ∑' k, μ (gates n k)) ≤ _
  simp_rw [eqn,←lintegral_tsum (fun k => (sm _ k).aemeasurable)]
  unfold expectedServiceWork
  rw [←lintegral_tsum (fun n => (Measurable.tsum (sm n)).aemeasurable),←lintegral_const_mul' _ _ (by norm_num : (16 : ENNReal) ≠ ⊤)]
  apply lintegral_mono
  intro e
  simp_rw [per,ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (paidWork_total ctx key decode a e)

private def fundedHazards (dummy : Digest) : Set (Tape × World) :=
  ⋃ n, ⋃ k, ⋃ i : OpeningKind × Fin 4,
    paidSite ctx key decode a n k ∩ (openingHit ctx key decode a i.1 i.2 n k dummy ∪
      {e | (batchPacket ctx key decode a e n k).2.length < 2^180 ∧
        receiptTest i.1 (batchPacket ctx key decode a e n k) e.2})

set_option exponentiation.threshold 1024 in
private theorem funded_hazards_paid (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ (fundedHazards ctx key decode a dummy) ≤ (1/(2 : ENNReal)^133)*
      expectedServiceWork ctx.bundle (setup ctx key decode) a μ := by
  intro μ
  let gate := paidSite ctx key decode a
  let siteRate := openingRate + PrivateCoinByteReceiptWork.rate (2^180)
  have each (n k : ℕ) (i : OpeningKind × Fin 4) :
      μ (gate n k ∩ (openingHit ctx key decode a i.1 i.2 n k dummy ∪ {e | (batchPacket ctx key decode a e n k).2.length < 2^180 ∧
        receiptTest i.1 (batchPacket ctx key decode a e n k) e.2})) ≤ siteRate*μ (gate n k) := by
    rw [Set.inter_union_distrib_left]
    apply (measure_union_le _ _).trans
    exact (add_le_add (funded_opening_site ctx key decode a coins n k i.1 i.2 dummy)
      (funded_receipt_site ctx key decode a coins n k (2^180) i.1)).trans_eq (add_mul ..).symm
  have eight (x : ENNReal) : (∑' _ : OpeningKind × Fin 4, x) = 8*x := by
    rw [tsum_fintype]; simp [Fintype.card_prod,show Fintype.card OpeningKind = 2 by decide]
  unfold fundedHazards
  apply (measure_iUnion_le _).trans
  apply (tsum_le_tsum (fun n => (measure_iUnion_le _).trans (tsum_le_tsum
    (fun k => (measure_iUnion_le _).trans (tsum_le_tsum (each n k)))))).trans
  simp_rw [eight,←mul_assoc,ENNReal.tsum_mul_left]
  apply (mul_le_mul' le_rfl (site_sum ctx key decode a coins)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by dsimp [siteRate,openingRate,PrivateCoinByteReceiptWork.rate]; finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [siteRate,openingRate,PrivateCoinByteReceiptWork.rate,ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,Nat.cast_pow,Nat.cast_ofNat]
  norm_num

private theorem site_has_read (kind : OpeningKind) (role : Fin 4) (e : Tape × World) (n k : ℕ) (dummy : Digest)
    (hit : e ∈ openingHit ctx key decode a kind role n k dummy ∨ receiptTest kind (batchPacket ctx key decode a e n k) e.2) :
    k < tickObservations ctx key decode a n e := by
  by_contra! past
  let old := (run (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2).run.1
  let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
  let p := batchPacket ctx key decode a e n k
  have absent : CausalSeedExposure.request OracleProgramMachine.step p.1 = none :=
    ProgramObservationClock.request_after_length prog e.2 k past
  have first : CausalStreamExposure.firstRead OracleProgramMachine.step p = none := by
    simp only [CausalStreamExposure.firstRead,absent]
  rcases hit with bad | bad
  · cases kind with
    | batch =>
      have eligible := batchAt_eligible ctx key decode a e n k role dummy bad
      change batchEligible ctx role p at eligible
      simp [batchEligible,NativeGoldBatchFieldExposure.select,NativeGoldBatchProfileColumnExposure.select,first] at eligible
    | single =>
      change singleHazard ctx role dummy p e.2 at bad
      simp [singleHazard,SingleOpeningFieldProximity.event,SingleOpeningFieldExposure.event,
        SingleOpeningProfileColumnExposure.event,SingleOpeningFieldExposure.select,SingleOpeningProfileColumnExposure.select,first] at bad
  · cases kind with
    | batch =>
      obtain ⟨fuel,fail⟩ := bad
      change NativeEarlyReceiptBound.finiteEvent _ fuel _ p e.2 at fail
      simp only [NativeEarlyReceiptBound.finiteEvent,NativeFreshReceiptDigest.program,NativeEarlyReceiptPrefixRisk.select,
        first,NativeEarlyReceiptBound.matching] at fail
      exact fail
    | single =>
      obtain ⟨fuel,fail⟩ := bad
      change SingleOpeningEarlyReceiptBound.finiteEvent _ fuel _ p e.2 at fail
      simp only [SingleOpeningEarlyReceiptBound.finiteEvent,SingleOpeningFreshReceiptDigest.program,SingleOpeningEarlyReceiptPrefixRisk.select,
        first,SingleOpeningEarlyReceiptBound.matching] at fail
      exact fail

section
open ConstructedGoldPbsExternalPacketCodec (decode)
variable (initial : M)
    (profile : ctx.bundle.specification = ClassicalGoldRoleBundleExists.calibrated)
    (single : ∀ p ws m v, (run (ctx.single p ws m) v).run.2 = [])
    (batch : ∀ p ws m v, (run (ctx.batch p ws m) v).run.2 = [])
    (small : ctx.lookupFuel ≤ 1024 ∧ ctx.equalityFuel ≤ 8192 ∧ ctx.scalarFuel ≤ 512)
include profile single batch small

/-- All primitive opening failures on fast service histories, including both
receipt modes, all eight role tests and the shared Merkle root event. -/
theorem clean_openings_paid (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial)
    let μ := coins.prod law
    μ {e | FastHistory ctx key initial a e ∧ e ∈ primitiveOpening ctx key (ConstructedGoldPbsExternalPacketCodec.decode initial) a dummy} ≤
      (1/(2 : ENNReal)^130)*expectedServiceWork ctx.bundle pre a μ := by
  intro pre μ
  let dec := ConstructedGoldPbsExternalPacketCodec.decode initial
  let root := {e | FastHistory ctx key initial a e ∧ ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)}
  let high := {e | FastHistory ctx key initial a e ∧ ∃ n, 2^180 ≤ (history ctx.bundle pre a e n).length}
  let low := fundedHazards ctx key dec a dummy
  have cover : {e | FastHistory ctx key initial a e ∧ e ∈ primitiveOpening ctx key dec a dummy} ⊆ root ∪ (high ∪ low) := by
    rintro e ⟨fast,rootHit | early | opened⟩
    · exact Or.inl ⟨fast,rootHit⟩
    all_goals
      right
      by_cases large : ∃ n, 2^180 ≤ (history ctx.bundle pre a e n).length
      · exact Or.inl ⟨fast,large⟩
      right
      have found (n k : ℕ) (kind : OpeningKind) (role : Fin 4)
          (hit : e ∈ openingHit ctx key dec a kind role n k dummy ∨ receiptTest kind (batchPacket ctx key dec a e n k) e.2) :
          e ∈ low := by
        have atRead := site_has_read ctx key dec a kind role e n k dummy hit
        have funded : e ∈ paidSite ctx key dec a n k := atRead.trans_le (clean_tick_count ctx key initial a profile single batch small n e fast)
        have len : (batchPacket ctx key dec a e n k).2.length ≤ (history ctx.bundle pre a e (n+1)).length := by
          let old := (run (prefixProgram ctx.bundle pre a e.1 n) e.2).run.1
          let prog := advanceProgram ctx.bundle old.1 a e.1 old.2
          have shorter := OracleProgramMachine.log_prefix_run k prog e.2
          rw [OracleProgramMachine.take_run] at shorter
          rw [history_length_succ ctx key dec a n e]
          change (history ctx.bundle pre a e n ++ (OracleProgram.runPrefix k prog e.2).run.2).length ≤ _ + (run prog e.2).run.2.length
          rw [List.length_append]
          exact Nat.add_le_add_left shorter.length_le _
        have short := lt_of_le_of_lt len (Nat.lt_of_not_ge (fun h => large ⟨n+1,h⟩))
        exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr
          ⟨(kind,role),funded,hit.imp_right (fun h => ⟨short,h⟩)⟩⟩⟩
    · obtain ⟨n,k,one | many⟩ := early
      · exact found n k .single 0 (Or.inr one)
      · exact found n k .batch 0 (Or.inr ((ProfileMetadataErasure.receipt_event _ _ _ _ _).mp many))
    · obtain ⟨n,sub⟩ := Set.mem_iUnion.mp opened
      obtain ⟨k,sub⟩ := Set.mem_iUnion.mp sub
      obtain ⟨i,hit⟩ := Set.mem_iUnion.mp sub
      exact found n k i.1 i.2 (Or.inl hit)
  have roots := clean_root_risk ctx key initial a profile single batch small coins dummy
  have large := large_clean_history_paid ctx key initial a profile single batch small coins
  have funded := funded_hazards_paid ctx key dec a coins dummy
  apply ((measure_mono cover).trans (measure_union_le root (high ∪ low))).trans
  apply (add_le_add roots ((measure_union_le high low).trans (add_le_add large funded))).trans
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_mul,ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow]
  norm_num

end

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
