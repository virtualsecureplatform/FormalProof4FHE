module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBatchCoverage
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalFirst
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory ProbabilityTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

open OracleSpec OracleComp in
def externalRootCharge (dummy : Digest) (t : Tape) (n : ℕ) : ENNReal :=
  letI : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq
  let p := prefixProgram ctx.bundle (setup ctx key decode) a t n
  let shape := NativeMerkleShapeFamily.shape
  ExpectedHazard.charge
    (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) NativeGoldColumnAuthentication.encoding dummy shape)
    (CheckpointCollision.loss unifSpec shape)
    ((NativeRootFamilyFreeze.compile NativeParentLedger.empty p).run NativeShakeCache.empty) (CheckpointExecution.empty shape)

/-- The persistent root monitor pays once across all adaptive horizons. -/
theorem external_root_bound (coins : Measure Tape) (dummy : Digest) :
    let pre := setup ctx key decode
    (coins.prod law) {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} ≤
      ∫⁻ t, ⨆ n, externalRootCharge ctx key decode a dummy t n ∂coins := by
  intro pre
  let fail := fun n => {e | NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)}
  have hm (n : ℕ) : MeasurableSet (fail n) :=
    PrivateCoinScores.event_measurable (fun t => OracleProgram.run_replay (prefixProgram ctx.bundle pre a t n))
      (prefix_finite _ _ _ n) (fun r => NativeRootFamilyLifetime.Bad dummy r.2)
  have grow (t : Tape) : Monotone (fun n => Prod.mk t ⁻¹' fail n) := by
    apply monotone_nat_of_le_succ
    intro n w bad
    apply NativeRootFamilyAudit.bad_persistent dummy w _ _ ((OracleProgram.run_replay (prefixProgram ctx.bundle pre a t (n+1))).truthful w) _ bad
    simp only [prefixProgram,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact ⟨_,rfl⟩
  rw [show {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle pre a e n)} = ⋃ n, fail n by ext; simp [fail],
    Measure.prod_apply (MeasurableSet.iUnion hm)]
  apply lintegral_mono
  intro t
  change law (Prod.mk t ⁻¹' ⋃ n, fail n) ≤ _
  rw [Set.preimage_iUnion,(grow t).measure_iUnion]
  exact iSup_mono (fun n => NativeRootFamilyAudit.bad_le_charge dummy (prefixProgram ctx.bundle pre a t n))

def receiptCharge (e : Tape × World) (n k : ℕ) : ENNReal :=
  NativeEarlyReceiptBound.risk OracleProgramMachine.step (batchPacket ctx key decode a e n k)

theorem external_receipt_bound (coins : Measure Tape) (n k : ℕ) :
    (coins.prod law) {e | earlyReceiptAt ctx key decode a e n k} ≤
      ∫⁻ t, ∫⁻ w, receiptCharge ctx key decode a (t,w) n k ∂law ∂coins := by
  let pre := setup ctx key decode
  let p := fun t => primitivePrefix ctx.bundle pre a t n k
  let replay := fun t => primitive_replay ctx.bundle pre a t n k
  let id : Digest := fun _ => 0
  let test := NativeEarlyReceiptBound.event id (@OracleProgramMachine.step PrivateCoinByteMachine.State)
  have equal : {e | earlyReceiptAt ctx key decode a e n k} = {e : Tape × World | test (p e.1 e.2).run e.2} := by
    ext e
    exact ProfileMetadataErasure.receipt_event _ _ _ _ _
  have hm := measurable_packet_slices p replay (primitive_finite ctx.bundle pre a n k) test
    (fun t => NativeEarlyReceiptBound.event_measurable (replay t) id OracleProgramMachine.step)
  rw [equal,Measure.prod_apply hm]
  exact lintegral_mono (fun t => NativeEarlyReceiptBound.averaged_bound (replay t) id OracleProgramMachine.step)

/-- Count only parsed reads beyond the paid rank. The gate uses the prefix
before the read, so a rare result cannot influence its own exposure count. -/
def excessRead (role : Fin 4) (n k : ℕ) : Set (Tape × World) :=
  {e | batchEligible ctx role (batchPacket ctx key decode a e n k) ∧
    batchQuota role * paidWork ctx key decode a n e ≤ batchCount ctx key decode a role e n k}

private theorem excess_bound (coins : Measure Tape) (role : Fin 4) (n k : ℕ) (dummy : Digest) :
    let gate := excessRead ctx key decode a role n k
    (coins.prod law) (gate ∩ {e | batchAt ctx key decode a e n k role dummy}) ≤
      (1/(2 : ENNReal)^164 + 1/2^141) * (coins.prod law) gate := by
  intro gate
  have hm : MeasurableSet gate :=
    (PrivateCoinScores.event_measurable (fun t => primitive_replay ctx.bundle (setup ctx key decode) a t n k)
      (primitive_finite _ _ _ n k) (batchEligible ctx role)).inter
      (measurableSet_le (measurable_const.mul (paidWork_measurable ctx key decode a n)) (measurable_batchCount ctx key decode a role n k))
  apply gated_batch_product ctx key decode a coins n k role dummy gate hm
  intro t w other same
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [show batchPacket ctx key decode a (t,other) n k = _ from same,
    batchCount_fixed ctx key decode a role t n k w other same,paidWork_fixed ctx key decode a n k t w other same]

def batchRemainder (coins : Measure Tape) (dummy : Digest) : ENNReal :=
  let μ := coins.prod law
  (∫⁻ t, ⨆ n, externalRootCharge ctx key decode a dummy t n ∂coins) +
    ((∑' n, ∑' k, ∫⁻ t, ∫⁻ w, receiptCharge ctx key decode a (t,w) n k ∂law ∂coins) +
      (1/(2 : ENNReal)^164 + 1/2^141) * ∑' n, ∑' k, ∑' role, μ (excessRead ctx key decode a role n k))

def batchRiskBudget (coins : Measure Tape) (dummy : Digest) : ENNReal :=
  (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle (setup ctx key decode) a (coins.prod law) +
    batchRemainder ctx key decode a coins dummy

/-- A lifetime bound for every accepted false native batch witness in the
external experiment. Each residual term is an explicit oracle-monitor charge,
receipt charge, or expected count of excess eligible reads. -/
theorem external_root_or_batch_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | (∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e n)) ∨ wrongBatch ctx key decode a dummy e} ≤
      batchRiskBudget ctx key decode a coins dummy := by
  intro μ
  let pre := setup ctx key decode
  apply (root_or_wrong_batch_lifetime ctx key decode a coins dummy).trans
  unfold batchRiskBudget batchRemainder
  apply add_le_add le_rfl
  apply (measure_union_le _ _).trans
  apply add_le_add (external_root_bound ctx key decode a coins dummy)
  apply (measure_union_le _ _).trans
  apply add_le_add
  · rw [show {e | ∃ n k, earlyReceiptAt ctx key decode a e n k} = ⋃ n, ⋃ k, {e | earlyReceiptAt ctx key decode a e n k} by ext; simp]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun n =>
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (fun k => external_receipt_bound ctx key decode a coins n k))))
  · let hits := fun n k role => excessRead ctx key decode a role n k ∩ {e | batchAt ctx key decode a e n k role dummy}
    have sub : {e | verifierBatchOverflow ctx key decode a dummy e} ⊆ ⋃ n, ⋃ k, ⋃ role, hits n k role := by
      rintro e ⟨n,k,role,_,excess,bad⟩
      exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨role,⟨batchAt_eligible ctx key decode a e n k role dummy bad,excess⟩,bad⟩⟩⟩
    apply ((measure_mono sub).trans (measure_iUnion_le _)).trans
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    apply (measure_iUnion_le _).trans
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    apply (measure_iUnion_le _).trans
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun role => excess_bound ctx key decode a coins role n k dummy)

theorem external_batch_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | wrongBatch ctx key decode a dummy e} ≤
      batchRiskBudget ctx key decode a coins dummy := by
  exact (measure_mono (fun _ h => Or.inr h)).trans (external_root_or_batch_risk ctx key decode a coins dummy)

/-- The public-table batch-opening bound holds across all calibrated stages,
roots, schedulers, transcript profiles, and adaptive service submissions. -/
theorem public_batch_risk (coins : Measure Tape) (dummy : Digest) :
    (coins.prod law) {e | publicBatchError ctx key decode a dummy e} ≤ batchRiskBudget ctx key decode a coins dummy :=
  (measure_mono (fun e => public_batch_covered ctx key decode a dummy e)).trans
    (external_batch_risk ctx key decode a coins dummy)

/-- Apply the derived batch allowance to the first uncovered false
acceptance. The remaining scaled allowance is 489/1024 of expected work. -/
theorem work_128_of_batch_remainder (comparison : ConstructedGoldPbsMachineHistory.Adversary M) (dummy : Digest)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := comparison.coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    let other := {e | firstUncovered ctx.bundle pre a comparison e ∧ ¬publicBatchError ctx key decode a dummy e}
    PrivateCoinByteWork.expectedWork comparison.coins comparison.code comparison.publicData comparison.privateData ≤ W →
    (2 : ENNReal)^128 * (batchRemainder ctx key decode a comparison.coins dummy + μ other) ≤ (489/1024 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W other cost residual
  apply work_128_of_first_uncovered ctx.bundle pre a comparison
    (ConstructedGoldPbsExternalSetup.authenticated ctx key decode primitive) cost
  have sub : {e | firstUncovered ctx.bundle pre a comparison e} ⊆ {e | publicBatchError ctx key decode a dummy e} ∪ other := by
    intro e h
    by_cases bad : publicBatchError ctx key decode a dummy e
    · exact Or.inl bad
    · exact Or.inr ⟨h,bad⟩
  have prob := ((measure_mono (μ := μ) sub).trans (measure_union_le _ _)).trans
    (add_le_add (public_batch_risk ctx key decode a comparison.coins dummy) le_rfl)
  apply (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  change (2 : ENNReal)^128 * (1/2^132 * W + batchRemainder ctx key decode a comparison.coins dummy + μ other) ≤ _
  rw [add_assoc,mul_add,←mul_assoc]
  apply (add_le_add le_rfl residual).trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
