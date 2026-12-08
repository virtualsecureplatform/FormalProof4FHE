module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVolume
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle roleIndex)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeGoldAccumulatorArithmeticKernel (Hazard roundRate)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- An executable batch witness for any calibrated role on this prefix gives
the analytic witness used by the joint opening bound. -/
theorem executable_batch_covered (e : Tape × World) (n : ℕ) (role : Fin 4) (profile dummy : Digest)
    (witness : ClosedByteMachineExecutableSoundness.Witness M dummy (batchAnchor ctx role profile)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldRoleBundle.target ctx.bundle role).role) e.2
      (history ctx.bundle (setup ctx key decode) a e n)) : wrongBatch ctx key decode a dummy e := by
  let target := PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target ctx.bundle role) profile
  have built : NativeGoldBlockCode.build target.tables target.message target.block target.blowup = .ok witness.candidate.parameters.code := by
    rw [witness.sameParameters]
    exact target.constructed
  have unique : 2 * NativeBrakedownCalibration.radius .goldilocks target.role <
      2^(NativeGoldBlockCode.logSize witness.candidate.parameters.code) - witness.candidate.parameters.code.messageBlocks.val + 1 := by
    rw [witness.sameParameters]
    change 2 * NativeBrakedownCalibration.radius .goldilocks target.role <
      2^(NativeGoldBlockCode.logSize target.ctx.parameters.code) - target.ctx.parameters.code.messageBlocks.val + 1
    rw [target.compatible.height,target.compatible.message]
    generalize target.role = r
    cases r <;> decide +kernel
  exact ⟨n,role,profile,⟨ClosedByteMachineExecutableSoundness.toAnalysis witness _ _ _ _ built unique⟩⟩

def accumulatorFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n pos, Hazard M (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) ctx.bundle dummy pos e.2

theorem accumulator_estimate (dummy : Digest) :
    RelationEstimate ctx key decode a dummy (fun p w => ∃ pos, Hazard M p ctx.bundle dummy pos w) (1/(2 : ENNReal)^237) := by
  constructor
  · rintro e n clean ⟨pos,i,d,side,⟨v⟩⟩
    have safe : ¬GlobalReferenceBad.OtherBad (prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)) e.2 :=
      fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    exact ⟨pos,i,d,side,NativeGoldAccumulatorArithmeticKernel.continued v _
      (fun h => safe (Or.inr (Or.inr (Or.inl h)))) (fun h => safe (Or.inr (Or.inr (Or.inr h))))⟩
  · intro A p
    apply ((CompletedFirstReadKernel.bound p _ _ (NativeGoldAccumulatorArithmeticKernel.conditional M p ctx.bundle dummy)).trans
      (selected_bytes_bound p _)).trans
    apply mul_le_mul' _ le_rfl
    have small := NativeGoldNttCompressionKernel.production_rate
    rw [NativeGoldNttCompressionKernel.production_rate_eq] at small
    have raw : (64 : ENNReal)*roundRate ≤ 1/2^238 := by simpa only [roundRate,ZMod.card] using small
    calc
      (76 : ENNReal)*roundRate ≤ (2*64)*roundRate := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 2*(1/2^238) := by rw [mul_assoc]; exact mul_le_mul' le_rfl raw
      _ ≤ 1/2^237 := by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
        norm_num

theorem external_accumulator_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | accumulatorFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^237) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (accumulator_estimate ctx key decode a dummy).lifetime ctx key decode a coins

/-- The first wrong acceptance after charging the accumulator arithmetic and
duplicate-row checks. The same decoded packet supplies all witnesses. -/
def firstRemainingBlindOrLookup (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  ¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e ∧
  ¬switchFailure ctx key decode a dummy e ∧ ¬radixFailure ctx key decode a dummy e ∧ ¬accumulatorFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, (run (program c mem) e.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))) ∧
        let log := history ctx.bundle pre a e (n+1)
        let front := (ConstructedGoldClassicalKeySwitchEntry.nativeContext (original c) prior).front.input.proof
        ConstructedGoldPbsAccumulatorWork.Remaining c (ConstructedGoldPbsBlindSplit.tables dummy e.2 log c) ∨
          ConstructedGoldPbsRadixSplit.WrongLookup c.bundle dummy e.2 log front.coefficients.val front.decomposition.borrowRoots.val

theorem blind_accumulator_cases (dummy : Digest) (e : Tape × World) (failed : firstBlindOrLookupFailure ctx key decode a dummy e) :
    accumulatorFailure ctx key decode a dummy e ∨ firstRemainingBlindOrLookup ctx key decode a dummy e := by
  classical
  by_cases charged : accumulatorFailure ctx key decode a dummy e
  · exact Or.inl charged
  let pre := setup ctx key decode
  obtain ⟨clean,extract,switch,radix,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  refine Or.inr ⟨clean,extract,switch,radix,charged,n,first,c,mem,decoded,prior,reached,work,progress,verified,?_⟩
  rcases fault with blind | lookup
  · let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
    let source := ConstructedGoldPbsBlindSplit.tables dummy e.2 (run outer e.2).run.2 c
    by_cases remaining : ConstructedGoldPbsAccumulatorWork.Remaining c source
    · exact Or.inl remaining
    obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
    have calibrated : c.bundle = ctx.bundle :=
      (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans dec'))).trans pass.1
    have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
    have either : ConstructedGoldPbsBlindSplit.WrongArithmetic source ∨ ConstructedGoldPbsBlindSplit.WrongDuplicate source := by
      rcases blind with arith | link | transform | product | duplicate | rest
      · exact Or.inl arith
      · exact (remaining (Or.inl link)).elim
      · exact (remaining (Or.inr (Or.inl transform))).elim
      · exact (remaining (Or.inr (Or.inr (Or.inl product)))).elim
      · exact Or.inr duplicate
      · exact (remaining (Or.inr (Or.inr (Or.inr rest)))).elim
    let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original c).monomial.accumulator prior.prior.built prior.prior.radix
    have split : (∃ r ∈ prior.prior.progress.receipts, let runtime := r.call.context native.tables native.fieldFuel r.before
          ∃ prepared, ConstructedGoldNativeOpening.PublicWrong c.bundle .coefficients runtime dummy e.2 r.work prepared (run outer e.2).run.2) ∨
        NativeGoldAccumulatorArithmeticKernel.Charged M c.bundle dummy outer e.2 := by
      rcases either with arith | duplicate
      · rcases NativeGoldAccumulatorArithmeticKernel.standard_event c mem e.2 outer observed prior reached work progress verified dummy arith with
          ⟨r,member,_,wrong⟩ | bad
        · exact Or.inl ⟨r,member,wrong⟩
        · exact Or.inr bad
      · exact NativeGoldAccumulatorArithmeticKernel.duplicate_event c mem e.2 outer observed prior reached work progress verified dummy duplicate
    rcases split with ⟨r,member,wrong⟩ | ⟨pos,hazard⟩ | other
    · have covered := NativeGoldAccumulatorReceiptCoverage.standard_witness c mem e.2 outer observed prior reached work progress verified dummy r member wrong
      rw [calibrated] at covered
      obtain ⟨w⟩ := covered
      exact (clean (Or.inr (Or.inr (executable_batch_covered ctx key decode a e (n+1) (roleIndex .coefficients) r.before.profile dummy w)))).elim
    · rw [calibrated] at hazard
      exact (charged ⟨extract,n+1,pos,hazard⟩).elim
    · exact (extract ⟨n+1,Or.inr (Or.inr (Or.inr other))⟩).elim
  · exact Or.inr lookup

theorem external_remaining_blind_lookup_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158 + 1/2^234 + 1/2^239 + 1/2^237) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstRemainingBlindOrLookup ctx key decode a dummy e} := by
  intro pre μ
  have cover : {e | firstBlindOrLookupFailure ctx key decode a dummy e} ⊆ {e | accumulatorFailure ctx key decode a dummy e} ∪
      {e | firstRemainingBlindOrLookup ctx key decode a dummy e} := fun e => blind_accumulator_cases ctx key decode a dummy e
  have bound := ((measure_mono (μ := μ) cover).trans (measure_union_le _ _)).trans
    (add_le_add (external_accumulator_risk ctx key decode a coins dummy) le_rfl)
  apply (external_blind_or_lookup_risk ctx key decode a coins dummy primitive).trans
  apply (add_le_add le_rfl bound).trans_eq
  simp only [add_mul]
  ac_rfl

/-- Sufficient lifetime work budget after charging extraction, switching products, transforms, radix and accumulator checks. -/
theorem work_128_after_accumulator (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W →
    (2 : ENNReal)^128 * μ {e | firstRemainingBlindOrLookup ctx key decode a dummy e} ≤ (13/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume stages
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W := by
    apply le_trans _ volume
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have risk := external_remaining_blind_lookup_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  have priced := risk.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count))
    (mul_le_mul' le_rfl volume)) le_rfl)
  apply (mul_le_mul_of_nonneg_left priced (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add]
  apply (add_le_add le_rfl stages).trans
  change (2 : ENNReal)^128 * (1/2^132*W + 1/2^255*(2^26*W) + (1/2^159+1/2^158+1/2^234+1/2^239 + 1/2^237)*(2^26*W)) + (13/16)*W ≤ W
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc,←add_mul]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
