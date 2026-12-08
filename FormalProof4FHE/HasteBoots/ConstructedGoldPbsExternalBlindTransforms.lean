module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBlindRisk
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle roleIndex)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldPbsBlindSplit
open NativeGoldBlindNttExposure (read)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

def blindTransformChecks {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (w : World) : Prop :=
  FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read bundle dummy) 10 11 4) p w ∨
    ∃ pos, NativeGoldNttCompressionKernel.Hazard p (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos w

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def blindTransformFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n, blindTransformChecks ctx.bundle dummy (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

/-- All three types of blind NTT links use the same row and compression families. -/
theorem blind_transform_estimate (dummy : Digest) :
    RelationEstimate ctx key decode a dummy (blindTransformChecks ctx.bundle dummy) (1/(2 : ENNReal)^237) := by
  constructor
  · intro e n clean h
    have safe : ¬GlobalReferenceBad.OtherBad (prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)) e.2 :=
      fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    rcases h with row | ⟨pos,comp⟩
    · exact Or.inl (FirstReadVectorKernel.continued _ _ _ _ row)
    · exact Or.inr ⟨pos,NativeGoldNttCompressionKernel.hazard_continued _ comp
        (fun h => safe (Or.inr (Or.inr (Or.inl h)))) (fun h => safe (Or.inr (Or.inr (Or.inr h))))⟩
  · intro A p
    let r := read ctx.bundle dummy
    let V := ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law
    have row : law {w | FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family r 10 11 4) p w} ≤ (1/(2 : ENNReal)^242)*V :=
      ((FirstReadVectorKernel.bound _ _ (NativeGoldNttRowKernel.uniform r 10 11 4)
        (NativeGoldNttRowKernel.size r 10 11 4) p dummy).trans (selected_bytes_bound p _)).trans
        (mul_le_mul' NativeGoldBlindNttMiss.row_rate le_rfl)
    have comp : law {w | ∃ pos, NativeGoldNttCompressionKernel.Hazard p r 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos w} ≤
        (1/(2 : ENNReal)^238)*V :=
      ((CompletedFirstReadKernel.bound p _ _ (NativeGoldNttCompressionKernel.conditional p r 8 4 _)).trans
        (selected_bytes_bound p _)).trans (mul_le_mul' NativeGoldNttCompressionKernel.production_rate le_rfl)
    apply ((measure_union_le _ _).trans (add_le_add row comp)).trans
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    norm_num

theorem external_blind_transform_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | blindTransformFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^237) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (blind_transform_estimate ctx key decode a dummy).lifetime ctx key decode a coins

/-- A residual relation on the decoded submission at the first incorrect acceptance. -/
def firstBlindRelation (fault : Context M → Tables → Prop) (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  e ∉ primitiveOpening ctx key decode a dummy ∧ ¬extractionFailure ctx key decode a dummy e ∧
    ¬lookupFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, (run (program c mem) e.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))) ∧
        fault c (tables dummy e.2 (history ctx.bundle pre a e (n+1)) c)

def remainingBlindProducts (c : Context M) (source : Tables) : Prop :=
  WrongLinkage source c ∨ ConstructedGoldPbsBlindNttWork.Remaining c source

theorem blind_transform_cases (dummy : Digest) (e : Tape × World)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (failed : firstBlindFailure ctx key decode a dummy e) :
    blindTransformFailure ctx key decode a dummy e ∨ firstBlindRelation ctx key decode a remainingBlindProducts dummy e := by
  classical
  obtain ⟨opening,extract,_,_,_,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  let pre := setup ctx key decode
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  let source := tables dummy e.2 (run outer e.2).run.2 c
  by_cases remaining : remainingBlindProducts c source
  · exact Or.inr ⟨opening,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,remaining⟩
  obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
  have calibrated : c.bundle = ctx.bundle :=
    (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans dec'))).trans pass.1
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  have prim := (ConstructedGoldPbsExternalSetup.authenticated ctx key decode primitive e.2 _ c mem decoded).1
  have checks : (∃ profile, Nonempty (ClosedByteMachineExecutableSoundness.Witness M dummy
      (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target c.bundle (roleIndex .coefficients)) profile).ctx
      (ConstructedGoldArithmeticCalibration.radius .coefficients) e.2 (run outer e.2).run.2)) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read c.bundle dummy) 10 11 4) outer e.2 ∨
      (∃ pos, NativeGoldNttCompressionKernel.Hazard outer (read c.bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos e.2) ∨
      ProgramReceiptCoverage.Bad outer e.2 ∨ ProgramReceiptCollision.Bad outer e.2 := by
    by_cases mono : WrongMonomialTransform (nttRoot c.runtime.tables) source
    · obtain ⟨r,member,co,ev,wrong⟩ := ConstructedGoldPbsMonomialNttRows.wrong_receipt c mem e.2 prior _ verified dummy _ _ mono
      obtain ⟨frame,nativeSize,width,rv⟩ := ConstructedGoldPbsMonomialNttRows.framed_shape c mem e.2 prior reached _ verified r member
      obtain ⟨checked,inside⟩ := ConstructedGoldPbsMonomialNttRows.observed c mem e.2 prior _ verified r member
      let native := r.call.context prior.context.tables prior.work.start.shape prior.context.fieldFuel prior.context.workerFuel r.before
      have keyRun := ConstructedGoldClassicalKeySwitchEntry.program_origin (original c) mem e.2 prior _ verified
      have before := ConstructedGoldClassicalMonomialEntry.program_origin (original c).monomial mem e.2 prior.prior prior.context _ keyRun.1
      have eqTables : native.tables = c.runtime.tables :=
        (ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ before.2.1).1
      have event := NativeGoldBlindNttExposure.expose native c.batch r.memory outer e.2 r.work r.completion
        c.bundle dummy checked (inside.trans observed) frame nativeSize width rv co ev (eqTables.symm ▸ prim)
        (by rw [eqTables]; exact wrong)
      exact event.imp_left (NativeGoldBlindNttOpening.witness native c.batch r.memory e.2 r.work r.completion
        outer c.bundle dummy checked (inside.trans observed) frame nativeSize width co ev)
    have transform : WrongDigitTransform (nttRoot c.runtime.tables) source ∨ WrongResultTransform (nttRoot c.runtime.tables) source := by
      rcases fault with link | mon | prod | digits | image | ext | result
      · exact (remaining (Or.inl link)).elim
      · exact (mono mon).elim
      · exact (remaining (Or.inr (Or.inl prod))).elim
      · exact (remaining (Or.inr (Or.inr (Or.inl digits)))).elim
      · exact Or.inl image
      · exact (remaining (Or.inr (Or.inr (Or.inr ext)))).elim
      · exact Or.inr result
    apply (NativeGoldBlindNttExposure.standard_event c mem e.2 outer observed prior reached work progress verified dummy prim transform).imp_left
    rintro ⟨r,member,nativeSize,width,co,ev,wrong⟩
    obtain ⟨frame,checked,inside⟩ := ConstructedGoldPbsBlindNttHistory.receipt c mem e.2 prior reached _ verified r member
    let native := r.call.context c.runtime.tables prior.prior.shape c.runtime.fieldFuel c.runtime.workerFuel r.before
    exact NativeGoldBlindNttOpening.witness native c.batch r.memory e.2 r.work r.completion
      outer c.bundle dummy checked (inside.trans observed) frame nativeSize width co ev wrong
  rcases checks with ⟨profile,⟨w⟩⟩ | row | compressed | coverage | collision
  · rw [calibrated] at w
    exact (opening (opening_failure_subset ctx key decode a dummy (Or.inr (Or.inr
      (executable_batch_covered ctx key decode a e (n+1) (roleIndex .coefficients) profile dummy w))))).elim
  · rw [calibrated] at row
    exact Or.inl ⟨extract,n+1,Or.inl row⟩
  · rw [calibrated] at compressed
    exact Or.inl ⟨extract,n+1,Or.inr compressed⟩
  · exact (extract ⟨n+1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coverage)))))⟩).elim
  · exact (extract ⟨n+1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr collision)))))⟩).elim

/-- The shared transform charge leaves only linkage, monomial product, coefficient digits and product. -/
theorem external_blind_product_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158 + 1/2^234 + 1/2^239 + 1/2^237 + 1/2^167 + 1/2^237) *
        (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstBlindRelation ctx key decode a remainingBlindProducts dummy e} := by
  intro pre μ
  let T := {e | blindTransformFailure ctx key decode a dummy e}
  let R := {e | firstBlindRelation ctx key decode a remainingBlindProducts dummy e}
  have split : {e | firstBlindFailure ctx key decode a dummy e} ⊆ T ∪ R :=
    fun e => blind_transform_cases ctx key decode a dummy e primitive
  have remaining := ((measure_mono split).trans (measure_union_le T R)).trans
    (add_le_add (external_blind_transform_risk ctx key decode a coins dummy) le_rfl)
  apply ((external_blind_risk ctx key decode a coins dummy primitive).trans (add_le_add le_rfl remaining)).trans_eq
  simp only [add_mul]
  ac_rfl

theorem work_128_of_blind_product_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W →
    (2 : ENNReal)^128 * μ {e | firstBlindRelation ctx key decode a remainingBlindProducts dummy e} ≤ (13/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume stages
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W := by
    apply le_trans _ volume
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have risk := external_blind_product_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  have priced := risk.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count))
    (mul_le_mul' le_rfl volume)) le_rfl)
  apply (mul_le_mul_of_nonneg_left priced (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add]
  apply (add_le_add le_rfl stages).trans
  change (2 : ENNReal)^128 * (1/2^132*W + 1/2^255*(2^26*W) + (1/2^159+1/2^158+1/2^234+1/2^239 + 1/2^237+1/2^167+1/2^237)*(2^26*W)) + (13/16)*W ≤ W
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc,←add_mul]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
