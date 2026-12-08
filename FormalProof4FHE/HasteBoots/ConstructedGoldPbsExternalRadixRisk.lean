module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalDigitRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle roleIndex)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldClassicalKeySwitchEntry (nativeContext)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program bind run)
open MeasureTheory
noncomputable section

def radixChecks {A : Type} (M : Type) (bundle : Bundle) (dummy : Digest) (p : Program A) (w : World) : Prop :=
  (∃ pos, NativeGoldKeySwitchInputKernel.Hazard p M (ConstructedGoldPbsNttSplit.read bundle dummy) 9 pos w) ∨
    ∃ pos, ConstructedGoldPbsLinearKernel.Hazard p bundle M dummy pos w

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def radixFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n, radixChecks M ctx.bundle dummy (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

theorem radix_estimate (dummy : Digest) :
    RelationEstimate ctx key decode a dummy (radixChecks M ctx.bundle dummy) (1/(2 : ENNReal)^239) := by
  constructor
  · intro e n clean h
    let p := prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)
    have safe : ¬GlobalReferenceBad.OtherBad p e.2 := fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    have receipt : ¬ProgramReceiptCoverage.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inl h)))
    have collision : ¬ProgramReceiptCollision.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inr h)))
    rcases h with ⟨pos,input⟩ | ⟨pos,linear⟩
    · exact Or.inl ⟨pos,NativeGoldKeySwitchInputKernel.hazard_continued _ input receipt collision⟩
    · exact Or.inr ⟨pos,ConstructedGoldPbsLinearKernel.hazard_continued _ linear receipt collision (fun h => safe (Or.inr (Or.inl h)))⟩
  · intro A p
    let V := ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law
    have input := ((CompletedFirstReadKernel.bound p _ _ (NativeGoldKeySwitchInputKernel.conditional p M
      (ConstructedGoldPbsNttSplit.read ctx.bundle dummy) 9)).trans (selected_bytes_bound p _)).trans
      (mul_le_mul' NativeGoldKeySwitchInputKernel.rate_bound le_rfl)
    have linear := ((CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsLinearKernel.conditional p ctx.bundle M dummy)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsLinearKernel.rate_bound le_rfl)
    apply ((measure_union_le _ _).trans (add_le_add input linear)).trans
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
    norm_num

theorem external_radix_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | radixFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^239) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (radix_estimate ctx key decode a dummy).lifetime ctx key decode a coins

def firstBlindOrLookupFailure (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  ¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e ∧
  ¬switchFailure ctx key decode a dummy e ∧ ¬radixFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, (run (program c mem) e.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))) ∧
        let log := history ctx.bundle pre a e (n+1)
        let front := (nativeContext (original c) prior).front.input.proof
        ConstructedGoldPbsBlindKeyWork.Open (nttRoot c.runtime.tables) (ConstructedGoldPbsBlindSplit.tables dummy e.2 log c) c ∨
          ConstructedGoldPbsRadixSplit.WrongLookup c.bundle dummy e.2 log front.coefficients.val front.decomposition.borrowRoots.val

theorem digit_radix_or_lookup (dummy : Digest) (e : Tape × World) (failed : firstBlindOrDigitFailure ctx key decode a dummy e) :
    radixFailure ctx key decode a dummy e ∨ firstBlindOrLookupFailure ctx key decode a dummy e := by
  classical
  by_cases charged : radixFailure ctx key decode a dummy e
  · exact Or.inl charged
  let pre := setup ctx key decode
  obtain ⟨clean,extract,switch,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  refine Or.inr ⟨clean,extract,switch,charged,n,first,c,mem,decoded,prior,reached,work,progress,verified,?_⟩
  rcases fault with blind | wrong
  · exact Or.inl blind
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  obtain ⟨called,c',mem',decoded',pass,_⟩ := first.1
  have calibrated : c.bundle = ctx.bundle :=
    (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans decoded'))).trans pass.1
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  have root (bad : NativeRootFamilyLifetime.Bad dummy (run outer e.2).run.2) : False := clean (Or.inl ⟨n+1,bad⟩)
  have ref (h : GlobalReferenceBad.OtherBad outer e.2) : False := extract ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
  have clear (h : radixChecks M c.bundle dummy outer e.2) : False := by
    rw [calibrated] at h
    exact charged ⟨extract,n+1,h⟩
  let role := roleIndex .finalCoefficients
  have params : ClassicalGoldRoleBundle.parameters c.bundle .finalCoefficients = (singleTarget ctx role).parameters := by
    change ClassicalGoldRoleBundle.parameters c.bundle .finalCoefficients = ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients
    rw [calibrated]
  let front := (nativeContext (original c) prior).front.input.proof
  rcases ConstructedGoldPbsRadixSplit.split c.bundle dummy e.2 _ front.input _ front.decomposition.borrowRoots.val _ wrong with
    input | linear | lookup
  · rcases ConstructedGoldPbsInputSplit.input_split dummy c mem e.2 outer observed prior reached work progress verified input with
      bad | ⟨known,error⟩ | hazard | coverage | collision
    · exact (root bad).elim
    · let profile := known.receipt.before.profile
      have w := ConstructedGoldPbsInputOpening.witness (ctx := original c) mem work progress verified observed known error
        (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile) (known.parameters.trans params) rfl
      exact (clean (Or.inr (Or.inl ⟨n+1,role,profile,w⟩))).elim
    · exact (clear (Or.inl hazard)).elim
    · exact (ref (Or.inr (Or.inr (Or.inl coverage)))).elim
    · exact (ref (Or.inr (Or.inr (Or.inr collision)))).elim
  · rcases ConstructedGoldPbsLinearSplit.linear_split dummy c mem e.2 outer observed prior reached work progress verified linear with
      bad | ⟨slot,opened,error⟩ | hazard | other
    · exact (root bad).elim
    · let profile := opened.receipt.before.profile
      have w := ConstructedGoldPbsLinearOpening.witness mem work progress verified observed opened error
        (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile) (opened.parameters.trans params) rfl
      exact (clean (Or.inr (Or.inl ⟨n+1,role,profile,w⟩))).elim
    · exact (clear (Or.inr hazard)).elim
    · exact (ref other).elim
  · exact Or.inr lookup

theorem external_blind_or_lookup_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158 + 1/2^234 + 1/2^239) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstBlindOrLookupFailure ctx key decode a dummy e} := by
  intro pre μ
  have cover : {e | firstBlindOrDigitFailure ctx key decode a dummy e} ⊆ {e | radixFailure ctx key decode a dummy e} ∪
      {e | firstBlindOrLookupFailure ctx key decode a dummy e} := fun e => digit_radix_or_lookup ctx key decode a dummy e
  have bound := ((measure_mono (μ := μ) cover).trans (measure_union_le _ _)).trans
    (add_le_add (external_radix_risk ctx key decode a coins dummy) le_rfl)
  apply (external_blind_or_digit_risk ctx key decode a coins dummy primitive).trans
  apply (add_le_add le_rfl bound).trans_eq
  simp only [add_mul]
  ac_rfl

/-- Sufficient lifetime work budget after charging extraction, switching products, transforms and radix checks. -/
theorem work_128_of_blind_lookup_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W →
    (2 : ENNReal)^128 * μ {e | firstBlindOrLookupFailure ctx key decode a dummy e} ≤ (13/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume stages
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W := by
    apply le_trans _ volume
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have risk := external_blind_or_lookup_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  have priced := risk.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count))
    (mul_le_mul' le_rfl volume)) le_rfl)
  apply (mul_le_mul_of_nonneg_left priced (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add]
  apply (add_le_add le_rfl stages).trans
  change (2 : ENNReal)^128 * (1/2^132*W + 1/2^255*(2^26*W) + (1/2^159+1/2^158+1/2^234+1/2^239)*(2^26*W)) + (13/16)*W ≤ W
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc,←add_mul]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
