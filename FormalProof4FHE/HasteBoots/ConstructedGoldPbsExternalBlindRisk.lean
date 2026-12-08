module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupCoverage
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context program)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- A concrete relation error in blind rotation in the first incorrect acceptance. -/
def firstBlindFailure (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  e ∉ primitiveOpening ctx key decode a dummy ∧ ¬extractionFailure ctx key decode a dummy e ∧
  ¬switchFailure ctx key decode a dummy e ∧ ¬radixFailure ctx key decode a dummy e ∧ ¬accumulatorFailure ctx key decode a dummy e ∧
  ¬lookupFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, (run (program c mem) e.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))) ∧
        ConstructedGoldPbsAccumulatorWork.Remaining c
          (ConstructedGoldPbsBlindSplit.tables dummy e.2 (history ctx.bundle pre a e (n+1)) c)

theorem switch_lookup_or_blind (dummy : Digest) (e : Tape × World) (failed : firstRemainingBlindOrLookup ctx key decode a dummy e) :
    e ∈ primitiveOpening ctx key decode a dummy ∨ lookupFailure ctx key decode a dummy e ∨ firstBlindFailure ctx key decode a dummy e := by
  classical
  by_cases opened : e ∈ primitiveOpening ctx key decode a dummy
  · exact Or.inl opened
  by_cases charged : lookupFailure ctx key decode a dummy e
  · exact Or.inr (Or.inl charged)
  let pre := setup ctx key decode
  obtain ⟨_,extract,switch,radix,acc,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  rcases fault with blind | lookup
  · exact Or.inr (Or.inr ⟨opened,extract,switch,radix,acc,charged,n,first,c,mem,decoded,prior,reached,work,progress,verified,blind⟩)
  · obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
    have same : c = c' := congrArg (fun p : Context M × M => p.1) (Option.some.inj (decoded.symm.trans dec'))
    rw [←same] at pass
    let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
    have obs := submitted_observed ctx.bundle pre a e n c mem called decoded
    have reps : c.switchingRepetitions.val ≤ 2^14 := by rw [pass.2.2.1]; decide
    have domain := ConstructedGoldPbsLookupProofDomain.standard c mem e.2 prior reached work progress verified reps
    obtain ⟨roots,caller,i,bad⟩ := ConstructedGoldPbsLookupFailure.rebuilt_nonmember c mem e.2 prior reached work progress verified
      outer obs domain dummy lookup
    have orig := (caller.toCaller.job i).original
    rw [NativeSharedLookupParent.models_list] at orig
    have shape := switching_job_shape c mem e.2 prior reached work progress verified _ orig
    have result := external_lookup_job ctx key decode a pass.1 dummy e (n+1) caller i (by
      dsimp only
      rw [shape.1,shape.2.1,shape.2.2]
      decide) extract bad
    exact result.elim Or.inl (fun h => Or.inr (Or.inl h))

/-- The direct risk bound uses one shared budget for primitive openings,
including lookup openings that finish partway through a verifier invocation. -/
theorem external_blind_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158 + 1/2^234 + 1/2^239 + 1/2^237 + 1/2^167) *
        (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstBlindFailure ctx key decode a dummy e} := by
  intro pre μ
  let O := primitiveOpening ctx key decode a dummy
  let E := {e | extractionFailure ctx key decode a dummy e}
  let S := {e | switchFailure ctx key decode a dummy e}
  let R := {e | radixFailure ctx key decode a dummy e}
  let A := {e | accumulatorFailure ctx key decode a dummy e}
  let L := {e | lookupFailure ctx key decode a dummy e}
  let B := {e | firstBlindFailure ctx key decode a dummy e}
  have cover : {e | ∃ n, badAt ctx.bundle pre a e n} ⊆ O ∪ (E ∪ (S ∪ (R ∪ (A ∪ (L ∪ B))))) := by
    intro e bad
    rcases bad_opening_or_stage ctx key decode a dummy e primitive bad with o | stage
    · exact Or.inl (opening_failure_subset ctx key decode a dummy o)
    rcases stage_extraction_or_relation ctx key decode a dummy e stage with h | rel
    · exact Or.inr (Or.inl h)
    rcases relation_switch_or_digits ctx key decode a dummy e primitive rel with h | digits
    · exact Or.inr (Or.inr (Or.inl h))
    rcases digit_radix_or_lookup ctx key decode a dummy e digits with h | lookup
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rcases blind_accumulator_cases ctx key decode a dummy e lookup with h | rest
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rcases switch_lookup_or_blind ctx key decode a dummy e rest with o | last
    · exact Or.inl o
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr last))))
  have o := (measure_union_le (μ := μ) _ _).trans (add_le_add (external_root_work ctx key decode a coins dummy)
    ((measure_union_le _ _).trans (add_le_add (external_early_receipts ctx key decode a coins) (opening_hits_lifetime ctx key decode a coins dummy))))
  have l := (measure_union_le (μ := μ) L B).trans (add_le_add (external_lookup_risk ctx key decode a coins dummy) le_rfl)
  have acc := (measure_union_le A _).trans (add_le_add (external_accumulator_risk ctx key decode a coins dummy) l)
  have rad := (measure_union_le R _).trans (add_le_add (external_radix_risk ctx key decode a coins dummy) acc)
  have sw := (measure_union_le S _).trans (add_le_add (external_switch_risk ctx key decode a coins dummy) rad)
  have ext := (measure_union_le E _).trans (add_le_add (external_extraction_risk ctx key decode a coins dummy) sw)
  apply (((measure_mono cover).trans (measure_union_le O _)).trans (add_le_add o ext)).trans_eq
  simp only [add_mul]
  ac_rfl

/-- The remaining semantic budget concerns only the blind-rotation relations. -/
theorem work_128_of_blind_costs (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bounded : verifierLengthBound ctx key decode 57) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W →
    (2 : ENNReal)^128 * μ {e | firstBlindFailure ctx key decode a dummy e} ≤ (13/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W volume stages
  have count : (∫⁻ e, observationCount ctx key decode a e ∂μ) ≤ (2 : ENNReal)^26 * W := by
    apply le_trans _ volume
    apply lintegral_mono
    intro e
    apply iSup_mono
    intro n
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have risk := external_blind_risk ctx key decode a coins dummy primitive
  simp only [opening_excess_of_verifier_length ctx key decode a bounded,lintegral_zero,tsum_zero,mul_zero,add_zero] at risk
  have priced := risk.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl count))
    (mul_le_mul' le_rfl volume)) le_rfl)
  apply (mul_le_mul_of_nonneg_left priced (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add]
  apply (add_le_add le_rfl stages).trans
  change (2 : ENNReal)^128 * (1/2^132*W + 1/2^255*(2^26*W) + (1/2^159+1/2^158+1/2^234+1/2^239 + 1/2^237+1/2^167)*(2^26*W)) + (13/16)*W ≤ W
  rw [←mul_assoc,←mul_assoc,←add_mul,←add_mul,←mul_assoc,←add_mul]
  conv_rhs => rw [←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
