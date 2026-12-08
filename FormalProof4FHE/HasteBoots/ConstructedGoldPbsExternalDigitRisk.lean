module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalSwitchChecks
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (roleIndex)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldClassicalKeySwitchEntry (nativeContext)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- The two remaining alternatives are a blind-rotation relation failure and
an incorrect committed coefficient digit of the switching mask. -/
def firstBlindOrDigitFailure (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  ¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e ∧
  ¬switchFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, (run (program c mem) e.2).run.1 =
        .verification prior (.verification reached (.verification work (.done progress))) ∧
        let log := history ctx.bundle pre a e (n+1)
        ConstructedGoldPbsBlindKeyWork.Open (nttRoot c.runtime.tables) (ConstructedGoldPbsBlindSplit.tables dummy e.2 log c) c ∨
        ConstructedGoldPbsNttSplit.WrongCoefficientDigits c.bundle dummy e.2 log
          (nativeContext (original c) prior).front.input.proof.coefficients.val (ConstructedGoldPbsExperiment.claimedAccumulator c false)

theorem relation_switch_or_digits (dummy : Digest) (e : Tape × World)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (failed : firstRelationFailure ctx key decode a dummy e) :
    switchFailure ctx key decode a dummy e ∨ firstBlindOrDigitFailure ctx key decode a dummy e := by
  classical
  by_cases charged : switchFailure ctx key decode a dummy e
  · exact Or.inl charged
  let pre := setup ctx key decode
  obtain ⟨openClean,extractionClean,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  right
  refine ⟨openClean,extractionClean,charged,n,first,c,mem,decoded,prior,reached,work,progress,verified,?_⟩
  rcases fault with blind | ⟨prepared,view,selected,factors,size,links⟩
  · exact Or.inl blind
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  obtain ⟨called,c',mem',decoded',pass,_⟩ := first.1
  have calibrated : c.bundle = ctx.bundle :=
    (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans decoded'))).trans pass.1
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  have prim := (ConstructedGoldPbsExternalSetup.authenticated ctx key decode primitive e.2 _ c mem decoded).1
  have clear (bad : switchChecks c.bundle dummy outer e.2) : False := by
    rw [calibrated] at bad
    exact charged ⟨extractionClean,n+1,bad⟩
  have ref (bad : GlobalReferenceBad.OtherBad outer e.2) : False :=
    extractionClean ⟨n+1,Or.inr (Or.inr (Or.inr bad))⟩
  by_cases prod : ConstructedGoldPbsIncrementSplit.WrongProduct factors
  · rcases ConstructedGoldPbsProductExposure.standard c mem e.2 prior reached work progress verified factors prod with ⟨slot,error⟩ | algebraic
    · let factor := factors slot
      let role := roleIndex .finalCoefficients
      have w := ConstructedGoldPbsProductOpeningWork.witness dummy (original c) mem e.2 prior reached work progress verified _
        observed factor error (OriginalHelperAnyProfile.retarget (singleTarget ctx role) factor.receipt.before.profile)
        (by
          apply factor.parameters.trans
          change ClassicalGoldRoleBundle.parameters c.bundle .finalCoefficients = ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients
          rw [calibrated]) rfl
      exact (openClean (Or.inr (Or.inl ⟨n+1,role,_,w⟩))).elim
    · rcases ConstructedGoldPbsProductEqualityWork.algebraic_cases c e.2 prior reached _ factors algebraic with eqn | hidden | tail
      · exact (clear (Or.inl (ConstructedGoldPbsProductEqualityWork.equality_event dummy c mem e.2 outer observed prior reached work
          progress verified factors eqn))).elim
      · obtain ⟨info,admitted,draw,firstDraw,initial,points,facts,count,widths,hidden⟩ := hidden
        rcases ConstructedGoldPbsProductZeroExposure.hiding_event (ctx := original c) mem outer observed work progress verified
            (ConstructedGoldPbsIncrementSplit.standard_digits c mem e.2 prior reached work progress verified) factors
            info admitted draw firstDraw initial points facts count widths hidden with h | other
        · exact (clear (Or.inr (Or.inl h))).elim
        · exact (ref other).elim
      · obtain ⟨info,admitted,draw,firstDraw,initial,points,facts,tail⟩ := tail
        rcases ConstructedGoldPbsProductZeroExposure.tail_event (ctx := original c) mem outer observed work progress verified
            (ConstructedGoldPbsIncrementSplit.standard_digits c mem e.2 prior reached work progress verified) factors
            info admitted draw firstDraw initial points facts tail with h | other
        · exact (clear (Or.inr (Or.inr (Or.inl h)))).elim
        · exact (ref other).elim
  · have broken := ConstructedGoldPbsNttSplit.increment_split dummy c mem e.2 outer observed prior reached work progress verified
      prim view factors size (ConstructedGoldPbsExperiment.claimedAccumulator c false) (links.elim Or.inl (fun rest => Or.inr (rest.resolve_left prod)))
    rcases broken with ⟨slot,link,receipt,member,batch⟩ | row | (hazard | coverage | collision) | digits
    · obtain ⟨same,fits,accepted⟩ := ConstructedGoldPbsNttLinks.member_accepted (ctx := original c) mem work progress verified link receipt member
      have equal := ConstructedGoldPbsNttOpenings.context_eq c.bundle (receipt.call.context (nativeContext (original c) prior).front.tables
        (nativeContext (original c) prior).front.fieldFuel receipt.before) same
      rw [←equal] at accepted
      rw [calibrated] at accepted batch
      obtain ⟨preparedBatch,wrong⟩ := batch
      exact (openClean (Or.inr (Or.inr (public_batch_covered ctx key decode a dummy e
        ⟨n+1,.finalCoefficients,_,_,preparedBatch,_,_,_,fits,accepted,wrong⟩)))).elim
    · exact (clear (Or.inr (Or.inr (Or.inr (Or.inl row))))).elim
    · exact (clear (Or.inr (Or.inr (Or.inr (Or.inr hazard))))).elim
    · exact (ref (Or.inr (Or.inr (Or.inl coverage)))).elim
    · exact (ref (Or.inr (Or.inr (Or.inr collision)))).elim
    · exact Or.inr digits

theorem external_blind_or_digit_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158 + 1/2^234) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstBlindOrDigitFailure ctx key decode a dummy e} := by
  intro pre μ
  have cover : {e | firstRelationFailure ctx key decode a dummy e} ⊆ {e | switchFailure ctx key decode a dummy e} ∪
      {e | firstBlindOrDigitFailure ctx key decode a dummy e} := fun e => relation_switch_or_digits ctx key decode a dummy e primitive
  have bound := ((measure_mono (μ := μ) cover).trans (measure_union_le _ _)).trans (add_le_add
    (external_switch_risk ctx key decode a coins dummy) le_rfl)
  apply (external_relation_risk ctx key decode a coins dummy primitive).trans
  apply (add_le_add le_rfl bound).trans_eq
  simp only [add_mul]
  ac_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
