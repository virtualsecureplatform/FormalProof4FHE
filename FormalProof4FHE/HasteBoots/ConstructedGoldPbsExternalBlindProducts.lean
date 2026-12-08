module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLinkage
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsDigitWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ClassicalGoldRoleBundle (roleIndex)
open NativeGoldRelationCandidates (Candidates)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

def blindProductChecks {A : Type} (c : Candidates) (p : Program A) (w : World) : Prop :=
  FirstReadMissKernel.Event (NativeGoldRelationCandidates.family c 4 18) p w ∨
    (∃ pos, NativeGoldRelationHidingKernel.Hazard p c ConstructedGoldPbsHidingKernel.rate pos w) ∨
    ∃ pos, NativeGoldRelationTailKernel.Hazard p c 18 ConstructedGoldPbsTailKernel.roundRate pos w

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def productCheckFailure (c : Candidates) (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧ ∃ n, blindProductChecks c (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

theorem product_check_estimate (dummy : Digest) (c : Candidates)
    (size : ∀ log input, (c log input).length ≤ input.length) :
    RelationEstimate ctx key decode a dummy (blindProductChecks c) (1/(2 : ENNReal)^232) := by
  constructor
  · intro e n clean h
    let p := prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)
    have safe : ¬GlobalReferenceBad.OtherBad p e.2 := fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    have coverage : ¬ProgramReceiptCoverage.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inl h)))
    have collision : ¬ProgramReceiptCollision.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inr h)))
    rcases h with eqn | ⟨pos,m,⟨w⟩⟩ | ⟨pos,m,r,⟨w⟩⟩
    · exact Or.inl (FirstReadMissKernel.continued _ _ _ _ eqn)
    · exact Or.inr (Or.inl ⟨pos,m,NativeGoldRelationHidingKernel.continued w _ coverage collision⟩)
    · exact Or.inr (Or.inr ⟨pos,m,r,NativeGoldRelationTailKernel.continued w _ coverage collision⟩)
  · intro A p
    have eqn := program_equality_risk p dummy _ (NativeGoldRelationCandidates.family_size c size 4 18)
    have hidden := (CompletedFirstReadKernel.bound p _ _ (NativeGoldRelationHidingKernel.conditional p c size ConstructedGoldPbsHidingKernel.rate)).trans
      (selected_bytes_bound p _)
    have tail := (CompletedFirstReadKernel.bound p _ _ (NativeGoldRelationTailKernel.conditional p c size 18 ConstructedGoldPbsTailKernel.roundRate)).trans
      (selected_bytes_bound p _)
    apply ((measure_union_le _ _).trans (add_le_add eqn ((measure_union_le _ _).trans (add_le_add hidden tail)))).trans
    rw [←add_mul,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold FirstReadMissKernel.rate ConstructedGoldPbsHidingKernel.rate ConstructedGoldPbsTailKernel.roundRate
    rw [NativeFields.goldilocks_card]
    change (8 : ENNReal)*(18/18446744069414584321)^4 + ((15/18446744069414584321)^4 +
      18*(21/18446744069414584321)^4) ≤ 1/2^232
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    norm_num

theorem external_product_check_risk (coins : Measure Tape) (dummy : Digest) (c : Candidates)
    (size : ∀ log input, (c log input).length ≤ input.length) :
    let μ := coins.prod law
    μ {e | productCheckFailure ctx key decode a c dummy e} ≤
      (1/(2 : ENNReal)^232) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (product_check_estimate ctx key decode a dummy c size).lifetime ctx key decode a coins

def firstBlindDigits := firstBlindRelation ctx key decode a (fun _ s => WrongCoefficientDigits s)

theorem blind_single_covered (dummy : Digest) (e : Tape × World) (horizon : ℕ)
    {b : ClassicalGoldRoleBundle.Bundle} (calibrated : b = ctx.bundle)
    (h : (∃ profile, Nonempty (SingleOpeningLifetimeSoundness.Witness M dummy
        (OriginalHelperAnyProfile.retarget (target b) profile) radius e.2 (history ctx.bundle (setup ctx key decode) a e horizon))) ∨
      NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e horizon)) :
    e ∈ primitiveOpening ctx key decode a dummy := by
  rcases h with ⟨profile,⟨w⟩⟩ | root
  · rw [calibrated] at w
    let role := roleIndex .coefficients
    have moved := OpeningLifetimeAnchorTransport.witness (left := OriginalHelperAnyProfile.retarget (target ctx.bundle) profile)
      (right := OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile) rfl rfl w
    exact opening_failure_subset ctx key decode a dummy (Or.inr (Or.inl ⟨horizon,role,profile,⟨moved⟩⟩))
  · exact Or.inl ⟨horizon,root⟩

theorem blind_product_cases (dummy : Digest) (e : Tape × World)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (failed : firstBlindRelation ctx key decode a ConstructedGoldPbsBlindNttWork.Remaining dummy e) :
    productCheckFailure ctx key decode a (ConstructedGoldPbsMonomialWork.candidates ctx.bundle dummy) dummy e ∨
    productCheckFailure ctx key decode a (ConstructedGoldPbsBlindProductWork.candidates ctx.bundle dummy) dummy e ∨
    firstBlindDigits ctx key decode a dummy e := by
  classical
  obtain ⟨opened,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := failed
  let pre := setup ctx key decode
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
  have calibrated : c.bundle = ctx.bundle :=
    (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans dec'))).trans pass.1
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  have prim := (ConstructedGoldPbsExternalSetup.authenticated ctx key decode primitive e.2 _ c mem decoded).1
  have safe : ¬GlobalReferenceBad.OtherBad outer e.2 := fun h => extract ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
  have opening := fun h => opened (blind_single_covered ctx key decode a dummy e (n+1) calibrated h)
  rcases fault with mono | digit | product
  · left
    refine ⟨extract,n+1,?_⟩
    change blindProductChecks (ConstructedGoldPbsMonomialWork.candidates ctx.bundle dummy) outer e.2
    rw [←calibrated]
    rcases ConstructedGoldPbsMonomialExposure.cases c mem e.2 prior _ verified prim _ mono with unmatched |
      ⟨rotations,info,_,admitted,draw,firstRead,initial,points,facts,_,_,count,widths,equality | hidden | tail⟩
    · exact (opening (ConstructedGoldPbsMonomialOpening.witness c mem e.2 prior reached _ verified dummy _
        ((OracleProgram.run_replay outer).truthful e.2) observed unmatched)).elim
    · exact Or.inl (ConstructedGoldPbsMonomialEquality.event c mem e.2 prior reached _ verified dummy outer
        observed rotations admitted points facts.equalityCount facts.equalityWidths facts.equalities equality)
    · exact Or.inr (Or.inl ((ConstructedGoldPbsMonomialZero.hiding_event mem outer observed verified rotations info admitted draw firstRead initial points
        facts count widths hidden).resolve_right safe))
    · exact Or.inr (Or.inr ((ConstructedGoldPbsMonomialZero.tail_event mem outer observed verified rotations info admitted draw firstRead initial points
        facts tail).resolve_right safe))
  · exact Or.inr (Or.inr ⟨opened,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,digit⟩)
  · right; left
    refine ⟨extract,n+1,?_⟩
    change blindProductChecks (ConstructedGoldPbsBlindProductWork.candidates ctx.bundle dummy) outer e.2
    rw [←calibrated]
    rcases ConstructedGoldPbsHadamardExposure.cases c mem e.2 prior _ verified dummy _ product with unmatched |
      ⟨info,_,admitted,draw,firstRead,initial,points,facts,_,_,count,widths,equality | hidden | tail⟩
    · exact (opening (ConstructedGoldPbsHadamardOpening.witness c mem e.2 prior reached _ verified dummy _
        ((OracleProgram.run_replay outer).truthful e.2) observed unmatched)).elim
    · exact Or.inl (ConstructedGoldPbsHadamardEquality.event c mem e.2 prior reached _ verified dummy outer
        observed admitted points facts.equalityCount facts.equalityWidths facts.equalities equality)
    · exact Or.inr (Or.inl ((ConstructedGoldPbsHadamardZero.hiding_event mem outer observed verified info admitted draw firstRead initial points
        facts count widths hidden).resolve_right safe))
    · exact Or.inr (Or.inr ((ConstructedGoldPbsHadamardZero.tail_event mem outer observed verified info admitted draw firstRead initial points
        facts tail).resolve_right safe))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
