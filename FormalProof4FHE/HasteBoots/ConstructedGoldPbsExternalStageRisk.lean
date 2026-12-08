module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalOpeningLifetime
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open ConstructedGoldPbsAmbientSplit (View)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot)
open ConstructedGoldPbsAlgebraicExposure (EqualityResidual HidingResidual TailResidual)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

/-- A remaining fault on the submission that first accepts a false output.
The packet, accepted stages and selected source log belong to that submission. -/
def firstStageFailure (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  ¬openingFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, ∃
        (verified : (run (program c mem) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress)))),
        let log := history ctx.bundle pre a e (n+1)
        ConstructedGoldPbsBlindKeyWork.Open (nttRoot c.runtime.tables) (ConstructedGoldPbsBlindSplit.tables dummy e.2 log c) c ∨
          ∃ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy (original c) e.2 prior reached work prepared log),
            SourceHistoryOwnerLog.selected log view.context work.terminal.source.root = view.log ∧
            ((∃ factors : Factors dummy (original c) e.2 prior reached log,
                ConstructedGoldPbsSetupResidual.Links dummy c mem e.2 prior reached work progress verified view factors) ∨
              EqualityResidual dummy c mem e.2 prior reached work progress verified view ∨
              HidingResidual dummy c mem e.2 prior reached work progress verified view ∨
              TailResidual dummy c mem e.2 prior reached work progress verified view)

theorem bad_opening_or_stage (dummy : Digest) (e : Tape × World)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    (bad : ∃ n, badAt ctx.bundle (setup ctx key decode) a e n) :
    openingFailure ctx key decode a dummy e ∨ firstStageFailure ctx key decode a dummy e := by
  classical
  by_cases has : openingFailure ctx key decode a dummy e
  · exact Or.inl has
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  obtain ⟨n,first⟩ := (exists_firstBadAt ctx.bundle pre a e).mp bad
  let log := history ctx.bundle pre a e (n+1)
  have root (h : NativeRootFamilyLifetime.Bad dummy log) : False := has (Or.inl ⟨n+1,h⟩)
  have auth := ConstructedGoldPbsExternalSetup.authenticated ctx key decode primitive
  rcases bad_history_cases ctx.bundle pre a dummy e n auth first.1 with h | ⟨c,mem,decoded,prior,reached,work,progress,verified,fault⟩
  · exact (root h).elim
  right
  refine ⟨has,n,first,c,mem,decoded,prior,reached,work,progress,verified,?_⟩
  rcases fault with blind | ⟨prepared,view,selected,increment | algebraic | opening⟩
  · exact Or.inl blind
  · have truthful := (OracleProgram.run_replay (prefixProgram ctx.bundle pre a e.1 (n+1))).truthful e.2
    have observed := submitted_observed ctx.bundle pre a e n c mem first.1.1 decoded
    obtain ⟨prim,dec,_⟩ := auth e.2 _ c mem decoded
    rcases ConstructedGoldPbsIncrementSplit.split dummy c mem e.2 log truthful observed prior reached work progress verified
        view (reference d c) increment with h | unframed | impossible | ⟨factors,size,keys | rest⟩
    · exact (root h).elim
    · exact (ConstructedGoldPbsProductFrames.standard c mem e.2 prior reached work progress verified unframed).elim
    · exact (impossible prim).elim
    · have later := ConstructedGoldPbsForged.setupDecoding_mono _ _ e.2 _ log
        (setup_subset_history ctx.bundle pre a e (n+1)) _ _ dec
      exact (root (ConstructedGoldPbsKeyBinding.wrongKeyRows_bad dummy c mem e.2 log truthful prior reached work progress verified
        factors _ (reference d c).key later.2.2 keys)).elim
    · exact Or.inr ⟨prepared,view,selected,Or.inl ⟨factors,size,rest⟩⟩
  · exact Or.inr ⟨prepared,view,selected,Or.inr
      (ConstructedGoldPbsAlgebraicExposure.algebraic_cases dummy c mem e.2 prior reached work progress verified view algebraic)⟩
  · obtain ⟨called,c',mem',decoded',pass,_⟩ := first.1
    have same : some (c,mem) = some (c',mem') := decoded.symm.trans decoded'
    have calibrated : c.bundle = ctx.bundle :=
      (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj same)).trans pass.1
    let role := ClassicalGoldRoleBundle.roleIndex .finalCoefficients
    let profile := (ConstructedGoldClassicalExtractionOrigin.context (original c) prior reached work).transcript.profile
    have witness := ConstructedGoldPbsOpeningWork.witness dummy (original c) mem e.2 prior reached work progress verified
      (by change 5 ≤ 20; decide) log (submitted_observed ctx.bundle pre a e n c mem called decoded) view opening
      (OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile) (by
        change ClassicalGoldRoleBundle.parameters c.bundle .finalCoefficients = ClassicalGoldRoleBundle.parameters ctx.bundle .finalCoefficients
        rw [calibrated]) rfl
    exact (has (Or.inr (Or.inl ⟨n+1,role,profile,witness⟩))).elim

/-- Lifetime risk on the actual external service, including arbitrary rejected calls. -/
theorem external_stage_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (openingRemainder ctx key decode a coins dummy + μ {e | firstStageFailure ctx key decode a dummy e}) := by
  intro pre μ
  have sub : {e | ∃ n, badAt ctx.bundle pre a e n} ⊆ {e | openingFailure ctx key decode a dummy e} ∪
      {e | firstStageFailure ctx key decode a dummy e} := fun e => bad_opening_or_stage ctx key decode a dummy e primitive
  apply ((measure_mono sub).trans (measure_union_le _ _)).trans
  rw [←add_assoc]
  exact add_le_add (external_opening_risk ctx key decode a coins dummy) le_rfl

/-- Sufficient residual allowance in the external experiment itself. -/
theorem work_128_of_stage_remainder (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    let W := expectedServiceWork ctx.bundle pre a μ
    (2 : ENNReal)^128 * (openingRemainder ctx key decode a coins dummy +
      μ {e | firstStageFailure ctx key decode a dummy e}) ≤ (15/16 : ENNReal) * W →
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤ W := by
  intro pre μ W remainder
  apply (mul_le_mul_of_nonneg_left (external_stage_risk ctx key decode a coins dummy primitive) (by positivity : 0 ≤ (2 : ENNReal)^128)).trans
  rw [mul_add,←mul_assoc]
  apply (add_le_add le_rfl remainder).trans
  rw [←add_mul,←one_mul W]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
