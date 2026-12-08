module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAlgebraicRates
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot)
open ConstructedGoldPbsAmbientSplit (View)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def extractionFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ∃ n, extractionChecks ctx.bundle dummy (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

/-- Separate the single-program probability estimate from its persistence
along external histories, so either volume accounting can use both facts. -/
structure RelationEstimate (dummy : Digest) (event : {A : Type} → OracleProgram.Program A → World → Prop)
    (rate : ENNReal) : Prop where
  continued : ∀ e n, ¬extractionFailure ctx key decode a dummy e →
    event (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2 →
    event (prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)) e.2
  bound : ∀ {A : Type} (p : OracleProgram.Program A),
    law {w | event p w} ≤ rate * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law

theorem RelationEstimate.lifetime {dummy : Digest} {event : {A : Type} → OracleProgram.Program A → World → Prop}
    {rate : ENNReal} (estimate : RelationEstimate ctx key decode a dummy (@event) rate) (coins : Measure Tape) :
    let μ := coins.prod law
    μ {e | ¬extractionFailure ctx key decode a dummy e ∧
      ∃ n, event (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2} ≤
      rate * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ :=
  lifetime_program_risk_on ctx key decode a coins _ _ rate estimate.continued estimate.bound

theorem external_extraction_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | extractionFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^158) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ :=
  lifetime_program_risk ctx key decode a coins _ _ (extraction_continued ctx.bundle dummy)
    (program_extraction_risk ctx.bundle dummy)

/-- Remaining faults on the first falsely accepted submission after the final
extraction checks are accounted for. -/
def firstRelationFailure (dummy : Digest) (e : Tape × World) : Prop :=
  let pre := setup ctx key decode
  let d := (run pre e.2).run.1
  ¬openingFailure ctx key decode a dummy e ∧ ¬extractionFailure ctx key decode a dummy e ∧
  ∃ n, firstBadAt ctx.bundle pre a e n ∧
    ∃ (c : Context M) (mem : M), d.decode ((state ctx.bundle d a e n).machine.tapes 0) = some (c,mem) ∧
      ∃ prior reached work progress, ∃
        (verified : (run (program c mem) e.2).run.1 = .verification prior (.verification reached (.verification work (.done progress)))),
        let log := history ctx.bundle pre a e (n+1)
        ConstructedGoldPbsBlindKeyWork.Open (nttRoot c.runtime.tables) (ConstructedGoldPbsBlindSplit.tables dummy e.2 log c) c ∨
          ∃ (prepared : NativeGoldPcsWorkers.Prepared) (view : View dummy (original c) e.2 prior reached work prepared log),
            SourceHistoryOwnerLog.selected log view.context work.terminal.source.root = view.log ∧
            ∃ factors : Factors dummy (original c) e.2 prior reached log,
              ConstructedGoldPbsSetupResidual.Links dummy c mem e.2 prior reached work progress verified view factors

theorem stage_extraction_or_relation (dummy : Digest) (e : Tape × World)
    (h : firstStageFailure ctx key decode a dummy e) :
    extractionFailure ctx key decode a dummy e ∨ firstRelationFailure ctx key decode a dummy e := by
  classical
  by_cases hit : extractionFailure ctx key decode a dummy e
  · exact Or.inl hit
  let pre := setup ctx key decode
  obtain ⟨clean,n,first,c,mem,decoded,prior,reached,work,progress,verified,fault⟩ := h
  right
  refine ⟨clean,hit,n,first,c,mem,decoded,prior,reached,work,progress,verified,?_⟩
  rcases fault with blind | ⟨prepared,view,selected,links | equality | hidden | tail⟩
  · exact Or.inl blind
  · exact Or.inr ⟨prepared,view,selected,links⟩
  all_goals
    let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
    obtain ⟨called,c',mem',decoded',pass,_⟩ := first.1
    have calibrated : c.bundle = ctx.bundle :=
      (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans decoded'))).trans pass.1
    have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
    exfalso
    apply hit
    refine ⟨n+1,?_⟩
    change extractionChecks ctx.bundle dummy outer e.2
    rw [←calibrated]
  · exact Or.inl (ConstructedGoldPbsAlgebraicWork.equality_event dummy _ c mem e.2 outer observed prior reached work progress verified
      view equality (ConstructedGoldPbsSourceMention.standard dummy c mem e.2 prior reached work progress verified view)
      (ConstructedGoldPbsTableDecoder.standard c mem e.2 prior reached work progress verified))
  · rcases ConstructedGoldPbsHidingWork.hiding_event dummy c mem e.2 outer observed prior reached work progress verified view hidden with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases ConstructedGoldPbsTailWork.tail_event dummy c mem e.2 outer observed prior reached work progress verified view tail with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem external_relation_risk (coins : Measure Tape) (dummy : Digest)
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))) :
    let pre := setup ctx key decode
    let μ := coins.prod law
    μ {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      (1/(2 : ENNReal)^132) * expectedServiceWork ctx.bundle pre a μ +
      (1/(2 : ENNReal)^255) * (∫⁻ e, observationCount ctx key decode a e ∂μ) +
      (1/(2 : ENNReal)^159 + 1/2^158) * (∫⁻ e, externalOracleWork ctx key decode a e ∂μ) +
      openingRate * (∑' n, ∫⁻ e, openingExcess ctx key decode a n e ∂μ) +
      μ {e | firstRelationFailure ctx key decode a dummy e} := by
  intro pre μ
  have cover : {e | firstStageFailure ctx key decode a dummy e} ⊆ {e | extractionFailure ctx key decode a dummy e} ∪
      {e | firstRelationFailure ctx key decode a dummy e} := fun e => stage_extraction_or_relation ctx key decode a dummy e
  have bound := ((measure_mono (μ := μ) cover).trans (measure_union_le _ _)).trans (add_le_add
    (external_extraction_risk ctx key decode a coins dummy) le_rfl)
  apply (external_transcript_risk ctx key decode a coins dummy primitive).trans
  apply (add_le_add le_rfl bound).trans_eq
  simp only [add_mul]
  ac_rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
