module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalBlindTransforms
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldPbsBlindSplit
open ClassicalGoldRoleBundle (Bundle roleIndex)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

def linkageChecks (M : Type) {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (w : World) : Prop :=
  (∃ pos, ConstructedGoldPbsEndpointKernel.Hazard M p bundle dummy pos w) ∨
    ∃ pos, ConstructedGoldPbsCyclicKernel.Hazard M p bundle dummy pos w

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def linkageFailure (dummy : Digest) (e : Tape × World) : Prop :=
  ¬extractionFailure ctx key decode a dummy e ∧
    ∃ n, linkageChecks M ctx.bundle dummy (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2

theorem linkage_estimate (dummy : Digest) :
    RelationEstimate ctx key decode a dummy (linkageChecks M ctx.bundle dummy) (1/(2 : ENNReal)^238) := by
  constructor
  · intro e n clean h
    let p := prefixProgram ctx.bundle (setup ctx key decode) a e.1 (n+1)
    have safe : ¬GlobalReferenceBad.OtherBad p e.2 := fun h => clean ⟨n+1,Or.inr (Or.inr (Or.inr h))⟩
    have coverage : ¬ProgramReceiptCoverage.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inl h)))
    have collision : ¬ProgramReceiptCollision.Bad p e.2 := fun h => safe (Or.inr (Or.inr (Or.inr h)))
    rcases h with ⟨pos,i,side,⟨w⟩⟩ | ⟨pos,i,⟨w⟩⟩
    · exact Or.inl ⟨pos,i,side,ConstructedGoldPbsEndpointKernel.continued w _ coverage collision⟩
    · exact Or.inr ⟨pos,i,ConstructedGoldPbsCyclicKernel.continued w _ coverage collision⟩
  · intro A p
    have edge := (CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsEndpointKernel.conditional M p ctx.bundle dummy)).trans
      (selected_bytes_bound p _)
    have cycle := (CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsCyclicKernel.conditional M p ctx.bundle dummy)).trans
      (selected_bytes_bound p _)
    apply ((measure_union_le _ _).trans (add_le_add edge cycle)).trans
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change 18*ConstructedGoldPbsEndpointKernel.roundRate + 19*ConstructedGoldPbsEndpointKernel.roundRate ≤ _
    rw [←add_mul]
    have raw := NativeGoldNttCompressionKernel.production_rate
    rw [NativeGoldNttCompressionKernel.production_rate_eq] at raw
    apply (mul_le_mul_of_nonneg_right (by norm_num : (18+19 : ENNReal) ≤ 64) (by positivity)).trans
    simpa only [ConstructedGoldPbsEndpointKernel.roundRate,ZMod.card] using raw

theorem external_linkage_risk (coins : Measure Tape) (dummy : Digest) :
    let μ := coins.prod law
    μ {e | linkageFailure ctx key decode a dummy e} ≤
      (1/(2 : ENNReal)^238) * ∫⁻ e, externalOracleWork ctx key decode a e ∂μ := by
  exact (linkage_estimate ctx key decode a dummy).lifetime ctx key decode a coins

theorem linkage_cases (dummy : Digest) (e : Tape × World)
    (failed : firstBlindRelation ctx key decode a remainingBlindProducts dummy e) :
    linkageFailure ctx key decode a dummy e ∨ firstBlindRelation ctx key decode a ConstructedGoldPbsBlindNttWork.Remaining dummy e := by
  classical
  obtain ⟨opened,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,different⟩ := failed
  let pre := setup ctx key decode
  let outer := prefixProgram ctx.bundle pre a e.1 (n+1)
  let source := tables dummy e.2 (run outer e.2).run.2 c
  rcases different with link | rest
  case inr => exact Or.inr ⟨opened,extract,lookup,n,first,c,mem,decoded,prior,reached,work,progress,verified,rest⟩
  obtain ⟨called,c',mem',dec',pass,_⟩ := first.1
  have calibrated : c.bundle = ctx.bundle :=
    (congrArg (fun p : Context M × M => p.1.bundle) (Option.some.inj (decoded.symm.trans dec'))).trans pass.1
  have observed := submitted_observed ctx.bundle pre a e n c mem called decoded
  let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original c).monomial.accumulator prior.prior.built prior.prior.radix
  have split : (∃ r ∈ prior.prior.progress.receipts, let runtime := r.call.context native.tables native.fieldFuel r.before
          ∃ prepared, ConstructedGoldNativeOpening.PublicWrong c.bundle .coefficients runtime dummy e.2 r.work prepared (run outer e.2).run.2) ∨
      linkageChecks M c.bundle dummy outer e.2 ∨ GlobalReferenceBad.OtherBad outer e.2 := by
    by_cases cyclic : ConstructedGoldPbsEndpointWork.WrongCyclic c source
    · rcases ConstructedGoldPbsCyclicKernel.standard_event c mem e.2 outer observed prior reached work progress verified dummy cyclic with
        ⟨r,member,_,wrong⟩ | hit | other
      · exact Or.inl ⟨r,member,wrong⟩
      · exact Or.inr (Or.inl (Or.inr hit))
      · exact Or.inr (Or.inr other)
    have endpoints : ∃ side : Bool, if side then (trace source).output (AccumulatorTrace.last shape) ≠
        ConstructedGoldPbsExperiment.claimedAccumulator c else (trace source).input (AccumulatorTrace.first shape) ≠ publicInitial c := by
      by_contra no
      apply link
      refine ⟨?_,?_,?_⟩
      · by_contra wrong
        exact no ⟨false,wrong⟩
      · by_contra wrong
        exact no ⟨true,wrong⟩
      · by_contra wrong
        exact cyclic wrong
    obtain ⟨side,wrong⟩ := endpoints
    rcases ConstructedGoldPbsEndpointStandard.standard_cases c mem e.2 prior reached work progress verified dummy outer observed side wrong with
        ⟨r,member,_,fault⟩ | hit | other
    · exact Or.inl ⟨r,member,fault⟩
    · exact Or.inr (Or.inl (Or.inl hit))
    · exact Or.inr (Or.inr other)
  rcases split with ⟨r,member,wrong⟩ | hit | other
  · have covered := NativeGoldAccumulatorReceiptCoverage.standard_witness c mem e.2 outer observed prior reached work progress verified dummy r member wrong
    rw [calibrated] at covered
    obtain ⟨w⟩ := covered
    exact (opened (opening_failure_subset ctx key decode a dummy (Or.inr (Or.inr
      (executable_batch_covered ctx key decode a e (n+1) (roleIndex .coefficients) r.before.profile dummy w))))).elim
  · rw [calibrated] at hit
    exact Or.inl ⟨extract,n+1,hit⟩
  · exact (extract ⟨n+1,Or.inr (Or.inr (Or.inr other))⟩).elim

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
