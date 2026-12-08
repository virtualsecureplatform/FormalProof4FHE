module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupRates
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccumulatorRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldPbsExternalSetup (Key Packet setup)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open ConstructedGoldNativeLookupAllocation (allocation helperTarget helperRole sourceRole)
open NativeGoldBatchOpening (Opening)
open NativePrefixCodec (Vector)
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (decode : Input → Option (Packet M)) (a : Machine)

def primitiveOpening (dummy : Digest) : Set (Tape × World) :=
  {e | ∃ n, NativeRootFamilyLifetime.Bad dummy (history ctx.bundle (setup ctx key decode) a e n)} ∪
    ({e | ∃ n k, singleEarlyAt ctx key decode a e n k ∨ earlyReceiptAt ctx key decode a e n k} ∪ openingHits ctx key decode a dummy)

private theorem read_hit {dummy : Digest} {e : Tape × World} (n k : ℕ) (kind : OpeningKind) (role : Fin 4)
    (h : e ∈ openingHit ctx key decode a kind role n k dummy) : e ∈ primitiveOpening ctx key decode a dummy :=
  Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨(kind,role),h⟩⟩⟩))

theorem external_lookup_job {b : Bundle} (cal : b = ctx.bundle) {stage : Stage} {roots : Vector Digest}
    {template : NativeGoldHelperVerification.Context (Vector Opening)} (dummy : Digest) (e : Tape × World) (n : ℕ)
    (caller : RebuiltCaller M b stage roots template (prefixProgram ctx.bundle (setup ctx key decode) a e.1 n) e.2)
    (idx : Fin caller.toCaller.origin.ready.jobs.length)
    (bounds : let req := (caller.toCaller.origin.ready.jobs.get idx).tag.request
      req.table.length*(req.columns-1) ≤ 2^22 ∧ req.terminal.logicalLength.val+req.table.length-1 ≤ 2^22)
    (extract : ¬extractionFailure ctx key decode a dummy e)
    (bad : CanonicalLookupMembership.Nonmember (caller.toCaller.data idx) dummy) :
    e ∈ primitiveOpening ctx key decode a dummy ∨ lookupFailure ctx key decode a dummy e := by
  classical
  subst b
  by_cases opened : e ∈ primitiveOpening ctx key decode a dummy
  · exact Or.inl opened
  right
  let outer := prefixProgram ctx.bundle (setup ctx key decode) a e.1 n
  let native := ConstructedGoldNativeLookupContext.context ctx.bundle stage roots template
  let alloc := allocation ctx.bundle stage roots template
  let c := caller.toCaller
  let data := c.data idx
  have keep : ¬openingFailure ctx key decode a dummy e := fun h => opened (opening_failure_subset ctx key decode a dummy h)
  refine ⟨⟨keep,extract⟩,n,?_⟩
  by_cases seed : SeedQuoteOrder.Bad OracleProgramMachine.step outer e.2
  · exact Or.inl seed
  rcases lookup_job_cases caller idx dummy (2^22) bounds seed bad with pair | eqn | degree
  · obtain ⟨receipt,_,_⟩ := c.helper_receipt idx
    let target := helperTarget ctx.bundle stage roots template receipt.call
    let sources := RegistryPublicSource.context native
    let origin := RegistryPublicSource.origin native alloc.entries alloc.reachable alloc.references
      (AllocatedLookupContext.assemble_spec alloc.entries alloc.helperHandle alloc.references alloc.template native alloc.assembled).1
    obtain ⟨frames,decoded⟩ := ConstructedGoldNativeLookupIdentity.scalar_decoded ctx.bundle stage roots template caller.chooseHelper
      caller.chooseBatch caller.memory e.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain
    obtain ⟨before,bytes,valid⟩ := caller.framed
    have fits := ConstructedGoldNativeLookupIdentity.statement_fits ctx.bundle stage roots template caller.chooseHelper caller.chooseBatch
      caller.memory e.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain
    have domain := ConstructedGoldNativeLookupIdentity.round_domain ctx.bundle stage roots template caller.chooseHelper caller.chooseBatch
      caller.memory e.2 caller.lookup caller.progress caller.after caller.executed caller.proofDomain
    have framing := ConstructedGoldNativeLookupChallenges.framing c idx
    have root (h : SingleOpeningLifetimeSoundness.SourceBad dummy (SingleOpeningLifetimeSoundness.clean outer) id OracleProgramMachine.step e.2) : False :=
      opened (Or.inl ⟨n,(PrivateCoinSharedHash.source_bad_iff outer dummy e.2).mp h⟩)
    have pcs (h : OpeningLifetimeFamily.Failure M M dummy target sources origin
        (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
        (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) outer OracleProgramMachine.step e.2) : False := by
      rcases h with ⟨pos,⟨w⟩⟩ | ⟨slot,h⟩
      · let role := roleIndex (ConstructedGoldNativeLookupContext.helperStage stage)
        let profile := target.transcript.profile
        have moved := OpeningLifetimeAnchorTransport.witness (left := target) (right := OriginalHelperAnyProfile.retarget (singleTarget ctx role) profile) rfl rfl w
        rw [ProgramOpeningLifetime.history_log] at moved
        rcases primitive_single_origin ctx key decode a e n pos role dummy profile moved with hash | ⟨j,_,k,early⟩ | ⟨j,_,k,hit⟩
        · exact opened (Or.inl ⟨n,hash⟩)
        · exact opened (Or.inr (Or.inl ⟨j,k,Or.inl early⟩))
        · exact opened (read_hit ctx key decode a j k .single role hit)
      · obtain ⟨pos,⟨w⟩⟩ := (CacheBackedBatchLifetimeSoundness.failure_iff M dummy _ (origin slot) _ _ id _ e.2).mp h
        rw [ProgramOpeningLifetime.history_log] at w
        let role := roleIndex stage
        let profile := w.candidate.parent.profile
        have moved : NativeGoldBatchLifetimeSoundness.Witness M dummy (batchAnchor ctx role profile)
            (NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) e.2 (OracleProgram.runPrefix pos outer e.2).run.2 :=
          {w with sameParameters := w.sameParameters.trans (ConstructedGoldNativeLookupContext.registry_parameters ctx.bundle stage roots slot),sameProfile := rfl}
        rcases primitive_batch_origin ctx key decode a e n pos role dummy profile moved with hash | ⟨j,_,k,early⟩ | ⟨j,_,k,hit⟩
        · exact opened (Or.inl ⟨n,hash⟩)
        · exact opened (Or.inr (Or.inl ⟨j,k,Or.inr early⟩))
        · exact opened (read_hit ctx key decode a j k .batch role hit)
    rcases pair with sum | ident
    · rcases CanonicalNativeSumCoverage.false_sum_covered data dummy caller.proofDomain.rootsFit frames decoded fits domain framing seed
        before bytes valid caller.parentDomain target rfl rfl (helperRole stage)
        (ConstructedGoldNativeLookupAllocation.helper_admitted ctx.bundle stage roots template receipt.call)
        (fun _ => sourceRole stage) (ConstructedGoldNativeLookupAllocation.source_admitted ctx.bundle stage roots template) sum with
        hit | hash | fault
      · exact Or.inr (Or.inl hit)
      · exact (root hash).elim
      · exact (pcs fault).elim
    · rcases CanonicalNativeHealingCoverage.false_identity_covered data dummy caller.proofDomain.rootsFit frames decoded fits domain framing seed
        before bytes valid caller.parentDomain target rfl rfl (helperRole stage)
        (ConstructedGoldNativeLookupAllocation.helper_admitted ctx.bundle stage roots template receipt.call)
        (fun _ => sourceRole stage) (ConstructedGoldNativeLookupAllocation.source_admitted ctx.bundle stage roots template) ident with
        hit | hash | fault
      · exact Or.inr (Or.inr (Or.inl hit))
      · exact (root hash).elim
      · exact (pcs fault).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl eqn)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr degree)))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
