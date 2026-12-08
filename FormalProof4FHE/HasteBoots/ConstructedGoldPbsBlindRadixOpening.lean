module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixExecution
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixOpening
open ConstructedGoldPbsBlindSplit (table contextDigest origin radius target)
open ConstructedGoldPbsBlindRadixLookup (runtime)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section
local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem witness {A M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (outer : OracleProgram.Program A) (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (dummy : NativeRootMessage.Digest) (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts)
    (layout : NativeGoldRadixLayout.Spec (r.call.context (runtime ctx) r.before) r.reached)
    (common : OriginalGoldLinearValues.Common ctx.bundle .coefficients outer dummy
      (NativeGoldRadixProgram.linearContext (r.call.context (runtime ctx) r.before) r.reached.assembly r.reached.relations)
      ctx.single world r.reached.linearWork r.reached.linear)
    (factor : Fin (2*r.reached.bound.geometry.digits.val+2))
    (mismatch : OriginalGoldLinearCompression.received ctx.bundle .coefficients (r.call.context (runtime ctx) r.before) r.reached factor ≠
      common.query.query.fold (OriginalGoldLinearCompression.tables ctx.bundle .coefficients (r.call.context (runtime ctx) r.before) world r.reached layout dummy
        (run outer world).run.2 factor)) :
    (∃ profile, Nonempty (SingleOpeningLifetimeSoundness.Witness M dummy
      (OriginalHelperAnyProfile.retarget (target ctx.bundle) profile) radius world (run outer world).run.2)) ∨
      NativeRootFamilyLifetime.Bad dummy (run outer world).run.2 := by
  obtain ⟨opening,_,sourceAt,queryAt,accepted,wrong⟩ := ConstructedGoldPbsBlindRadixExecution.wrong_opening
    ctx memory world prior reached work progress computed outer observed dummy r member layout common factor mismatch
  let candidate := opening.call.context (runtime ctx).tables (runtime ctx).fieldFuel opening.before
  let history := (run outer world).run.2
  have roles := (ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed).1 r member
  have role : candidate.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients :=
    roles _ (List.mem_of_getElem? sourceAt)
  have width : candidate.parameters.width.val ≤ 4 := role ▸ ClassicalGoldParameterBounds.entry_width ctx.bundle 0
  have arity : candidate.parameters.numVariables.val ≤ 21 := role ▸ ClassicalGoldParameterBounds.entry_arity ctx.bundle 0
  let allocation := AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry ctx.bundle 0)
    (ClassicalGoldRoleBundle.entry_good ctx.bundle 0) candidate role
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy candidate world opening.work allocation history ctx.single
    (runtime ctx).workerFuel opening.memory accepted ((OracleProgram.run_replay outer).truthful world) with available | bad
  · left
    let view := Classical.choice available
    have hashed := view.hashed
    rw [role] at hashed
    have contextEq : view.context = contextDigest ctx.bundle world :=
      Option.some.inj (hashed.symm.trans (congrArg Prod.fst (NativeGoldPbsParameters.context_exact _ world)))
    have readAt : ConstructedGoldPbsBlindRadixRoots.word ctx.bundle dummy world history r factor.val =
        NativeGoldKeySwitchProductCandidates.natural (NativeGoldSingleSourceMeaning.View.cube view radius) 4 := by
      unfold ConstructedGoldPbsBlindRadixRoots.word ConstructedGoldPbsBlindSplit.rootTable ConstructedGoldPbsBlindRadixRoots.roots table
      rw [List.getD_eq_getElem?_getD,List.getElem?_map,sourceAt,←contextEq]
      change NativeGoldRelationCandidates.reading _ (GoldCommonSourceTable.rectangular _ _ _ dummy view.context candidate.root
        (SourceHistoryOwnerLog.selected history view.context candidate.root) radius) 4 = _
      rw [NativeGoldSingleSourceMeaning.View.selected_log view]
      exact (NativeGoldRelationCandidates.reading_view view _ role (origin ctx.bundle).primitive (origin ctx.bundle).capacity radius _).symm
    have models : candidate.query.models = r.reached.linearWork.query.models := congrArg (·.models) queryAt
    have w : candidate.parameters.width.val = 4 := by
      rw [role]
      exact (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .coefficients).2.1
    change opening.call.value.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn
      (NativeGoldTailSource.fold 4 r.reached.linearWork.query.models (ConstructedGoldPbsBlindRadixRoots.word ctx.bundle dummy world history r factor.val) 0) at wrong
    rw [readAt,NativeGoldKeySwitchProductCandidates.natural_fold w candidate.query.models _ models] at wrong
    have error := (NativeGoldSingleSourceMeaning.View.wrong_value_iff view radius).mp wrong
    have domain := NativeGoldPcsCheckedFrames.prepared_domain candidate world opening.work view.prepared width arity
    obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation candidate world opening.work view.prepared
    obtain ⟨priorFrame,link,valid,fits⟩ := id accepted.1
    obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler view.prepared priorFrame link valid fits domain.2
    exact ⟨opening.before.profile,⟨{
      candidate := candidate
      sameParameters := role
      sameProfile := rfl
      origin := allocation
      choose := ctx.single
      verifierFuel := (runtime ctx).workerFuel
      memory := opening.memory
      work := opening.work
      sample := sample
      receipt := sampler
      decoded := SingleOpeningPreparedChallenge.recovered sampler priorFrame digest
      parsed := parsed
      responseFits := domain.2
      accepted := accepted
      falseClaim := SingleOpeningViewFalseClaim.false_claim view sampler accepted.1 domain.2 _ parsed radius error }⟩⟩
  · exact Or.inr bad

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixOpening
