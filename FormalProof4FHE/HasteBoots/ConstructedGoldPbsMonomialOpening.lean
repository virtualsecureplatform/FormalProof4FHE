module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialOpening
open OracleProgram (run)
noncomputable section

theorem receipt {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (side : Bool) (dummy : NativeRootMessage.Digest) :
    ∃ r ∈ prior.progress.receipts,
      r.call.source.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      r.call.source.root = ctx.monomialProof.evaluations.val.getD (if side then 1 else 0) dummy ∧
      r.call.query.models = prior.work.claim.query ∧
      r.call.value = (if side then prior.work.terminal.last else prior.work.terminal.first) ∧
      SingleOpeningAvailability.Framed (r.call.context prior.context.tables prior.context.fieldFuel r.before) ∧
      NativeGoldRelationOpenings.Checked prior.context.tables prior.context.fieldFuel ctx.single prior.context.workerFuel world r ∧
      (run (NativeGoldPcsProgram.program (r.call.context prior.context.tables prior.context.fieldFuel r.before)
        ctx.single prior.context.workerFuel r.memory) world).run.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  let c := prior.context
  let w := prior.work
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior c _ key.1
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ mono.2.1
  have actual := NativeGoldMonomialProgram.program_origin c ctx.batch ctx.single prior.prior.progress.memory world w _ mono.2.2
  have prep := NativeGoldMonomialPreparation.program_origin c world w.start actual.prepared
  have counts := NativeGoldMonomialWire.counts_spec _ _ prep.2.1
  have terminal := NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ actual.terminal
  let index : ℕ := if side then 1 else 0
  have inside : index < 2 := by cases side <;> decide
  have size : (NativeGoldMonomialProgram.items c w).length = 2 := by
    simp only [NativeGoldMonomialProgram.items,List.length_zip,prep.2.2.2.1,NativeGoldPbsParameters.publicSources,
      List.length_map,counts.1,counts.2.2.1,counts.2.2.2.1,Nat.min_self]
  let item := (NativeGoldMonomialProgram.items c w)[index]'(size.symm ▸ inside)
  have trace := NativeGoldRelationOpenings.loop_trace c.tables w.terminal.query c.fieldFuel ctx.single c.workerFuel 0
    (NativeGoldMonomialProgram.items c w) ⟨w.machine.inner.state.transcript,w.ntt.memory,[]⟩ world
  have listed : (⟨index,item.1.1,w.terminal.query,item.1.2,item.2⟩ : NativeGoldRelationOpenings.Call) ∈
      prior.progress.receipts.map NativeGoldRelationOpenings.Receipt.call := by
    rw [trace.done_calls prior.progress actual.opened]
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨(item,index),?_,rfl⟩
    have atItem := List.getElem_mem (l := (NativeGoldMonomialProgram.items c w).zipIdx) (n := index)
      (by simpa only [List.length_zipIdx,size] using inside)
    simpa only [List.getElem_zipIdx,Nat.zero_add,item] using atItem
  obtain ⟨r,member,same⟩ := List.mem_map.mp listed
  obtain ⟨checked,log⟩ := (trace.receipts prior.progress actual.opened r member).resolve_left (by simp)
  have small : c.evaluations.width.val ≤ 4 ∧ c.evaluations.numVariables.val ≤ 21 := by
    rw [allocation.2.2.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width ctx.bundle .monomial,ClassicalGoldParameterBounds.stage_arity ctx.bundle .monomial⟩
  have calls : ∀ item ∈ NativeGoldMonomialProgram.items c w,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item present
    have ev := (List.of_mem_zip (List.of_mem_zip present).1).1
    rw [prep.2.2.2.1] at ev
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ev
    rw [←eq]
    exact small
  obtain ⟨ext,_,width,arity⟩ := (ConstructedGoldPbsProductFrames.trace_frames trace calls prior.progress actual.opened r member).resolve_left (by simp)
  have shapeSmall : NativeGoldSingleZeroFrameBounds.Small (NativeGoldMonomialWire.productShape c.evaluations) :=
    ⟨small.1,by change 2 ≤ 2^21; decide,by change max 2 (max 1 0) ≤ 1024; decide⟩
  have zero : NativeTranscriptExtension.Extends w.ntt.parent w.machine.inner.state.transcript := by
    rw [actual.machine]
    exact NativeGoldSingleZeroTranscriptExtension.execute_extension _ _ _ _ _ shapeSmall
  have nttFrame := (ConstructedGoldPbsMonomialCandidateSource.sources ctx memory world prior reached result computed dummy).2.2.2.1
  have framed := ConstructedGoldPbsProductFrames.receipt_framed _ _ _ _ _ r checked width arity
    (NativeTranscriptFraming.of_extension nttFrame (zero.trans ext))
  have sourceAt := congrArg NativeGoldRelationOpenings.Call.source same
  have valueAt := congrArg NativeGoldRelationOpenings.Call.value same
  simp only [item,NativeGoldMonomialProgram.items,List.getElem_zip] at sourceAt valueAt
  simp only [prep.2.2.2.1,NativeGoldPbsParameters.publicSources,List.getElem_map] at sourceAt
  have rootAt := congrArg (·.root) sourceAt
  have value : c.proof.values.val[index]? = some r.call.value := by
    rw [List.getElem?_eq_getElem (counts.2.2.1.symm ▸ inside),valueAt]
  refine ⟨r,member,(congrArg (·.parameters) sourceAt).trans allocation.2.2.2.1,?_,
    (congrArg NativeGoldRelationOpenings.Call.query same |> congrArg (·.models)).trans terminal.2.2.2.2,?_,framed,checked,log.trans ?_⟩
  · have proofAt : c.proof = ctx.monomialProof := allocation.2.2.2.2.2.1
    rw [←proofAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (counts.1.symm ▸ inside)]
    exact rootAt
  · cases side
    · exact Option.some.inj (value.symm.trans terminal.2.1)
    · exact Option.some.inj (value.symm.trans terminal.2.2.1)
  have sub : (run (NativeGoldMonomialProgram.openings c w ctx.single) world).run.2.Sublist
      (run (NativeGoldMonomialProgram.program c ctx.batch ctx.single prior.prior.progress.memory) world).run.2 := by
    simp only [NativeGoldMonomialProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.prepared,
      NativeGoldMonomialProgram.afterPreparation,actual.ntt,NativeGoldMonomialProgram.afterNTT,NativeGoldSingleZeroVerifier.run_steps,
      ←actual.machine,NativeGoldMonomialProgram.afterZero,actual.finished,actual.terminal,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  apply sub.trans
  change List.Sublist _ (run (ConstructedGoldClassicalKeySwitchEntry.program orig memory) world).run.2
  unfold ConstructedGoldClassicalKeySwitchEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  apply List.Sublist.trans _ (List.sublist_append_left _ _)
  unfold ConstructedGoldClassicalMonomialEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,mono.1,ConstructedGoldClassicalMonomialEntry.Prefix.outcome,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator,mono.2.1,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

open ConstructedGoldPbsBlindSplit (tables table contextDigest origin radius target)
open ConstructedGoldClassicalStandardEntry (program)
local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem witness {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (truthful : ObservationReplay.Agrees world history) (observed : (run (program ctx memory) world).run.2.Sublist history) :
    ConstructedGoldPbsMonomialExposure.OpeningError prior.work (tables dummy world history ctx) →
      (∃ profile, Nonempty (SingleOpeningLifetimeSoundness.Witness M dummy
        (OriginalHelperAnyProfile.retarget (target ctx.bundle) profile) radius world history)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  intro failed
  obtain ⟨side,wrong⟩ := failed
  obtain ⟨r,_,params,root,models,value,framed,checked,log⟩ := receipt ctx memory world prior reached result computed side dummy
  let candidate := r.call.context prior.context.tables prior.context.fieldFuel r.before
  have role : candidate.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients := params
  have width : candidate.parameters.width.val ≤ 4 := role ▸ ClassicalGoldParameterBounds.entry_width ctx.bundle 0
  have arity : candidate.parameters.numVariables.val ≤ 21 := role ▸ ClassicalGoldParameterBounds.entry_arity ctx.bundle 0
  have logs := log.trans observed
  let allocation := AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry ctx.bundle 0)
    (ClassicalGoldRoleBundle.entry_good ctx.bundle 0) candidate role
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy candidate world r.work allocation history ctx.single
    prior.context.workerFuel r.memory ⟨framed,r.completion,r.after,checked.1,checked.2,logs⟩ truthful with available | bad
  · left
    let view := Classical.choice available
    have hashed := view.hashed
    rw [role] at hashed
    have contextEq : view.context = contextDigest ctx.bundle world :=
      Option.some.inj (hashed.symm.trans (congrArg Prod.fst (NativeGoldPbsParameters.context_exact _ world)))
    have readAt : (tables dummy world history ctx).monomial side =
        NativeGoldKeySwitchProductCandidates.natural (NativeGoldSingleSourceMeaning.View.cube view radius) 4 := by
      change table ctx.bundle dummy history (_,_) 4 = _
      unfold table
      rw [←contextEq,←root]
      change NativeGoldRelationCandidates.reading _ (GoldCommonSourceTable.rectangular _ _ _ dummy view.context candidate.root
        (SourceHistoryOwnerLog.selected history view.context candidate.root) radius) 4 = _
      rw [NativeGoldSingleSourceMeaning.View.selected_log view]
      exact (NativeGoldRelationCandidates.reading_view view _ role (origin ctx.bundle).primitive (origin ctx.bundle).capacity radius _).symm
    have w : candidate.parameters.width.val = 4 := by
      rw [role]
      exact (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .coefficients).2.1
    rw [←value,readAt,NativeGoldKeySwitchProductCandidates.natural_fold w candidate.query.models _ models] at wrong
    have error := (NativeGoldSingleSourceMeaning.View.wrong_value_iff view radius).mp wrong
    have domain := NativeGoldPcsCheckedFrames.prepared_domain candidate world r.work view.prepared width arity
    obtain ⟨sample,⟨sampler⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation candidate world r.work view.prepared
    obtain ⟨priorFrame,link,valid,fits⟩ := id framed
    obtain ⟨digest,_,parsed,_,_⟩ := SingleOpeningPreparedChallenge.prepared_link sampler view.prepared priorFrame link valid fits domain.2
    exact ⟨r.before.profile,⟨{
      candidate := candidate
      sameParameters := role
      sameProfile := rfl
      origin := allocation
      choose := ctx.single
      verifierFuel := prior.context.workerFuel
      memory := r.memory
      work := r.work
      sample := sample
      receipt := sampler
      decoded := SingleOpeningPreparedChallenge.recovered sampler priorFrame digest
      parsed := parsed
      responseFits := domain.2
      accepted := ⟨framed,r.completion,r.after,checked.1,checked.2,logs⟩
      falseClaim := SingleOpeningViewFalseClaim.false_claim view sampler framed domain.2 _ parsed radius error }⟩⟩
  · exact Or.inr bad


end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialOpening
