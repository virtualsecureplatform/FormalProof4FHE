module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardExposure
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardOpening
open ConstructedGoldPbsBlindSplit (target origin radius)
open ConstructedGoldPbsHadamardExposure (reader execution)
open ConstructedGoldClassicalStandardEntry (original program)
open OracleProgram (run)
noncomputable section
local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem witness {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (truthful : ObservationReplay.Agrees world history) (observed : (run (program ctx memory) world).run.2.Sublist history) :
    let before := prior.prior.prior
    let native := before.built.context
    let source := NativeGoldRelationCandidates.tables (reader ctx.bundle dummy) history native.shape before.prepared.keys.val
    ¬NativeGoldRelationRecovery.Matched native before.claim source →
      (∃ profile, Nonempty (SingleOpeningLifetimeSoundness.Witness M dummy
        (OriginalHelperAnyProfile.retarget (target ctx.bundle) profile) radius world history)) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  intro before native source mismatch
  obtain ⟨⟨rt,made,incoming⟩,accepted⟩ := execution ctx memory world prior _ computed
  have pre := NativeGoldRelationAccepted.source_origin native ctx.single memory world before.prepared before.machine before.claim
    before.query before.terminal before.progress accepted
  obtain ⟨_,_,sc,vc,_,_⟩ := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp pre.1
  have failed : ∃ i : Fin native.shape.numFactors.val,
      (native.proof.values.val[i.val]'(vc.symm ▸ i.isLt)).val.map NativeFieldRepresentation.goldValue ≠
        List.ofFn (NativeGoldTailSource.fold native.shape.width.val before.claim.query (source i) 0) := by
    by_contra! all
    apply mismatch
    apply List.ext_getElem (by rw [List.length_map,List.length_ofFn,vc])
    intro k left right
    simp only [List.getElem_map,List.getElem_ofFn]
    exact all ⟨k,by simpa only [List.length_ofFn] using right⟩
  obtain ⟨i,wrong⟩ := failed
  let obj := native.sources.val[i.val]'(sc.symm ▸ i.isLt)
  have atSrc : native.sources.val[i.val]? = some obj := List.getElem?_eq_getElem _
  obtain ⟨r,mem,_,same,query,value,checked,log⟩ := NativeGoldRelationAccepted.opening_at_source native ctx.single memory world
    before.prepared before.machine before.claim before.query before.terminal before.progress accepted i.val obj atSrc
  let candidate := r.call.context native.tables native.fieldFuel r.before
  have retained := ConstructedGoldPbsHadamardContext.retained_sources _ _ _ _ _ _ _ made
  have role : candidate.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients := by
    change r.call.source.parameters = _
    rw [same]
    exact retained obj (List.mem_of_getElem? atSrc)
  have shape : native.shape = ConstructedGoldPbsHadamardContract.goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  have small : NativeGoldSingleZeroFrameBounds.Small native.shape := by rw [shape]; unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
  have capacity : native.shape.numFactors.val ≤ 2^21 := by rw [shape]; decide +kernel
  have bounds : ∀ obj ∈ native.sources.val, obj.parameters.width.val ≤ 4 ∧ obj.parameters.numVariables.val ≤ 21 := by
    intro obj member
    rw [retained obj member]
    exact ⟨ClassicalGoldParameterBounds.entry_width ctx.bundle 0,ClassicalGoldParameterBounds.entry_arity ctx.bundle 0⟩
  obtain ⟨extension,_,width,arity⟩ := ConstructedGoldPbsProductFrames.relation_frames native ctx.single memory world before.prepared
    before.machine before.claim before.query before.terminal before.progress accepted small capacity bounds r mem
  have parent : native.parent = before.binding.parent := (NativeGoldPbsHadamardContext.construct_spec _ _ _ made).2.2.2.2.2.1.trans incoming
  have start := (ConstructedGoldClassicalInitialFrames.initialized (original ctx) memory world prior reached result computed).2.1
  have framed := ConstructedGoldPbsProductFrames.receipt_framed native.tables native.fieldFuel ctx.single native.workerFuel world r checked
    width arity (NativeTranscriptFraming.of_extension (parent.symm ▸ start) extension)
  have logs := (log.trans (ConstructedGoldPbsBlindKeyView.relation_observed (original ctx) memory world prior _ computed)).trans observed
  let allocation := AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry ctx.bundle 0)
    (ClassicalGoldRoleBundle.entry_good ctx.bundle 0) candidate role
  rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy candidate world r.work allocation history ctx.single
    native.workerFuel r.memory ⟨framed,r.completion,r.after,checked.1,checked.2,logs⟩ truthful with available | bad
  · left
    let view := Classical.choice available
    obtain ⟨key,atKey,hashed,root⟩ := ConstructedGoldPbsProductCandidates.forall₂_index pre.2.2.2 i.val obj atSrc
    have hashedAt : key.1 = view.context := by
      apply Option.some.inj
      rw [←hashed]
      have pars : obj.parameters = candidate.parameters := (congrArg (·.parameters) same).symm
      rw [pars]
      exact view.hashed
    have rootAt : key.2 = candidate.root := root.trans (congrArg (·.root) same).symm
    have readAt : source i = NativeGoldKeySwitchProductCandidates.natural (NativeGoldSingleSourceMeaning.View.cube view radius) native.shape.width.val := by
      unfold source NativeGoldRelationCandidates.tables
      rw [atKey]
      dsimp only [reader,NativeGoldBlindNttExposure.read]
      rw [hashedAt,rootAt,NativeGoldSingleSourceMeaning.View.selected_log view]
      exact (NativeGoldRelationCandidates.reading_view view _ role (origin ctx.bundle).primitive (origin ctx.bundle).capacity radius _).symm
    have models : candidate.query.models = before.claim.query := (congrArg (·.models) query).trans
      (NativeGoldRelationAccepted.algebra_contract native ctx.single memory world before.prepared before.machine before.claim
        before.query before.terminal before.progress accepted).2.2.2.1
    have w : candidate.parameters.width.val = native.shape.width.val := by
      rw [role,shape]
      exact (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .coefficients).2.1
    rw [readAt,NativeGoldKeySwitchProductCandidates.natural_fold w _ _ models] at wrong
    have valueEq := Option.some.inj ((List.getElem?_eq_getElem (vc.symm ▸ i.isLt)).symm.trans value)
    rw [valueEq] at wrong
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
      verifierFuel := native.workerFuel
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

open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (Input World law)
open PrivateCoinByteMachine (Instruction)
open PrivateCoinReplay (Tape)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory

def Failure (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : NativeRootMessage.Digest) (e : Tape × World) : Prop :=
  (∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel e) ∨
    OriginalHelperAnyProfile.Failure M code publicData privateData dummy (target bundle) radius e

theorem lifetime_bound (M : Type) (bundle : Bundle) (coins : Measure Tape) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : NativeRootMessage.Digest) :
    (coins.prod law) {e | Failure M bundle code publicData privateData dummy e} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^136) := by
  let root := fun e => ∃ fuel, PrivateCoinSharedHash.Root code publicData privateData dummy fuel e
  let opening := OriginalHelperAnyProfile.Failure M code publicData privateData dummy (target bundle) radius
  have incl : {e | Failure M bundle code publicData privateData dummy e} ⊆
      {e | root e} ∪ {e | opening e ∧ ¬root e} := by
    intro e failed
    by_cases h : root e
    · exact Or.inl h
    · exact Or.inr ⟨failed.resolve_left h,h⟩
  let role := ConstructedGoldArithmeticCalibration.role .coefficients
  have pars := (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients)).compatible
  have compatible : SingleOpeningCalibration.Matches (target bundle) role := ⟨pars.width,pars.height,pars.message,pars.queries⟩
  have width : 3 ≤ (target bundle).parameters.width.val := by rw [compatible.width]; decide +kernel
  apply (measure_mono incl).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add (PrivateCoinSharedHash.lifetime_bound coins code publicData privateData dummy)
    (OriginalHelperAnyProfile.joint_bound M coins code publicData privateData dummy (target bundle) (origin bundle)
      role compatible width)).trans
  rw [←mul_add]
  exact mul_le_mul' le_rfl ConstructedGoldPbsOpeningWork.rate_le

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardOpening
