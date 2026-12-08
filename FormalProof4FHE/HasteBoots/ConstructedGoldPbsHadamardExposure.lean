module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardRows
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardExposure
open ConstructedGoldPbsHadamardRows (factor)
open ConstructedGoldPbsBlindSplit
open ConstructedGoldClassicalStandardEntry (original program)
open ConstructedGoldPbsHadamardContract (goldShape)
open NativeGoldPbsParameters (retained)
open OracleProgram (run)
noncomputable section

def reader (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) : NativeGoldRelationCandidates.Reader :=
  fun _ key past width => NativeGoldBlindNttExposure.read bundle dummy false key past width

theorem violated (source : Tables) (wrong : WrongProduct source)
    (admitted : NativeGoldPackedShape.Admitted goldShape) :
    NativeGoldRelationRecovery.Violated goldShape admitted (factor source) := by
  obtain ⟨point,lane,bad⟩ := ConstructedGoldPbsHadamardRows.wrong_expression source admitted wrong
  intro vanishes
  apply bad
  obtain ⟨bit,suffix⟩ := point
  rw [FlatMatrixFold.index_succ_val]
  exact vanishes bit suffix lane

/-- The arithmetic relation and its committed source allocation as executed
inside the standard verifier. -/
theorem execution {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result) :
    let before := prior.prior.prior
    (∃ runtime, NativeGoldPbsHadamardContext.construct (ConstructedGoldPbsHadamardContext.input ctx.bundle 8 ctx.repetitions
      ctx.proof.payload.sources.evaluations ctx.binary.roots) runtime = some before.built ∧ runtime.parent = before.binding.parent) ∧
    (run (NativeGoldRelationVerification.program before.built.context ctx.single memory) world).run.1 =
      .verification before.prepared before.machine before.claim before.query before.terminal (.done before.progress) := by
  intro pre
  let first := (original ctx).monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin (original ctx).monomial memory world prior.prior prior.context _ actual.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin (original ctx).monomial.accumulator memory world before prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin (original ctx).monomial.accumulator.radix memory world before prior.prior.shape
    prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin first memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have construction := ConstructedGoldClassicalPbsEntry.program_origin first.bundle first.id first.lutStep first.repetitions first.binary first.switching
    first.statement first.proof first.runtime first.single memory world before.profile _ ntt.1
  have outer := NativeGoldClassicalPbsEntry.program_origin before.profile (retained first.bundle)
    (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching)
    first.statement first.proof first.runtime first.single memory world before.parent before.inputs _ construction.2
  have inner := NativeGoldPbsHadamardEntry.program_origin (retained first.bundle) _ first.statement first.proof.payload
    (NativeGoldClassicalPbsEntry.execution first.runtime before.parent) first.single memory world before.binding before.keys before.built _ outer.2.2.2.2.2.2.2
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := inner.2.1
  have matched : NativeGoldPbsHadamardEntry.input (retained first.bundle)
      (ConstructedGoldClassicalPbsEntry.expected first.id first.lutStep first.repetitions first.binary first.switching).inner
      first.proof.payload.sources length = ConstructedGoldPbsHadamardContext.input first.bundle 8 first.repetitions
        first.proof.payload.sources.evaluations first.binary.roots :=
    ConstructedGoldPbsHadamardEntry.original_input first.bundle first.lutStep first.repetitions first.binary first.switching
      first.proof.payload.sources length digits decomposed
  rw [matched] at constructed
  exact ⟨⟨_,constructed,rfl⟩,inner.2.2.2⟩

theorem keyed_violation {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : WrongProduct (tables dummy world history ctx)) :
    let before := prior.prior.prior
    ∀ admitted : NativeGoldPackedShape.Admitted before.built.context.shape,
      NativeGoldRelationRecovery.Violated _ admitted (NativeGoldRelationCandidates.tables (reader ctx.bundle dummy)
        history before.built.context.shape before.prepared.keys.val) := by
  intro before admitted
  obtain ⟨⟨rt,made,_⟩,accepted⟩ := execution ctx memory world prior result computed
  have shape : before.built.context.shape = goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  have pre := NativeGoldRelationAccepted.source_origin before.built.context ctx.single memory world before.prepared before.machine
    before.claim before.query before.terminal before.progress accepted
  have keyAt (i : Fin 33) : ∃ key, before.prepared.keys.val[i.val]? = some key ∧
      factor (tables dummy world history ctx) i = table ctx.bundle dummy history key 4 := by
    obtain ⟨src,atSrc,role,eq⟩ := ConstructedGoldPbsHadamardRows.factor_source ctx rt before.built made dummy world history i
    obtain ⟨key,atKey,hashed,root⟩ := ConstructedGoldPbsProductCandidates.forall₂_index pre.2.2.2 i.val src atSrc
    rw [role] at hashed
    have fixed := congrArg Prod.fst (NativeGoldPbsParameters.context_exact (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients) world)
    have keyEq : key = (contextDigest ctx.bundle world,src.root) := Prod.ext (Option.some.inj (hashed.symm.trans fixed)) root
    exact ⟨key,atKey,keyEq.symm ▸ eq⟩
  revert admitted
  rw [shape]
  intro admitted
  have eq : NativeGoldRelationCandidates.tables (reader ctx.bundle dummy) history goldShape before.prepared.keys.val =
      factor (tables dummy world history ctx) := by
    funext i
    obtain ⟨key,atKey,agree⟩ := keyAt i
    unfold NativeGoldRelationCandidates.tables
    rw [atKey]
    exact agree.symm
  rw [eq]
  exact violated _ wrong admitted

/-- An accepted run with a false external product has a terminal opening
disagreement or one of the three ZeroCheck events on its bound tables. -/
theorem cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior result)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (wrong : WrongProduct (tables dummy world history ctx)) :
    let before := prior.prior.prior
    let native := before.built.context
    let source := NativeGoldRelationCandidates.tables (reader ctx.bundle dummy) history native.shape before.prepared.keys.val
    ¬NativeGoldRelationRecovery.Matched native before.claim source ∨
      ∃ info, NativeGoldPackedZeroPreflight.metadata native.shape = some info ∧
        ∃ admitted draw first initial points,
        ∃ facts : NativeGoldSingleFirstData.Facts world native.shape native.proof.zero before.machine.inner draw first initial points,
        ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world before.prepared.parent native.shape before.machine.inner equalityDraw points ∧
        ∃ count widths, NativeGoldRelationRecovery.Algebraic world native before.machine.inner info admitted
          draw first initial points facts count widths source := by
  intro before native source
  by_cases matched : NativeGoldRelationRecovery.Matched native before.claim source
  · right
    have checked := (execution ctx memory world prior result computed).2
    obtain ⟨info,metadata,admitted,draw,first,initial,points,facts,eqDraw,eqFacts,count,widths,_,recover⟩ :=
      NativeGoldRelationRecovery.initialized native ctx.single memory world before.prepared before.machine before.claim
        before.query before.terminal before.progress checked
    exact ⟨info,metadata,admitted,draw,first,initial,points,facts,eqDraw,eqFacts,count,widths,
      recover source (keyed_violation ctx memory world prior result computed dummy history wrong admitted) matched⟩
  · exact Or.inl matched

theorem member {A : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (outer : OracleProgram.Program A) (world : InputIndexedOracle.World) (input : InputIndexedOracle.Input)
    (first : ProgramFirstStreamRead.First outer world input) (fields : NativeRootInputView.RelationBindingFields)
    (decoded : NativeGoldRelationKeyDecoder.decode input = some fields) :
    let keys := NativeRootInputView.relationSources fields
    (⟨fields.1,NativeGoldRelationCandidates.tables (reader bundle dummy) (run outer world).run.2 fields.1 keys⟩ :
      NativeGoldRelationCandidates.Member) ∈ NativeGoldRelationCandidates.keyed (reader bundle dummy)
        (OracleProgram.runPrefix first.position outer world).run.2 input := by
  intro keys
  have eq : NativeGoldRelationCandidates.tables (reader bundle dummy) (run outer world).run.2 fields.1 keys =
      NativeGoldRelationCandidates.tables (reader bundle dummy) (OracleProgram.runPrefix first.position outer world).run.2 fields.1 keys := by
    funext i
    unfold NativeGoldRelationCandidates.tables
    cases atKey : keys[i.val]? with
    | none => rfl
    | some key => dsimp only; rw [NativeGoldRelationCandidates.frozen dummy first fields decoded key (List.mem_of_getElem? atKey)]
  rw [eq]
  exact NativeGoldRelationCandidates.keyed_member _ _ _ _ decoded

theorem equality_decoded {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (draw : NativeGoldPackedZeroVerifier.Draw) (points : List (List NativeFieldRepresentation.GoldWord))
    (facts : NativeGoldSingleEqualityData.Facts world prior.prior.prior.prepared.parent prior.prior.prior.built.context.shape
      prior.prior.prior.machine.inner draw points) :
    let before := prior.prior.prior
    NativeGoldRelationKeyDecoder.decode (NativeGoldPackedZeroFieldInvariant.fieldPhase draw.request).pending.input =
      some (before.built.context.shape,NativeGoldRelationPreflight.contexts before.prepared.keys,
        NativeGoldRelationPreflight.roots before.prepared.keys) := by
  intro before
  obtain ⟨⟨rt,made,incoming⟩,checked⟩ := execution ctx memory world prior _ computed
  have frame := (ConstructedGoldClassicalInitialFrames.initialized (original ctx) memory world prior reached result computed).2.1
  have parent : before.built.context.parent = before.binding.parent :=
    (NativeGoldPbsHadamardContext.construct_spec _ _ _ made).2.2.2.2.2.1.trans incoming
  have shape : before.built.context.shape = goldShape := ConstructedGoldPbsHadamardContract.shape _ _ _ _ _ _ made
  have small : NativeGoldSingleZeroFrameBounds.Small before.built.context.shape := by rw [shape]; unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
  have pre := NativeGoldRelationAccepted.source_origin before.built.context ctx.single memory world before.prepared before.machine
    before.claim before.query before.terminal before.progress checked
  have count := ((NativeGoldRelationPreflight.sourceCheck_iff _ _).mp pre.2.1).2.1
  have size : before.prepared.keys.val.length ≤ 2^21 := by rw [←pre.2.2.2.length_eq,count,shape]; decide +kernel
  apply NativeGoldRelationKeyDecoder.decode_complete before.built.context.parent _ (parent.symm ▸ frame) _ _
    (NativeGoldRelationKeyDecoder.frame_valid _ _ small size)
  intro marker named
  rw [←pre.2.2.1]
  exact NativeGoldRelationKeyDecoder.request_avoiding _ _ draw.request facts.header small marker named

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardExposure
