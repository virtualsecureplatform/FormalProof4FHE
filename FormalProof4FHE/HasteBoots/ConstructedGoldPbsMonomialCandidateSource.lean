module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompletedMentions
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialCandidates
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialCandidateSource
open OracleProgram (run)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
noncomputable section

theorem sources {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) :
    Framed prior.context.parent ∧ prior.context.plan.rotations.length ≤ 2^21 ∧
    Extends prior.work.start.parent prior.work.ntt.parent ∧ Framed prior.work.ntt.parent ∧
    prior.work.start.bound.evaluationContext = ConstructedGoldPbsBlindSplit.contextDigest ctx.bundle world ∧
    NativeGoldSolinas.value prior.work.start.bound.root = ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables ∧
    prior.context.proof = ctx.monomialProof ∧
    ∀ j : Fin 2, (prior.work.start.bound.evaluationContext,prior.context.proof.evaluations.val.getD j.val dummy) ∈
      NativeParentLedger.direct prior.work.ntt.parent.input := by
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  let context := prior.context
  let original := orig.monomial.accumulator.radix.ntt
  let before := prior.prior.prior
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have actual := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior context _ key.1
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec orig.monomial prior.prior context actual.2.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world before prior.prior.shape prior.prior.ntt
    prior.prior.radix prior.prior.built _ actual.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin orig.monomial.accumulator.radix memory world before prior.prior.shape prior.prior.ntt (.done prior.prior.radix) accumulator.1
  have ntt := ConstructedGoldClassicalNttEntry.program_origin original memory world before prior.prior.shape (.done prior.prior.ntt) radix.1
  have facts := ConstructedGoldClassicalPbsEntry.initialized original.bundle original.id original.lutStep original.repetitions original.binary original.switching
    original.statement original.proof original.runtime original.single memory world before.profile before.parent before.inputs before.binding before.keys before.built
    before.prepared before.machine before.claim before.query before.terminal before.progress ntt.1
  have planned := NativeGoldPublicPlanBounds.build _ original.statement before.inputs facts.2.2.2.1
  have polynomial : context.plan.n.val ≤ 1024 := by
    rw [allocation.2.2.1,planned.1]
    exact Nat.le_refl _
  have rotations : context.plan.rotations.length ≤ 2^21 := by
    rw [allocation.2.2.1,planned.2]
    change 728 ≤ 2^21
    decide +kernel
  have small : context.evaluations.width.val ≤ 4 ∧ context.evaluations.numVariables.val ≤ 21 := by
    rw [allocation.2.2.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width original.bundle .monomial,ClassicalGoldParameterBounds.stage_arity original.bundle .monomial⟩
  have exec := NativeGoldMonomialProgram.program_origin context ctx.batch ctx.single prior.prior.progress.memory world prior.work _ actual.2.2
  have preparation := NativeGoldMonomialPreparation.program_origin context world prior.work.start exec.prepared
  have bound := NativeGoldMonomialWire.binding_origin context.tables context.parent context.plan context.evaluations context.coefficients world prior.work.start.bound preparation.1
  have geometry := bound.2.1
  simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at geometry
  have co : ∀ source ∈ context.coefficients.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    have same := geometry.2.2 source member
    rw [same.1,same.2,← geometry.2.1]
    exact small
  have ev : ∀ source ∈ prior.work.start.evaluations.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21 := by
    intro source member
    rw [preparation.2.2.2.1] at member
    obtain ⟨root,_,same⟩ := List.mem_map.mp member
    cases same
    exact small
  have shape := NativeGoldNttRelationWire.construct_spec _ _ _ prior.work.start.shape preparation.2.2.1
  have width : prior.work.start.shape.width.val ≤ 4 := by rw [shape.2.1]; exact small.1
  have n : prior.work.start.shape.polynomialSize.val ≤ 1024 := by rw [shape.1]; exact polynomial
  have items : ∀ item ∈ NativeGoldMonomialPreparation.items context prior.work.start,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item member
    have pair := List.of_mem_zip (List.of_mem_zip member).1
    exact ⟨co _ pair.1,ev _ pair.2⟩
  have trace := NativeGoldPbsNttLoop.loop_trace context.tables prior.work.start.shape context.fieldFuel ctx.batch context.workerFuel
    0 (NativeGoldMonomialPreparation.items context prior.work.start) ⟨prior.work.start.parent,prior.prior.progress.memory,[]⟩ world
  have initial : Framed context.parent := by
    rw [allocation.2.1]
    exact ConstructedGoldClassicalAccumulatorFrames.initialized_full orig memory world prior reached result computed
  have start := NativeTranscriptFraming.of_extension initial
    (NativeGoldMonomialTranscriptExtension.prepared context world prior.work.start exec.prepared rotations)
  have ext := NativeGoldNttFullExtension.trace trace width n items prior.work.ntt exec.ntt
  have digestAt := bound.2.2.2.2.1
  rw [NativeGoldPbsParameters.context_exact,allocation.2.2.2.1] at digestAt
  have loaded := (NativeGoldMonomialWire.table_spec _ _ _ bound.2.2.1).2.2
  have dimN : context.plan.n.val = 1024 := by rw [allocation.2.2.1,planned.1]; rfl
  rw [allocation.1,dimN,show Nat.log2 1024 = 10 by decide +kernel] at loaded
  change ctx.runtime.tables.load 10 = some prior.work.start.bound.root at loaded
  refine ⟨initial,rotations,ext,NativeTranscriptFraming.of_extension start ext,(Option.some.inj digestAt).symm,
    ?_,allocation.2.2.2.2.2.1,?_⟩
  · simp only [ConstructedGoldPbsIncrementSplit.nttRoot,loaded,Option.elim_some]
  intro j
  obtain ⟨r,mem,_,_,root,params,checked⟩ := ConstructedGoldPbsMonomialNttRows.receipt_at context prior.work.start ctx.batch
    prior.prior.progress.memory world prior.work.ntt exec.prepared exec.ntt j
  have member := NativeGoldNttCompletedMentions.trace trace width n items start (by simp) prior.work.ntt exec.ntt r mem
  have runAt := NativeGoldNttRelationProgram.program_origin _ _ _ _ _ _ checked
  have sampled := NativeGoldNttRelationSampling.program_origin _ _ _ _ _ _ _ world r.work runAt.sampled
  have factsAt := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world r.work.bound sampled.1
  have digest := factsAt.2.2.2.2.1
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row r.call.evaluations.parameters) world).run.1 = _ at digest
  rw [params,bound.2.2.2.2.1] at digest
  change (_,context.proof.evaluations.val.getD j.val dummy) ∈ _
  rw [List.getD_eq_getElem?_getD,root,Option.getD_some,Option.some.inj digest]
  exact member

theorem first_member {A : Type} {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (outer : OracleProgram.Program A) (after : NativeTranscript.Transcript)
    (extended : Extends prior.work.ntt.parent after) (read : ProgramFirstStreamRead.First outer world after.input)
    (bounded : ∀ r ∈ prior.context.plan.rotations, r.val < 2048) :
    let tableAt := fun i => ConstructedGoldPbsBlindSplit.table ctx.bundle dummy (run outer world).run.2
      (prior.work.start.bound.evaluationContext,prior.context.proof.evaluations.val.getD i dummy) 4
    (⟨ConstructedGoldPbsMonomialPublicSource.shape,![tableAt 0,
      NativeGoldMonomialPublicFold.word prior.context.plan bounded (NativeGoldSolinas.value prior.work.start.bound.root),tableAt 1]⟩ :
      NativeGoldRelationCandidates.Member) ∈ NativeGoldMonomialCandidates.candidates ctx.bundle dummy
        (OracleProgram.runPrefix read.position outer world).run.2 after.input := by
  intro tableAt
  obtain ⟨framed,size,start,ntt,_,_,_,mentioned⟩ := sources ctx memory world prior reached result computed dummy
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior _ computed
  have actual := ConstructedGoldClassicalMonomialEntry.program_origin _ memory world prior.prior prior.context _ key.1
  have exec := NativeGoldMonomialProgram.program_origin prior.context ctx.batch ctx.single prior.prior.progress.memory world prior.work _ actual.2.2
  let history := (OracleProgram.runPrefix read.position outer world).run.2
  let source := fun i => (prior.work.start.bound.evaluationContext,prior.context.proof.evaluations.val.getD i dummy)
  have fixed (j : Fin 2) : tableAt j.val = ConstructedGoldPbsBlindSplit.table ctx.bundle dummy history (source j.val) 4 := by
    have seen := (NativeRootExtensionMentions.direct ntt extended).subset (mentioned j)
    have same := ProgramSourceReadCut.resolved dummy read (source j.val) (by
      rw [←ProgramSourceReadCut.sourceKeys_eq_native]
      exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset seen)
    dsimp only [tableAt,ConstructedGoldPbsBlindSplit.table,source,history] at *
    rw [same]
  have left := fixed 0
  have right := fixed 1
  change tableAt 0 = _ at left
  change tableAt 1 = _ at right
  rw [left,right]
  exact NativeGoldMonomialCandidates.prepared_member ctx.bundle dummy history prior.context world prior.work.start
    exec.prepared bounded size framed after (start.trans extended)

theorem canonical_member {A : Type} {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (outer : OracleProgram.Program A) (after : NativeTranscript.Transcript)
    (extended : Extends prior.work.ntt.parent after) (read : ProgramFirstStreamRead.First outer world after.input)
    (bounded : ∀ r ∈ prior.context.plan.rotations, r.val < 2048) :
    (⟨ConstructedGoldPbsMonomialPublicSource.shape,ConstructedGoldPbsMonomialPublicSource.factors
      (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx)
      (NativeGoldMonomialPublicFold.word prior.context.plan bounded (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables))⟩ :
        NativeGoldRelationCandidates.Member) ∈ NativeGoldMonomialCandidates.candidates ctx.bundle dummy
          (OracleProgram.runPrefix read.position outer world).run.2 after.input := by
  obtain ⟨_,_,_,_,digest,root,proof,_⟩ := sources ctx memory world prior reached result computed dummy
  have member := first_member ctx memory world prior reached result computed dummy outer after extended read bounded
  dsimp only at member
  rw [digest,root,proof] at member
  exact member

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialCandidateSource
