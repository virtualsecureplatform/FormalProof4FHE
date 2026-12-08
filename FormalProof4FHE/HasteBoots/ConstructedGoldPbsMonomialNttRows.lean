module
public import FormalProof4FHE.HasteBoots.NativeGoldBlindNttOpening
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialNttRows
open ConstructedGoldPbsBlindSplit
open NativeGoldNttLinkEvents (transform sourceRows)
open OracleProgram (run)
noncomputable section

theorem receipt_at {M : Type} (ctx : NativeGoldMonomialPreparation.Context) (start : NativeGoldMonomialPreparation.Start)
    (choose : NativeGoldBatchPcsProgram.Scheduler M) (memory : M) (world : InputIndexedOracle.World)
    (progress : NativeGoldPbsNttLoop.Progress M)
    (prepared : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    (computed : (run (NativeGoldMonomialPreparation.nttProgram ctx start choose memory) world).run.1 = .done progress)
    (j : Fin 2) :
    ∃ r ∈ progress.receipts, r.call.index = j.val ∧ ctx.coefficients.val[j.val]? = some r.call.coefficients ∧
      ctx.proof.evaluations.val[j.val]? = some r.call.evaluations.root ∧ r.call.evaluations.parameters = ctx.evaluations ∧
      NativeGoldPbsNttLoop.Checked ctx.tables start.shape ctx.fieldFuel choose ctx.workerFuel world r := by
  have facts := NativeGoldMonomialPreparation.initialized ctx choose memory world start progress prepared computed
  have sources := (NativeGoldMonomialPreparation.program_origin ctx world start prepared).2.2.2.1
  have inside : j.val < progress.receipts.length := by rw [facts.1]; exact j.isLt
  have length := congrArg List.length facts.2.1
  simp only [List.length_map,List.length_zipIdx] at length
  have bound : j.val < (NativeGoldMonomialPreparation.items ctx start).length := by omega
  have fit := bound
  simp only [NativeGoldMonomialPreparation.items,List.length_zip,sources,NativeGoldPbsParameters.publicSources,List.length_map,lt_min_iff] at fit
  have pos := congrArg (fun xs : List NativeGoldPbsNttLoop.Call => xs[j.val]?) facts.2.1
  have zipAt := List.getElem?_eq_getElem (l := (NativeGoldMonomialPreparation.items ctx start).zipIdx 0) (i := j.val) (by simpa using bound)
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,zipAt,Option.map_some] at pos
  have same := Option.some.inj pos
  simp only [List.getElem_zipIdx,NativeGoldMonomialPreparation.items,List.getElem_zip,Nat.zero_add] at same
  refine ⟨_,List.getElem_mem inside,congrArg NativeGoldPbsNttLoop.Call.index same,?_,?_,?_,facts.2.2 _ (List.getElem_mem inside)⟩
  · rw [same,List.getElem?_eq_getElem fit.1.1]
  · rw [same,List.getElem?_eq_getElem fit.1.2]
    simp [sources,NativeGoldPbsParameters.publicSources]
  · rw [same]
    simp [sources,NativeGoldPbsParameters.publicSources]

/-- Each monomial NTT receipt records a completed verification whose reads occur
in the standard verifier's own observation log. -/
theorem observed {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior result)
    (r : NativeGoldPbsNttLoop.Receipt M) (mem : r ∈ prior.work.ntt.receipts) :
    let c := prior.context
    let native := r.call.context c.tables prior.work.start.shape c.fieldFuel c.workerFuel r.before
    let child := NativeGoldNttRelationProgram.program native ctx.batch r.memory
    (run child world).run.1 = .verification r.work (.done r.completion) ∧
      (run child world).run.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  intro c native child
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have actual := NativeGoldMonomialProgram.program_origin prior.context ctx.batch ctx.single prior.prior.progress.memory world prior.work _ mono.2.2
  have trace := NativeGoldPbsNttLoop.loop_trace c.tables prior.work.start.shape c.fieldFuel ctx.batch c.workerFuel
    0 (NativeGoldMonomialPreparation.items c prior.work.start) ⟨prior.work.start.parent,prior.prior.progress.memory,[]⟩ world
  obtain ⟨checked,inside⟩ := (trace.receipts prior.work.ntt actual.ntt r mem).resolve_left (by simp)
  refine ⟨checked,inside.trans ?_⟩
  have sub : (run (NativeGoldMonomialPreparation.nttProgram prior.context prior.work.start ctx.batch prior.prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldMonomialProgram.program prior.context ctx.batch ctx.single prior.prior.progress.memory) world).run.2 := by
    simp only [NativeGoldMonomialProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.prepared,
      NativeGoldMonomialProgram.afterPreparation]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  apply sub.trans
  change List.Sublist _ (run (ConstructedGoldClassicalKeySwitchEntry.program orig memory) world).run.2
  unfold ConstructedGoldClassicalKeySwitchEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  apply List.Sublist.trans _ (List.sublist_append_left _ _)
  unfold ConstructedGoldClassicalMonomialEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,mono.1,ConstructedGoldClassicalMonomialEntry.Prefix.outcome,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator,mono.2.1,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

theorem framed_shape {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (r : NativeGoldPbsNttLoop.Receipt M) (mem : r ∈ prior.work.ntt.receipts) :
    NativeTranscriptFraming.Framed r.before ∧ prior.work.start.shape.polynomialSize.val = 1024 ∧
      prior.work.start.shape.width.val = 4 ∧ NativeGoldNttRelationWire.rowVariables prior.work.start.shape = 11 := by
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
  have ext := (NativeGoldNttFullExtension.trace_parents trace width n items prior.work.ntt exec.ntt).2 r mem (by simp)
  have init := NativeGoldMonomialTranscriptExtension.prepared context world prior.work.start exec.prepared rotations
  rw [allocation.2.1] at init
  have frame := ConstructedGoldClassicalAccumulatorFrames.initialized_full orig memory world prior reached result computed
  have size : context.plan.n.val = 1024 := by rw [allocation.2.2.1,planned.1]; rfl
  have geom := ClassicalGoldRoleBundle.stage_geometry ctx.bundle .monomial
  have dim : context.evaluations.numVariables.val = 19 := by rw [allocation.2.2.2.1]; exact geom.1
  have w : context.evaluations.width.val = 4 := by rw [allocation.2.2.2.1]; exact geom.2.1
  have count : prior.work.start.shape.numPolynomials.val = 2048 := by rw [shape.2.2.1,dim,w,size]; decide +kernel
  exact ⟨NativeTranscriptFraming.of_extension frame (init.trans ext),(congrArg Fin.val shape.1).trans size,
    (congrArg Fin.val shape.2.1).trans w,by simp only [NativeGoldNttRelationWire.rowVariables,count]; decide +kernel⟩

theorem wrong_receipt {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior result)
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (psi : NativeFields.Goldilocks)
    (wrong : WrongMonomialTransform psi (tables dummy world history ctx)) :
    ∃ r ∈ prior.work.ntt.receipts,
      r.call.coefficients.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      r.call.evaluations.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      ¬NTTRowCheck.Relation (transform 10 psi)
        (sourceRows 10 11 (table ctx.bundle dummy history (contextDigest ctx.bundle world,r.call.coefficients.root) 4))
        (sourceRows 10 11 (table ctx.bundle dummy history (contextDigest ctx.bundle world,r.call.evaluations.root) 4)) := by
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have fields := ConstructedGoldClassicalMonomialEntry.nativeContext_spec orig.monomial prior.prior prior.context mono.2.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world _ _ _ _ _ _ mono.1
  have objects := ConstructedGoldClassicalAccumulatorEntry.build_spec orig.monomial.accumulator _ _ acc.2.1
  have actual := NativeGoldMonomialProgram.program_origin prior.context ctx.batch ctx.single prior.prior.progress.memory world prior.work _ mono.2.2
  have bad : ∃ (j : Fin 2) (row : Fin 728) (half : Bool),
      poly (rootTable ctx.bundle dummy world history ctx.monomialProof.evaluations.val j.val) row.val half ≠
        BlindRotationNTT.transform 10 psi (poly (rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val j.val) row.val half) := by
    rcases wrong with ⟨row,half,h⟩ | ⟨row,half,h⟩
    · exact ⟨0,row,half,h⟩
    · exact ⟨1,row,half,h⟩
  obtain ⟨j,row,half,h⟩ := bad
  obtain ⟨r,mem,_,co,ev,role,_⟩ := receipt_at _ _ _ _ _ _ actual.prepared actual.ntt j
  rw [fields.2.2.2.2.1,List.getElem?_take_of_lt j.isLt] at co
  obtain ⟨bound,atCo⟩ := List.getElem?_eq_some_iff.mp co
  have k : j.val < 4 := by have := j.isLt; omega
  have got := objects.1.get (i := j.val) (by simpa using k) bound
  simp only [List.get_eq_getElem,List.getElem_finRange,atCo] at got
  have ids := ConstructedGoldClassicalAccumulatorEntry.accumulator_spec _ _ _ got
  have root : ctx.proof.payload.sources.accumulators.val[j.val]? = some r.call.coefficients.root := ids.2
  rw [fields.2.2.2.2.2.1] at ev
  change ctx.monomialProof.evaluations.val[j.val]? = some r.call.evaluations.root at ev
  refine ⟨r,mem,?_,role.trans fields.2.2.2.1,?_⟩
  · fin_cases j <;> exact ids.1
  · unfold rootTable at h
    rw [List.getD_eq_getElem?_getD,ev,List.getD_eq_getElem?_getD,root,Option.getD_some,Option.getD_some] at h
    exact ConstructedGoldPbsBlindNttRows.wrong_row _ _ _ row half h

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialNttRows
