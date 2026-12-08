module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixLookup
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixExecution
open ConstructedGoldPbsBlindRadixLookup (runtime)
open ConstructedGoldClassicalKeySwitchEntry (Context program)
open InputIndexedOracle (World)
open NativeTranscriptFraming (Framed)
open OracleProgram (run)
noncomputable section

private theorem radix_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) :
    (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
  have first : (run (ConstructedGoldClassicalRadixEntry.program ctx.monomial.accumulator.radix memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2 := by
    simp only [ConstructedGoldClassicalAccumulatorEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have second : (run (ConstructedGoldClassicalAccumulatorEntry.program ctx.monomial.accumulator memory) world).run.2.Sublist
      (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 := by
    simp only [ConstructedGoldClassicalMonomialEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  have third : (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2.Sublist
      (run (program ctx memory) world).run.2 := by
    simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind]
    exact List.sublist_append_left _ _
  exact first.trans (second.trans third)

theorem receipt {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts) :
    let c := r.call.context (runtime ctx) r.before
    let child := NativeGoldRadixProgram.program c ctx.single ctx.batch r.memory
    (run child world).run.1 = .lookup r.reached r.lookup ∧ Framed c.parent ∧
      c.input.source.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      (run child world).run.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  intro c child
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let radix := original.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  have frames := ConstructedGoldClassicalRadixFullFrames.initialized_full original memory world prior reached _ computed
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have monomial := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ keySwitch.1
  have accumulator := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix prior.prior.built _ monomial.1
  have actual := ConstructedGoldClassicalRadixEntry.program_origin radix memory world prior.prior.prior prior.prior.shape prior.prior.ntt
    (.done prior.prior.radix) accumulator.1
  have loopLog : (run (ConstructedGoldClassicalRadixEntry.tailProgram radix prior.prior.ntt) world).run.2.Sublist
      (run (ConstructedGoldClassicalRadixEntry.program radix memory) world).run.2 := by
    simp only [ConstructedGoldClassicalRadixEntry.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
      ConstructedGoldClassicalRadixEntry.afterNtt,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
    exact List.sublist_append_right _ _
  have trace := NativeGoldPbsRadixLoop.loop_trace input radix.ntt.single radix.ntt.batch 0 2
    ⟨prior.prior.ntt.parent,prior.prior.ntt.memory,[]⟩ world
  have role := (ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior prior.prior.shape
    prior.prior.ntt prior.prior.radix accumulator.1 r member).1
  obtain ⟨checked,log⟩ := ((trace.receipts prior.prior.radix actual.2).2 r member).resolve_left (by simp)
  exact ⟨checked.2.1,(frames.2 r member).1,role,log.trans (loopLog.trans (radix_observed original memory world))⟩

theorem single {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts)
    (history : List NativeTranscript.Observation) (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist history)
    (opening : NativeGoldRelationOpenings.Receipt M) (opened : opening ∈ r.reached.linear.receipts) :
    SingleOpeningAvailability.Accepted world history (opening.call.context (runtime ctx).tables (runtime ctx).fieldFuel opening.before)
      ctx.single (runtime ctx).workerFuel opening.memory opening.work := by
  let c := r.call.context (runtime ctx) r.before
  let linear := NativeGoldRadixProgram.linearContext c r.reached.assembly r.reached.relations
  obtain ⟨checked,framed,role,logs⟩ := receipt ctx memory world prior reached result computed r member
  have small : c.input.source.parameters.width.val ≤ 4 ∧ c.input.source.parameters.numVariables.val ≤ 21 := by
    change r.call.input.source.parameters = _ at role
    change r.call.input.source.parameters.width.val ≤ 4 ∧ r.call.input.source.parameters.numVariables.val ≤ 21
    rw [role]
    exact ⟨ClassicalGoldParameterBounds.entry_width ctx.bundle 0,ClassicalGoldParameterBounds.entry_arity ctx.bundle 0⟩
  have valid := NativeGoldLinearReceiptFrames.radix c ctx.single ctx.batch r.memory world r.reached r.lookup checked framed small
  have origin := NativeGoldRadixProgram.program_origin c ctx.single ctx.batch r.memory world r.reached r.lookup checked
  have actual := NativeGoldLinearProgram.program_origin linear ctx.single r.memory world r.reached.linearWork (.done r.reached.linear) origin.2.2.2.1
  have trace := NativeGoldRelationOpenings.loop_trace linear.tables r.reached.linearWork.query linear.fieldFuel ctx.single linear.workerFuel 0
    (NativeGoldLinearProgram.items linear) ⟨r.reached.linearWork.compression.parent,r.memory,[]⟩ world
  obtain ⟨accepted,included⟩ := (trace.receipts r.reached.linear actual.2.2.2.2.2 opening opened).resolve_left (by simp)
  have inHistory := ((NativeGoldLinearReceipts.openings_log linear ctx.single r.memory world r.reached.linearWork r.reached.linear origin.2.2.2.1).trans
    (NativeGoldLinearReceipts.radix_log c ctx.single ctx.batch r.memory world r.reached r.lookup checked)).trans (logs.trans observed)
  exact ⟨(valid.2 opening opened).1,opening.completion,opening.after,accepted.1,accepted.2,included.trans inHistory⟩

theorem reduction {A M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (outer : OracleProgram.Program A) (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (dummy : NativeRootMessage.Digest) (r : NativeGoldPbsRadixLoop.Receipt M) (member : r ∈ prior.prior.radix.receipts)
    (failed : ConstructedGoldPbsBlindRadixLookup.Linear ctx world dummy (run outer world).run.2 r) :
    let c := r.call.context (runtime ctx) r.before
    let lin := NativeGoldRadixProgram.linearContext c r.reached.assembly r.reached.relations
    ∃ layout, ∃ common : OriginalGoldLinearValues.Common ctx.bundle .coefficients outer dummy lin ctx.single world r.reached.linearWork r.reached.linear,
      (∃ factor, OriginalGoldLinearCompression.received ctx.bundle .coefficients c r.reached factor ≠
        common.query.query.fold (OriginalGoldLinearCompression.tables ctx.bundle .coefficients c world r.reached layout dummy (run outer world).run.2 factor)) ∨
      Nonempty (OriginalGoldLinearFirstZero.Stop ctx.bundle .coefficients c world r.reached layout outer dummy ctx.single common) := by
  intro c lin
  obtain ⟨layout,violated⟩ := failed
  obtain ⟨checked,framed,_,log⟩ := receipt ctx memory world prior reached _ computed r member
  have roles := (ConstructedGoldClassicalRadixSources.initialized_roles ctx memory world prior reached work progress computed).1 r member
  obtain ⟨_,⟨common⟩⟩ := OriginalGoldLinearValues.radix ctx.bundle .coefficients (Or.inl rfl) outer dummy c ctx.single ctx.batch r.memory world
    r.reached r.lookup checked roles framed (log.trans observed)
  refine ⟨layout,common,?_⟩
  by_cases mismatch : ∃ factor, OriginalGoldLinearCompression.received ctx.bundle .coefficients c r.reached factor ≠ common.query.query.fold
      (OriginalGoldLinearCompression.tables ctx.bundle .coefficients c world r.reached layout dummy (run outer world).run.2 factor)
  · exact Or.inl mismatch
  right
  push Not at mismatch
  have accepted := OriginalGoldLinearCompression.checked ctx.bundle .coefficients c world r.reached ctx.single ctx.batch r.memory r.lookup checked roles
  apply OriginalGoldLinearFirstZero.stopped
  refine ⟨violated,?_⟩
  intro relation inside
  rw [PackedLinear.fold_residual,←funext mismatch]
  exact (PackedLinear.check_iff _ _).mp accepted relation inside

theorem wrong_opening {A M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M) (world : World)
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
    ∃ opening ∈ r.reached.linear.receipts,
      r.reached.assembly.linear.val[factor.val]? = some opening.call.source ∧
      opening.call.query = r.reached.linearWork.query ∧
      SingleOpeningAvailability.Accepted world (run outer world).run.2 (opening.call.context (runtime ctx).tables (runtime ctx).fieldFuel opening.before)
        ctx.single (runtime ctx).workerFuel opening.memory opening.work ∧
      opening.call.value.val.map NativeFieldRepresentation.goldValue ≠ List.ofFn (NativeGoldTailSource.fold 4 r.reached.linearWork.query.models
        (ConstructedGoldPbsBlindRadixRoots.word ctx.bundle dummy world (run outer world).run.2 r factor.val) 0) := by
  let c := r.call.context (runtime ctx) r.before
  let lin := NativeGoldRadixProgram.linearContext c r.reached.assembly r.reached.relations
  have checked := (receipt ctx memory world prior reached _ computed r member).1
  have origin := NativeGoldRadixProgram.program_origin c ctx.single ctx.batch r.memory world r.reached r.lookup checked
  obtain ⟨record⟩ := NativeGoldLinearReceipts.record lin ctx.single r.memory world r.reached.linearWork r.reached.linear origin.2.2.2.1
    ⟨factor.val,layout.linearCount.symm ▸ factor.isLt⟩
  refine ⟨record.receipt,record.member,record.source,record.query,
    single ctx memory world prior reached _ computed r member _ observed record.receipt record.member,?_⟩
  intro correct
  apply mismatch
  have truth := ConstructedGoldPbsLinearClaims.value_fold c.proof.linear factor.val record.receipt.call.value record.value _ correct
  have width : (ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients).width.val = 4 :=
    (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .coefficients).2.1
  funext lane
  rw [ConstructedGoldPbsLinearSplit.fold_candidate width _ common.query common.read,ConstructedGoldPbsBlindRadixTables.natural_linear]
  exact congrFun truth (Fin.cast width lane)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixExecution
