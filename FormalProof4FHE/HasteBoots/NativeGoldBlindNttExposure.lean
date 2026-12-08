module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttHistory
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldBlindNttExposure
open ConstructedGoldPbsBlindSplit (table contextDigest)
open NativeGoldNttLinkEvents (transform sourceRows)
open NativeGoldNttRelationWire (log rowVariables)
open NativeGoldNttRelationProgram (Context)
open OracleProgram (Program run)
noncomputable section

def read (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) : NativeGoldNttRowKernel.Reader :=
  fun _ key past width => NativeGoldRelationCandidates.reading (ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (GoldCommonSourceTable.rectangular (ClassicalGoldRoleBundle.parameters bundle .coefficients)
      (ConstructedGoldPbsBlindSplit.origin bundle).primitive (ConstructedGoldPbsBlindSplit.origin bundle).capacity
      dummy key.1 key.2 past ConstructedGoldPbsBlindSplit.radius) width

theorem expose {M A : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (outer : Program A) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M) (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (computed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2.Sublist (run outer world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (n : ctx.shape.polynomialSize.val = 1024)
    (width : ctx.shape.width.val = 4) (rv : rowVariables ctx.shape = 11)
    (coRole : ctx.coefficients.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (evRole : ctx.evaluations.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.tables) (2^(10+1))) :
    let history := (run outer world).run.2
    let co := table bundle dummy history (contextDigest bundle world,ctx.coefficients.root) 4
    let ev := table bundle dummy history (contextDigest bundle world,ctx.evaluations.root) 4
    ¬NTTRowCheck.Relation (transform 10 (ConstructedGoldPbsIncrementSplit.nttRoot ctx.tables)) (sourceRows 10 11 co) (sourceRows 10 11 ev) →
      NativeGoldBlindNttMiss.OpeningError ctx progress bundle dummy world history ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read bundle dummy) 10 11 4) outer world ∨
      (∃ pos, NativeGoldNttCompressionKernel.Hazard outer (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  intro history co ev wrong
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world work.bound facts.binding
  have coKey := bound.2.2.2.1
  have evKey := bound.2.2.2.2.1
  rw [coRole] at coKey
  rw [evRole] at evKey
  have fixed := congrArg Prod.fst (NativeGoldPbsParameters.context_exact (ClassicalGoldRoleBundle.parameters bundle .coefficients) world)
  have kc : work.bound.contexts.1 = contextDigest bundle world := Option.some.inj (coKey.symm.trans fixed)
  have ke : work.bound.contexts.2 = contextDigest bundle world := Option.some.inj (evKey.symm.trans fixed)
  have L : log ctx.shape.polynomialSize.val = 10 := by rw [n]; decide
  have loaded := bound.2.2.1
  rw [L] at loaded
  have psi : ConstructedGoldPbsIncrementSplit.nttRoot ctx.tables = NativeGoldSolinas.value work.bound.root := by
    rw [ConstructedGoldPbsIncrementSplit.nttRoot,loaded]; rfl
  have prim : IsPrimitiveRoot (NativeGoldSolinas.value work.bound.root) (2^(log ctx.shape.polynomialSize.val+1)) := by
    rw [L,←psi]; exact primitive
  have actual := NativeGoldBlindNttMiss.link_cases ctx choose memory world work progress facts bundle dummy history width coRole evRole prim
  rcases actual (by rw [L,rv,width,←psi]; exact wrong) with opening | compressed | row
  · exact Or.inl opening
  · right; right
    apply NativeGoldNttCompressionExposure.compression_event_production dummy outer ctx choose memory world work progress
      computed observed framed width n (read bundle dummy)
    rw [kc,ke]
    exact compressed
  · right; left
    have event := NativeGoldNttRowExposure.row_event dummy outer ctx choose memory world work progress computed observed framed
      (by omega) (read bundle dummy) work.bound.root bound.2.2.1 (by rw [kc,ke]; exact row)
    rw [L,rv,width] at event
    exact event

theorem standard_event {M A : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (outer : Program A)
    (sub : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M) (reached : NativeGoldKeySwitchProgram.Reached M)
    (work : NativeGoldKeySwitchExtraction.Work) (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (2^(10+1))) :
    let history := (run outer world).run.2
    let psi := ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables
    let data := ConstructedGoldPbsBlindSplit.tables dummy world history ctx
    ConstructedGoldPbsBlindSplit.WrongDigitTransform psi data ∨ ConstructedGoldPbsBlindSplit.WrongResultTransform psi data →
      (∃ r ∈ prior.prior.ntt.receipts,
        let native := r.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel ctx.runtime.workerFuel r.before
        prior.prior.shape.polynomialSize.val = 1024 ∧ prior.prior.shape.width.val = 4 ∧
        r.call.coefficients.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
        r.call.evaluations.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
        NativeGoldBlindNttMiss.OpeningError native r.completion ctx.bundle dummy world history) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read ctx.bundle dummy) 10 11 4) outer world ∨
      (∃ pos, NativeGoldNttCompressionKernel.Hazard outer (read ctx.bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  intro history psi data wrong
  obtain ⟨r,member,n,width,rv,coRole,evRole,_,unrelated⟩ := ConstructedGoldPbsBlindNttRows.digit_result
    ctx memory world prior reached work progress computed dummy history psi wrong
  obtain ⟨frame,checked,log⟩ := ConstructedGoldPbsBlindNttHistory.receipt ctx memory world prior reached _ computed r member
  let native := r.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel ctx.runtime.workerFuel r.before
  rcases expose native ctx.batch r.memory outer world r.work r.completion ctx.bundle dummy checked (log.trans sub)
      frame n width rv coRole evRole primitive unrelated with opening | event
  · exact Or.inl ⟨r,member,n,width,coRole,evRole,opening⟩
  · exact Or.inr event

end
end FormalProof4FHE.HasteBoots.NativeGoldBlindNttExposure
