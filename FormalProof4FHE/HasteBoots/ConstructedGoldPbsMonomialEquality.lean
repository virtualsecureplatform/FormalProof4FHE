module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialCandidateSource
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialEquality
open ConstructedGoldPbsMonomialPublicSource (shape factors)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleZeroVerifier (execute initial)
open OracleProgram (run)
noncomputable section

theorem execution {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (result : NativeGoldKeySwitchProgram.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior result) :
    let c := prior.context
    let w := prior.work
    let packet := execute shape c.proof.product c.zeroFuel (initial w.ntt.parent shape c.proof.product) world
    NativeGoldMonomialWire.productShape c.evaluations = shape ∧ w.machine = packet.1 ∧
      packet.1.inner.control = .finished [w.claim] ∧ packet.2.Sublist (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2 := by
  intro c w packet
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior c _ key.1
  have allocation := ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ mono.2.1
  have actual := NativeGoldMonomialProgram.program_origin c ctx.batch ctx.single prior.prior.progress.memory world w _ mono.2.2
  have geom := ClassicalGoldRoleBundle.stage_geometry ctx.bundle .monomial
  have geometry := ConstructedGoldPbsMonomialPublicSource.shape_eq c.evaluations
    (by rw [allocation.2.2.2.1]; exact geom.1) (by rw [allocation.2.2.2.1]; exact geom.2.1)
  have same := actual.machine
  rw [geometry] at same
  refine ⟨geometry,same,same ▸ actual.finished,?_⟩
  have sub : packet.2.Sublist (run (NativeGoldMonomialProgram.program c ctx.batch ctx.single prior.prior.progress.memory) world).run.2 := by
    simp only [NativeGoldMonomialProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.prepared,
      NativeGoldMonomialProgram.afterPreparation,actual.ntt,NativeGoldMonomialProgram.afterNTT,geometry,NativeGoldSingleZeroVerifier.run_steps]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  apply sub.trans
  change List.Sublist _ (run (ConstructedGoldClassicalKeySwitchEntry.program orig memory) world).run.2
  unfold ConstructedGoldClassicalKeySwitchEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
  apply List.Sublist.trans _ (List.sublist_append_left _ _)
  unfold ConstructedGoldClassicalMonomialEntry.program
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,mono.1,ConstructedGoldClassicalMonomialEntry.Prefix.outcome,
    ConstructedGoldClassicalMonomialEntry.afterAccumulator,mono.2.1,OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.sublist_append_right _ _

theorem event {A : Type} {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : NativeRootMessage.Digest) (outer : OracleProgram.Program A)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (bounded : ∀ r ∈ prior.context.plan.rotations, r.val < 2048) :
    let source := factors (ConstructedGoldPbsBlindSplit.tables dummy world (run outer world).run.2 ctx)
      (NativeGoldMonomialPublicFold.word prior.context.plan bounded (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables))
    ∀ admitted received count widths, prior.work.machine.inner.state.equalities = [received] →
      NativeGoldSingleZeroRecovery.EqualityMiss shape admitted received count widths source →
      FirstReadMissKernel.Event (NativeGoldRelationCandidates.family (NativeGoldMonomialCandidates.candidates ctx.bundle dummy) 4 18) outer world := by
  intro source admitted received count widths stored miss
  obtain ⟨geometry,same,complete,logsAt⟩ := execution ctx memory world prior _ computed
  obtain ⟨draw,points,facts,logs,budget,sampled⟩ := NativeGoldSingleEqualityValues.initialized _ _ _ _ _ _ complete
  have size : draw.request.count.val = 72 := facts.header.2.2.2.trans rfl
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono logs (logsAt.trans observed))
    facts.completed.2.1 (by omega) (by decide +kernel)
  have fits := NativeGoldSingleEqualitySources.product_shape_fits prior.context.evaluations
  rw [geometry] at fits
  have ext := NativeGoldSingleEqualitySources.request_extends _ _ _ facts.header fits
  have listed := ConstructedGoldPbsMonomialCandidateSource.canonical_member ctx memory world prior reached result computed dummy outer _ ext first bounded
  apply NativeGoldRelationCandidates.equality_event _ 4 18 outer world _ first shape source listed admitted rfl rfl
  apply FirstReadMissKernel.missed_of_phase _ (fieldPhase draw.request) world rfl
  rw [same] at stored
  have equal := (List.cons.inj (stored.symm.trans facts.stored)).1
  subst received
  refine ⟨budget,?_⟩
  rw [sampled]
  exact NativeGoldSingleEqualityValues.miss_event shape admitted points facts.count facts.widths source miss

open MeasureTheory

theorem lifetime_bound (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (coins : Measure PrivateCoinReplay.Tape) (code : List PrivateCoinByteMachine.Instruction)
    (publicData : InputIndexedOracle.Input) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) :
    (coins.prod InputIndexedOracle.law) {e | ∃ fuel, FirstReadMissKernel.Joint
      (NativeGoldRelationCandidates.family (NativeGoldMonomialCandidates.candidates bundle dummy) 4 18) code publicData privateData fuel e} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData * (1/(2 : ENNReal)^236) :=
  (FirstReadMissKernel.lifetime_bound _ (NativeGoldRelationCandidates.family_size _
    (NativeGoldMonomialCandidates.size bundle dummy) 4 18) coins code publicData privateData dummy).trans
    (mul_le_mul' le_rfl ConstructedGoldPbsHadamardEquality.rate)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialEquality
