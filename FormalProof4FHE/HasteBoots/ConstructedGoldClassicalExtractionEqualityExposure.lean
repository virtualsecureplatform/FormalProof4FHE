module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionHistory
@[expose] public section

/-! The actual completed PBS extraction supplies its original 32 canonical
equality coefficients and four ordered eight-coordinate base-field points.
Their first positive stream read is recovered from the complete mixed history,
including prequeries. No fresh-stream or sampled-word certificate is an input.
Fixing the source at that possibly earlier read remains a separate obligation. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEqualityExposure
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program)
open ConstructedGoldClassicalExtractionObligations (nativeContext initialized_native)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work shape)
open NativeGoldRelationOpenings (Progress)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeGoldSingleFirstMeaning (equalityPoints)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem zero_observed {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let native := nativeContext ctx prior reached
    (execute (shape native) native.input.proof.extraction.zero native.zeroFuel
      (initial native.parent (shape native) native.input.proof.extraction.zero) world).2.Sublist (run (program ctx memory) world).run.2 := by
  let native := nativeContext ctx prior reached
  have origin := NativeGoldKeySwitchExtraction.program_origin native ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) (initialized_native ctx memory world prior reached work progress computed)
  have within : (execute (shape native) native.input.proof.extraction.zero native.zeroFuel
      (initial native.parent (shape native) native.input.proof.extraction.zero) world).2.Sublist
      (run (NativeGoldKeySwitchExtraction.program native ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory) world).run.2 := by
    simp only [NativeGoldKeySwitchExtraction.program,origin.tables,OracleProgram.run_bind,ObservationReplay.run_bind,
      NativeGoldSingleZeroVerifier.run_steps]
    exact List.sublist_append_left _ _
  exact within.trans (ConstructedGoldClassicalExtractionHistory.extraction_observed ctx memory world prior reached work progress computed)

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    let native := nativeContext ctx prior reached
    (shape native).width.val = 4 ∧ (shape native).numVariables.val = 9 ∧
      ∃ draw points, ∃ facts : NativeGoldSingleEqualityData.Facts world native.parent (shape native) work.machine.inner draw points,
        draw.request.count.val = 32 ∧ ∃ budget,
          NativeGoldEqualityVectorLaw.values (shape native).width.val ((shape native).numVariables.val-1) budget (fieldPhase draw.request) world =
            some (equalityPoints (shape native) points facts.count facts.widths) ∧
          Nonempty (ProgramFirstStreamRead.First (program ctx memory) world (fieldPhase draw.request).pending.input) ∧
          ∀ admitted source received
            (count : received.length = (shape native).width.val)
            (widths : ∀ point ∈ received, point.length = (shape native).numVariables.val-1),
            work.machine.inner.state.equalities = [received] →
            NativeGoldSingleZeroRecovery.EqualityMiss (shape native) admitted received count widths source →
            ∃ budget, (NativeGoldEqualityVectorLaw.values (shape native).width.val ((shape native).numVariables.val-1) budget
              (fieldPhase draw.request) world).elim False (NativeGoldEqualityVectorLaw.Miss (NativeGoldSingleEqualityValues.slices (shape native) admitted source)) := by
  let native := nativeContext ctx prior reached
  have origin := NativeGoldKeySwitchExtraction.program_origin native ctx.monomial.accumulator.radix.ntt.single
    reached.completed.batches.memory world work (.done progress) (initialized_native ctx memory world prior reached work progress computed)
  have finished : (execute (shape native) native.input.proof.extraction.zero native.zeroFuel
      (initial native.parent (shape native) native.input.proof.extraction.zero) world).1.inner.control = .finished [work.claim] := by
    rw [←origin.machine]
    exact origin.finished
  obtain ⟨draw,points,facts,source,budget,sampled⟩ := NativeGoldSingleEqualityValues.initialized native.parent (shape native)
    native.input.proof.extraction.zero native.zeroFuel world [work.claim] finished
  rw [←origin.machine] at facts
  have geometry := ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients
  have width : (shape native).width.val = 4 := geometry.2.1
  have arity : (shape native).numVariables.val = 9 := geometry.1
  have count : draw.request.count.val = 32 := facts.header.2.2.2.trans (by rw [width,arity])
  have observed := NativeFieldCollectorLogs.mono source (zero_observed ctx memory world prior reached work progress computed)
  have first := NativeFieldCollectorLogs.first (program ctx memory) observed facts.completed.2.1 (by omega) (by decide +kernel)
  refine ⟨width,arity,draw,points,facts,count,budget,sampled,first,?_⟩
  intro admitted candidate received count widths stored miss
  have samePoints : received = points := (List.cons.inj (stored.symm.trans facts.stored)).1
  subst received
  refine ⟨budget,?_⟩
  rw [sampled]
  exact NativeGoldSingleEqualityValues.miss_event (shape native) admitted points facts.count facts.widths candidate miss

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEqualityExposure
