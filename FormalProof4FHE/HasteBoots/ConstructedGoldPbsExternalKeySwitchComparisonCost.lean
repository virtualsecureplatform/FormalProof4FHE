module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonDeferred
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonHelpers
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalComparisonCost
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRadixCost
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCost
open ConstructedGoldPbsExternalKeySwitchRadixPreparation (Sources)
open ConstructedGoldPbsExternalRadixCost (registeredRun deferredParent registered_helper_budget lookup_continuation_budget join)
open ClassicalGoldRoleBundle (Bundle parameters)
open ConstructedGoldPbsExternalOpeningCost (safe_of_subset)
open ConstructedGoldPbsExternalRetryRisk (Slow)
open ConstructedGoldPbsExternalVerifier (observationWork)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- The complete final comparison executes the registered protocol, all scheduled
helper openings, source claims and the distinct registry batches in order. -/
theorem lookup_cost {M : Type} (ctx : NativeGoldRadixProgram.Context) (bundle : Bundle)
    (roles : Sources bundle ctx.input) (one : ctx.input.config.repetitions.val = 1)
    (single : NativeGoldPcsProgram.Scheduler M) (batch : NativeGoldBatchPcsProgram.Scheduler M) (mem : M) (w : World)
    (reached : NativeGoldRadixProgram.Reached M) (out : NativeGoldLookupVerification.Outcome M)
    (ran : (run (NativeGoldRadixProgram.program ctx single batch mem) w).run.1 = .lookup reached out)
    (qs : (parameters bundle .finalInput).queries.val = 544) (qh : (parameters bundle .finalHelper).queries.val = 544)
    (quietSingle : ∀ p ws m v, (run (single p ws m) v).run.2 = [])
    (quietBatch : ∀ p ws m v, (run (batch p ws m) v).run.2 = []) :
    let l := NativeGoldRadixProgram.lookupContext ctx reached
    let core := (registeredRun l w).2
    let h := (l.proof.helperOpenings.val.flatMap NativeGoldPcsOpening.codec.encode).length
    let s := (l.proof.sourceOpening.val.flatMap NativeGoldBatchOpening.codec.encode).length
    let limit := l.parent.input.length+h+s+1888647
    let total := (run (NativeGoldLookupVerification.program l single batch reached.linear.memory) w).run
    (∀ p progress r, out.phase = .batches p progress r → (deferredParent r).input.length ≤ limit) ∧
      (¬Slow total.2 w → total.2.length ≤ core.length+5*(h+s)+587 ∧
        observationWork total.2 ≤ observationWork core+393760*(limit+25291)+5*(h+s)+13851) := by
  intro l core h s limit total
  have origin := NativeGoldRadixProgram.program_origin _ _ _ _ _ _ _ ran
  have full : total.1 = out := origin.2.2.2.2.2
  let helpers := (run (NativeRegisteredLookup.helpers l single reached.linear.memory) w).run
  let tail := (run (NativeGoldLookupVerification.continuation l batch helpers.1) w).run
  have splitLog : total.2 = helpers.2++tail.2 := by simp only [total,NativeGoldLookupVerification.program,OracleProgram.run_bind,ObservationReplay.run_bind]; rfl
  have tailOut : tail.1 = out := by
    simpa only [total,NativeGoldLookupVerification.program,OracleProgram.run_bind,ObservationReplay.run_bind,tail,helpers] using full
  let hl := l.parent.input.length+h+195673
  have hp := registered_helper_budget l single reached.linear.memory w hl (5*h+182) (127972*hl+5*h)
    (fun body plan closed handed => (ConstructedGoldPbsExternalKeySwitchComparisonHelpers.helper_loop_cost
      ctx bundle roles one single batch mem w reached out ran quietSingle qh l.lookupFuel l.equalityFuel l.scalarFuel
        body plan closed handed).2)
  change (∀ p, NativeGoldLookupVerification.prepare helpers.1 = some p → p.helpers.lastAccepted.input.length ≤ hl) ∧
    (¬Slow helpers.2 w → helpers.2.length ≤ core.length+(5*h+182) ∧ observationWork helpers.2 ≤ observationWork core+(127972*hl+5*h)) at hp
  have batches (p progress r) (phase : out.phase = .batches p progress r) :
      (deferredParent r).input.length ≤ limit ∧
      let log := (run (NativeDeferredBatchVerification.program (NativeGoldLookupVerification.batchContext l progress)
        batch p.helpers.memory) w).run.2
      ¬Slow log w → log.length ≤ 5*s+378 ∧ observationWork log ≤ 265788*(limit+25291)+5*s := by
    have pipe := NativeGoldLookupVerification.program_batches_origin l single batch reached.linear.memory w p progress r
      ((congrArg NativeGoldLookupVerification.Outcome.phase full).trans phase)
    have parent := hp.1 p pipe.1
    have cost := ConstructedGoldPbsExternalKeySwitchComparisonDeferred.deferred_cost ctx bundle roles single batch mem w reached out ran qs quietBatch p progress r phase
    let cap := p.helpers.lastAccepted.input.length+s+1692974
    have le : cap ≤ limit := by dsimp only [cap,limit,hl] at *; omega
    change (deferredParent r).input.length ≤ cap ∧ _ at cost
    refine ⟨cost.1.trans le,?_⟩
    intro log safe
    obtain ⟨n,v⟩ := cost.2 safe
    exact ⟨n,v.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 265788 (Nat.add_le_add_right le 25291)) _)⟩
  refine ⟨fun p progress r phase => (batches p progress r phase).1,?_⟩
  rw [splitLog]
  intro safe
  have left := hp.2 (safe_of_subset safe (List.subset_append_left ..))
  have tailSafe := safe_of_subset safe (List.subset_append_right ..)
  have suffix : tail.2.length ≤ 5*s+405 ∧ observationWork tail.2 ≤ 265788*(limit+25291)+5*s+13851 := by
    have cost := lookup_continuation_budget l batch helpers.1 w 27 13851 (5*s+378) (265788*(limit+25291)+5*s)
      (ConstructedGoldPbsExternalKeySwitchComparisonDeferred.source_cost ctx bundle roles single batch mem w reached out ran)
      (fun p progress r phase => (batches p progress r (tailOut ▸ phase)).2) tailSafe
    change tail.2.length ≤ _ ∧ observationWork tail.2 ≤ _ at cost
    exact ⟨by omega,by omega⟩
  have hlLe : hl ≤ limit+25291 := by dsimp only [hl,limit]; omega
  have mul := Nat.mul_le_mul_left 127972 hlLe
  rw [List.length_append,join]
  exact ⟨by omega,by omega⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalKeySwitchComparisonCost
