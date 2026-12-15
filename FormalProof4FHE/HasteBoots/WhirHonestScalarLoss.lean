module
public import FormalProof4FHE.HasteBoots.WhirGateFailure

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarLoss
open InputIndexedOracle NativeTranscript WhirGoldFour WhirSharedMachine
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open WhirRowSearch (source draw)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped Classical
noncomputable section

def loss (fuel : ℕ) : ENNReal :=
  1 - BudgetedUniformSequence.completion
    (CanonicalCoefficientVector.scalar goldilocksModulus 1) fuel 4

theorem missing (pr : Digest) (fuel : ℕ) (tag pre : Input) (w : World) :
    WhirGateFailure.Exhausted pr fuel w tag pre ↔
      values fuel 1 (source pr tag pre) w = none := by
  rw [← values_shared]
  let tr := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  change (∃ st, (OracleProgram.run (NativeFieldVector.request goldilocksModulus fuel tr
    tag 4) (shared w)).run.1 = .suspended st) ↔ _
  rw [NativeFieldVector.run_request]
  unfold values NativeFieldVectorLaw.values NativeFieldVectorValues.project
  change (∃ st, (NativeFieldVector.finishExecute (shared w)
    (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (source pr tag pre) 4) (shared w)).1).1 = .suspended st) ↔ _
  by_cases h : (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (source pr tag pre) 4) (shared w)).1.remaining = 0 <;>
    simp [NativeFieldVector.finishExecute,h]

theorem posterior {S A : Type} (step : S → OracleMachine.Command S A)
    {past : World → Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (w : World) (pr : Digest) (fuel : ℕ) (tag pre : Input)
    (sel : CausalStreamExposure.firstRead step (past w).run =
      some (WhirRowSearch.streamKey pr tag pre)) :
    (law[|{x | (past x).run = (past w).run}])
      {x | WhirGateFailure.Exhausted pr fuel x tag pre} = loss fuel := by
  let ph := source pr tag pre
  let success := {x | (values fuel 1 ph x).elim False (fun _ => True)}
  have meas : MeasurableSet success := by
    unfold success values
    simp only [NativeFieldVectorLaw.program_values]
    exact OracleExecutionLaw.event_measurable (OracleProgram.run_replay
      (NativeFieldVectorProgram.program goldilocksModulus fuel (1*4) ph))
      (fun r => (r.1.map (CanonicalExtensionSampler.assemble basis (count := 1))).elim
        False (fun _ => True))
  have eq : {x | WhirGateFailure.Exhausted pr fuel x tag pre} = successᶜ := by
    ext x
    change WhirGateFailure.Exhausted pr fuel x tag pre ↔
      ¬ (values fuel 1 ph x).elim False (fun _ => True)
    rw [missing]
    unfold ph
    cases values fuel 1 (source pr tag pre) x <;> simp
  have pos : law {x | (past x).run = (past w).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay w]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := law) pos
  rw [eq,prob_compl_eq_one_sub meas]
  unfold success
  rw [conditional_uniform step replay w ph sel pr]
  simp [loss,prEvent_norm]

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarLoss
