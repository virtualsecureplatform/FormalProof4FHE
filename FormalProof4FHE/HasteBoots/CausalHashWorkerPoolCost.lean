module
public import FormalProof4FHE.HasteBoots.CausalHashWorkerPool
@[expose] public section

namespace FormalProof4FHE.HasteBoots.CausalHashWorkerPool
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeHashOracleBridge (compile)
open HashWorkerPool (Workers)
open OracleProgram (run)
open OracleSpec OracleComp
noncomputable section

def logCost (weight : Observation → ℕ) (log : List Observation) := (log.map weight).sum

private theorem cost_append (weight : Observation → ℕ) (a b : List Observation) :
    logCost weight (a++b) = logCost weight a + logCost weight b := by simp [logCost]

private def workerCost (weight : Observation → ℕ) (w : World) (worker : OracleComp (Input →ₒ Digest) Bool) :=
  logCost weight (run (compile worker) w).run.2

private theorem tick_cost (weight : Observation → ℕ) (w : World) (worker : OracleComp (Input →ₒ Digest) Bool) :
    let result := (run (tick worker) w).run
    logCost weight result.2 + workerCost weight w result.1 = workerCost weight w worker := by
  cases worker with
  | pure _ => rfl
  | queryBind input next =>
    change logCost weight [_] + _ = logCost weight ([_] ++ _)
    rw [cost_append]
    rfl

private theorem update_cost {count : ℕ} (weight : Observation → ℕ) (w : World)
    (workers : Workers Input Digest count) (i : Fin count) :
    let step := (run (tick (workers i)) w).run
    logCost weight step.2 + (∑ j, workerCost weight w (Function.update workers i step.1 j)) =
      ∑ j, workerCost weight w (workers j) := by
  intro step
  let others := Finset.univ.erase i
  have unchanged : (∑ j ∈ others, workerCost weight w (Function.update workers i step.1 j)) =
      ∑ j ∈ others, workerCost weight w (workers j) := by
    apply Finset.sum_congr rfl
    intro j mem
    rw [Function.update_of_ne (Finset.mem_erase.mp mem).1]
  rw [←Finset.add_sum_erase Finset.univ (fun j => workerCost weight w (Function.update workers i step.1 j)) (Finset.mem_univ i),
    ←Finset.add_sum_erase Finset.univ (fun j => workerCost weight w (workers j)) (Finset.mem_univ i)]
  rw [unchanged,Function.update_self,←Nat.add_assoc,tick_cost]

/-- With an oracle-free scheduler, the combined worker charge is at most the
sum of independent executions in the same world. Includes cancellation,
repeated selection of a finished worker, and exhaustion of scheduler fuel. -/
theorem scheduled_cost_le {Memory : Type} {count : ℕ}
    (choose : Workers Input Digest count → Memory → OracleProgram.Program (Option (Fin count) × Memory))
    (quiet : ∀ workers memory w, (run (choose workers memory) w).run.2 = [])
    (weight : Observation → ℕ) (w : World) (fuel : ℕ) (workers : Workers Input Digest count) (memory : Memory) :
    logCost weight (run (program choose fuel workers memory) w).run.2 ≤
      ∑ i, logCost weight (run (compile (workers i)) w).run.2 := by
  change _ ≤ ∑ i, workerCost weight w (workers i)
  induction fuel generalizing workers memory with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    by_cases complete : HashWorkerPool.allAccepted workers = true
    · simp only [program,complete,ite_true,run,CanonicalTranscriptSampler.run_pure]
      exact Nat.zero_le _
    · simp only [program,complete,Bool.false_eq_true,ite_false,OracleProgram.run_bind,ObservationReplay.run_bind,
        quiet,List.nil_append]
      cases selected : (run (choose workers memory) w).run.1.1 with
      | none => exact Nat.zero_le _
      | some i =>
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind,cost_append]
        exact (Nat.add_le_add_left (ih _ _) _).trans_eq (update_cost weight w workers i)

end
end FormalProof4FHE.HasteBoots.CausalHashWorkerPool
