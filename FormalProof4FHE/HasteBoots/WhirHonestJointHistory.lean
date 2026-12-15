module
public import FormalProof4FHE.HasteBoots.WhirHonestProducerCost
public import FormalProof4FHE.HasteBoots.WhirHonestRetryExtension

@[expose] public section
/-! A single analysis execution covers selection, production and sampling.
Its producer tries one reciprocal. Success witnesses every larger limit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointHistory
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open OracleProgramMachine (step)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared history)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
open WhirHonestProducerPair (generate)
open WhirHonestGuardedProducer (checked)
open WhirHonestProducerRisk (pool success)
open WhirHonestProducerCost (budget pair)
open WhirHonestStageRisk (packageCost)
open WhirHonestStageRegistry (Ready)
open WhirHonestSampleCompletion (exceptionSet charge)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestScalarLoss (loss)
open WhirHonestRetryRisk (risk)
open WhirHonestLoop (Run)
noncomputable section

structure Job {pl pk rl rr : ℕ} (l : Spec pl rl) (z : Spec pk rr)
    (s t : Setup) (n m k i : ℕ) where
  memory : Memory
  recipe : Recipe l z s t n m k
  fields : Fields i k
  roots : Fin 4 → Digest
  left : Chain s n m
  right : Chain t n m

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (j : Job l z s t n m k i)

def produce := generate pr fuel 1 j.memory j.recipe j.fields j.roots j.left j.right
def sample := WhirHonestPackageSampler.generate pr fuel j.memory j.recipe

def Complete (w : World) :=
  Ready pr fuel j.memory w j.recipe ∧
    ∃ out obs, ∀ attempts : ℕ, 0 < attempts →
      Run w (checked pr fuel attempts j.memory j.recipe j.fields j.roots j.left j.right) out obs

variable (pick : Program (Job l z s t n m k i)) (cap : ℕ)

def selected (w : World) := (run pick (shared w)).run.1

def program := OracleProgram.bind pick fun job =>
  OracleProgram.bind (produce pr fuel job) fun _ => sample pr fuel job

def limit (fuel cap : ℕ) (s t : Setup) (rl rr : ℕ) :=
  cap + (budget fuel 1 s t + (rl+rr+8)*(fuel+3))

theorem logs (w : World) (le : (run pick (shared w)).run.2.length ≤ cap) :
    let job := selected pick w
    let log := (history step (limit fuel cap s t rl rr) (program pr fuel pick) w).2
    (run (produce pr fuel job) (shared w)).run.2.Sublist log ∧
    (run (sample pr fuel job) (shared w)).run.2.Sublist log := by
  intro job log
  let prog := program pr fuel pick
  let q := limit fuel cap s t rl rr
  have eq : (run prog (shared w)).run.2 = (run pick (shared w)).run.2 ++
      ((run (produce pr fuel job) (shared w)).run.2 ++
       (run (sample pr fuel job) (shared w)).run.2) := by
    unfold prog program
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind]
    rfl
  have cost : (run prog (shared w)).run.2.length ≤ q := by
    rw [eq,List.length_append,List.length_append]
    exact Nat.add_le_add le (Nat.add_le_add
      (pair pr fuel 1 (shared w) job.memory job.recipe job.fields job.roots job.left job.right)
      (packageCost pr fuel (shared w) job.memory job.recipe))
  unfold log history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data prog (shared w) q).1,
    List.take_of_length_le cost,eq]
  exact ⟨(List.sublist_append_left _ _).trans (List.sublist_append_right _ _),
    (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)⟩

theorem bound (positive : 0 < fuel) (cover : Pool)
    (limited : ∀ w, (run pick (shared w)).run.2.length ≤ cap)
    (covered : ∀ w, pool (selected pick w).recipe ⊆ cover) :
    let q := limit fuel cap s t rl rr
    law {w | ¬ Complete pr fuel (selected pick w) w} ≤
      risk q 1 cover.card + (q : ENNReal) * loss fuel := by
  intro q
  let prog := program pr fuel pick
  refine (measure_mono ?_).trans (charge step prog q cover pr 1 fuel)
  intro w fail
  by_contra outside
  apply fail
  let job := selected pick w
  obtain ⟨prod,stage⟩ := logs pr fuel pick cap w (limited w)
  refine ⟨WhirHonestStageHistory.ready step prog pr fuel q job.memory job.recipe positive
    (fun h => outside (.inr h)) stage,?_⟩
  obtain ⟨out,obs,ok,_⟩ := success job.recipe step prog pr q 1 fuel cover job.memory
    job.fields job.roots job.left job.right positive (by decide) outside (covered w) prod
  exact ⟨out,obs,fun attempts tries => WhirHonestRetryExtension.guarded pr fuel
    (show 1 ≤ attempts from tries) job.memory job.recipe job.fields job.roots job.left job.right ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointHistory
