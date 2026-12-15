module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRisk

@[expose] public section
/-! Charge the selector and both stages to the same machine history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirStageReader (Spec)
open WhirOtp (Memory)
open WhirHonestPackageSampler (Recipe generate)
open WhirHonestStageRisk (packageCost)
open WhirHonestStageRegistry (Ready)
open MeasureTheory
noncomputable section

variable {I : Type} (pick : Program I) (pr : Digest) (fuel : ℕ)
    {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : I → Memory)
    (recipes : I → Recipe l z s t n m k)

def selected (u : World) := (run pick (shared u)).run.1

def sample := OracleProgram.bind pick fun d => generate pr fuel (a d) (recipes d)

theorem bound (positive : 0 < fuel) (cap : ℕ)
    (limited : ∀ u, (run pick (shared u)).run.2.length ≤ cap) :
    law {u | ¬ Ready pr fuel (a (selected pick u)) u (recipes (selected pick u))} ≤
      ((cap + (rl+rr+8)*(fuel+3) : ℕ) : ENNReal) * WhirHonestScalarLoss.loss fuel := by
  let prog := sample pick pr fuel a recipes
  let q := cap + (rl+rr+8)*(fuel+3)
  refine (measure_mono ?_).trans
    (WhirHonestScalarSearch.search OracleProgramMachine.step prog pr fuel q)
  intro u bad
  let d := selected pick u
  let part := generate pr fuel (a d) (recipes d)
  have fail : WhirGroundQueries.answer part u = none := by
    unfold WhirGroundQueries.answer
    cases h : (OracleProgram.run part (shared u)).run.1 with
    | none => rfl
    | some msg =>
      exfalso
      apply bad
      apply (WhirHonestPackageSampler.success pr fuel (a d) (recipes d)).mp
      exact ⟨msg,_,Prod.ext h rfl⟩
  obtain ⟨tag,pre,out,obs⟩ := WhirHonestStageExposure.combined pr fuel u positive (a d) (recipes d) fail
  refine ⟨tag,pre,?_,out⟩
  have log : (run prog (shared u)).run.2 = (run pick (shared u)).run.2 ++
      (run part (shared u)).run.2 := by
    unfold prog sample
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
    rfl
  have le : (run prog (shared u)).run.2.length ≤ q := by
    rw [log,List.length_append]
    exact Nat.add_le_add (limited u) (packageCost pr fuel (shared u) (a d) (recipes d))
  unfold seen history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data prog (shared u) q).1,
    List.take_of_length_le le,log,List.any_append,Bool.or_eq_true]
  exact .inr obs

end
end FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk
