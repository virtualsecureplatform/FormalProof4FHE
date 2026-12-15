module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRisk

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestStageHistory
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open WhirStageReader (Spec)
open WhirOtp (Memory)
open WhirHonestStageRegistry (Ready)
open MeasureTheory
noncomputable section

variable {M A : Type} (step : M → OracleMachine.Command M A) (start : M)
    (pr : Digest) (fuel limit : ℕ)

def bad : Set World := {u | ∃ tag pre,
    seen step (WhirRowSearch.streamKey pr tag pre) limit start u = true ∧
    WhirGateFailure.Exhausted pr fuel u tag pre}

theorem bound : law (bad step start pr fuel limit) ≤
    (limit : ENNReal) * WhirHonestScalarLoss.loss fuel :=
  WhirHonestScalarSearch.search step start pr fuel limit

variable {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : Memory)
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)

variable {u : World}

/-- Coverage concerns the log even when the program returns none. -/
def Covered :=
  (OracleProgram.run (WhirHonestPackageSampler.generate pr fuel a x) (shared u)).run.2.Sublist
    (history step limit start u).2

theorem ready (positive : 0 < fuel) (outside : u ∉ bad step start pr fuel limit)
    (logged : Covered step start pr fuel limit a x (u := u)) :
    Ready pr fuel a u x := by
  by_contra bad
  let prog := WhirHonestPackageSampler.generate pr fuel a x
  have fail : WhirGroundQueries.answer prog u = none := by
    unfold WhirGroundQueries.answer
    cases h : (OracleProgram.run prog (shared u)).run.1 with
    | none => rfl
    | some msg =>
      exfalso
      apply bad
      apply (WhirHonestPackageSampler.success pr fuel a x).mp
      exact ⟨msg,_,Prod.ext h rfl⟩
  obtain ⟨tag,pre,out,obs⟩ := WhirHonestStageExposure.combined pr fuel u positive a x fail
  obtain ⟨o,mem,h⟩ := List.any_eq_true.mp obs
  exact outside ⟨tag,pre,List.any_eq_true.mpr ⟨o,logged.subset mem,h⟩,out⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageHistory
