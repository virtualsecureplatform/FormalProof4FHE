module
public import FormalProof4FHE.HasteBoots.WhirHonestStageHistory

@[expose] public section
/-! Progress under coverage of the actual execution, including failed prefixes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProgress
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Check Passed next scalar)
open WhirSharedMachine (shared exposed)
open WhirHonestLoop (Run)
open WhirRowSearch (streamKey)
open WhirGateFailure (Exhausted)
noncomputable section

variable {w : World} {log : List Observation} {A B : Type}

def Productive (w : World) (log : List Observation) (p : Check A) :=
  (OracleProgram.run p (shared w)).run.2.Sublist log →
    ∃ x, (OracleProgram.run p (shared w)).run.1 = some x

def Enough (pr : Digest) (fuel : ℕ) (w : World) (log : List Observation) :=
  ∀ tag pre, log.any (exposed (streamKey pr tag pre)) = true → ¬ Exhausted pr fuel w tag pre

theorem ret (x : A) : Productive w log (.pure (some x)) := fun _ => ⟨x,rfl⟩

theorem seq {p : Check A} {f : A → Check B} (first : Productive w log p)
    (rest : ∀ x, Passed w log p x → Productive w log (f x)) :
    Productive w log (next p f) := by
  unfold Productive next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  intro sub
  have left := (List.sublist_append_left _ _).trans sub
  obtain ⟨x,hx⟩ := first left
  rw [hx] at sub ⊢
  exact rest x ⟨hx,left⟩ ((List.sublist_append_right _ _).trans sub)

theorem of_run {p : Check A} (h : ∃ x obs, Run w p x obs) : Productive w log p := by
  obtain ⟨x,obs,ok⟩ := h
  exact fun _ => ⟨x,congrArg Prod.fst ok⟩

theorem run_of {p : Check A} (h : Productive w log p)
    (sub : (OracleProgram.run p (shared w)).run.2.Sublist log) :
    ∃ x obs, Run w p x obs ∧ obs.Sublist log := by
  obtain ⟨x,hx⟩ := h sub
  exact ⟨x,_,Prod.ext hx rfl,sub⟩

variable {pr : Digest} {fuel : ℕ} (positive : 0 < fuel) (ok : Enough pr fuel w log)
include positive ok

theorem request (tag pre : Input) : Productive w log (scalar pr fuel tag pre) := by
  intro sub
  cases eq : (OracleProgram.run (scalar pr fuel tag pre) (shared w)).run.1 with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have fail := (WhirGateFailure.exhausted pr fuel w tag pre).mp eq
    unfold scalar at sub
    rw [OracleProgram.run_bind,ObservationReplay.run_bind] at sub
    obtain ⟨o,mem,h⟩ := List.any_eq_true.mp
      (WhirHonestStageExposure.read pr fuel tag pre (shared w) positive)
    exact (ok tag pre (List.any_eq_true.mpr
      ⟨o,sub.subset (List.mem_append_left _ mem),h⟩) fail).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestProgress
