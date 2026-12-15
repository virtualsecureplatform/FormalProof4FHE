module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawSearch

@[expose] public section
/-! Propagate sublog coverage through the actual gate sampler,
including the guard on rho and both adaptive series of draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateHistory
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirForkExecution (Check next scalar Passed sampled)
open WhirGroundQueries (answer)
open WhirHonestDrawSearch (Safe)
open WhirHonestLoop (Frames draw)
open WhirGoldFour (K)
open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirGateReplay (rhoTag)
noncomputable section

variable (w : World) (log : List Observation) {A B : Type}

def Succeeds (p : Check A) :=
  (OracleProgram.run p (shared w)).run.2.Sublist log → answer p w ≠ none

theorem pure_ok (x : A) : Succeeds w log (.pure (some x)) := fun _ h => by cases h

theorem seq {p : Check A} {f : A → Check B} (left : Succeeds w log p)
    (right : ∀ x, Passed w log p x → Succeeds w log (f x)) : Succeeds w log (next p f) := by
  unfold Succeeds answer next
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  intro sub
  have past := (List.sublist_append_left _ _).trans sub
  obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp (left past)
  unfold answer at h
  rw [h] at sub ⊢
  exact right x ⟨h,past⟩ ((List.sublist_append_right _ _).trans sub)

variable (pr : Digest) (fuel : ℕ) (pos : 0 < fuel) (ok : Safe pr fuel w log)
include pos ok

theorem scalar_ok (tag pre : Input) : Succeeds w log (scalar pr fuel tag pre) := by
  intro sub bad
  apply ok.enough tag pre _ ((WhirGateFailure.exhausted pr fuel w tag pre).mp bad)
  unfold scalar at sub
  rw [OracleProgram.run_bind,ObservationReplay.run_bind] at sub
  obtain ⟨o,mem,h⟩ := List.any_eq_true.mp
    (WhirHonestStageExposure.read pr fuel tag pre (shared w) pos)
  exact List.any_eq_true.mpr ⟨o,sub.subset (List.mem_append_left _ mem),h⟩

theorem series (tag : Input) (n : ℕ) (f : Frames n) (pre : Input) :
    Succeeds w log (draw pr fuel tag n f pre) := by
  induction n generalizing pre with
  | zero => exact pure_ok _ _ _
  | succ n ih =>
    rw [draw]
    exact seq w log (scalar_ok w log pr fuel pos ok _ _) fun x _ =>
      seq w log (ih _ x.1) fun _ _ => pure_ok _ _ _

theorem gate {n m k : ℕ} (c : Circuit n m k) (a : Memory) (lin : K) (pre : Input) :
    Succeeds w log (WhirHonestGate.generate pr fuel c a lin pre) := by
  unfold WhirHonestGate.generate
  apply seq w log (series w log pr fuel pos ok _ _ _ _)
  intro r _
  apply seq w log (scalar_ok w log pr fuel pos ok rhoTag _)
  intro rho hit
  have nz : rho.2 ≠ 0 := by
    intro eq
    have done := sampled pr fuel hit
    rw [eq] at done
    exact ok.nonzero _ _ done
  rw [WhirForkExecution.guard,ite_eq_left nz]
  exact seq w log (series w log pr fuel pos ok _ _ _ _) fun _ _ => pure_ok _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestGateHistory
