module
public import FormalProof4FHE.HasteBoots.WhirHonestDrawHeader
public import FormalProof4FHE.HasteBoots.WhirRoundTail

@[expose] public section
/-! Compose successful checks under coverage by a common observation
log. The output property may depend on the actual shared world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCovered
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program run)
open WhirSharedMachine (shared exposed)
open WhirGroundQueries (answer)
open WhirProofRounds (request)
open WhirForkExecution (Check next scalar)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable (w : World) (log : List Observation) {A B : Type}

def Returns (p : Check A) (P : A → Prop) :=
  (run p (shared w)).run.2.Sublist log → ∃ x, answer p w = some x ∧ P x

theorem done {P : A → Prop} (a : A) (h : P a) :
    Returns w log (.pure (some a)) P := fun _ => ⟨a,rfl,h⟩

theorem read (p : Program A) :
    Returns w log (request p) (fun x => answer p w = x) :=
  fun _ => ⟨_,WhirHonestDraw.read w p,rfl⟩

theorem seq {p : Check A} {f : A → Check B} {P : A → Prop} {Q : B → Prop}
    (left : Returns w log p P)
    (right : ∀ x, P x → Returns w log (f x) Q) : Returns w log (next p f) Q := by
  intro sub
  unfold next at sub
  rw [OracleProgram.run_bind,ObservationReplay.run_bind] at sub
  obtain ⟨x,h,hx⟩ := left ((List.sublist_append_left _ _).trans sub)
  unfold answer at h
  rw [h] at sub
  obtain ⟨y,g,hy⟩ := right x hx ((List.sublist_append_right _ _).trans sub)
  refine ⟨y,?_,hy⟩
  rw [WhirHonestDraw.bind]
  unfold answer
  rw [h]
  exact g

def Enough (pr : Digest) (fuel : ℕ) :=
  ∀ tag pre, log.any (exposed (WhirRowSearch.streamKey pr tag pre)) = true →
    ¬ WhirGateFailure.Exhausted pr fuel w tag pre

theorem draw (pr : Digest) (fuel : ℕ) (pos : 0 < fuel) (ok : Enough w log pr fuel)
    (tag pre : Input) : Returns w log (scalar pr fuel tag pre)
      (fun x => answer (scalar pr fuel tag pre) w = some x) := by
  intro sub
  suffices answer (scalar pr fuel tag pre) w ≠ none by
    obtain ⟨x,h⟩ := Option.ne_none_iff_exists'.mp this
    exact ⟨x,h,h⟩
  intro bad
  apply ok tag pre _ ((WhirGateFailure.exhausted pr fuel w tag pre).mp bad)
  unfold scalar at sub
  rw [OracleProgram.run_bind,ObservationReplay.run_bind] at sub
  obtain ⟨o,mem,h⟩ := List.any_eq_true.mp
    (WhirHonestStageExposure.read pr fuel tag pre (shared w) pos)
  exact List.any_eq_true.mpr ⟨o,sub.subset (List.mem_append_left _ mem),h⟩

theorem requestCost {p : Program A} {n : ℕ} (h : Entries p w n) :
    Entries (request p) w n :=
  Entries.bind p _ w n 0 h (Entries.pure _ _ _)

end
end FormalProof4FHE.HasteBoots.WhirHonestCovered
