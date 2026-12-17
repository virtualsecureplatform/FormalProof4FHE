module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEighty

@[expose] public section
/-! Prune only branches that query reserved domains, preserving every other execution exactly. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEightyScope
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestNonceScope (cleanFor Early outsideTrials beforeStage)
open WhirLifetimeSearch (path)
open scoped Classical
noncomputable section

def allowed (x : Input) :=
  (outsideTrials x ∧ WhirHonestScalarFrame.clear x) ∧ beforeStage x

variable {X : Type} (fallback : X)

def prune : Program X → Program X
  | .pure a => .pure a
  | .start x tail => .start x (prune tail)
  | .read x off n next =>
    if allowed x then .read x off n (fun y => prune (next y)) else .pure fallback
  | .hash x next =>
    if allowed x then .hash x (fun y => prune (next y)) else .pure fallback

def clear (p : Program X) (w : World) := ∀ o ∈ path p w, cleanFor allowed o

theorem early (p : Program X) : Early (prune fallback p) := by
  induction p with
  | pure a => exact WhirHonestNonceScope.blank _
  | start x tail ih =>
    intro w o mem
    rw [prune,run,ObservationReplay.run_bind] at mem
    rcases List.mem_append.mp mem with first|rest
    · obtain rfl := List.mem_singleton.mp first
      trivial
    · exact ih w o rest
  | read x off n next ih =>
    rw [prune]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ w o rest
    · exact WhirHonestNonceScope.blank _
  | hash x next ih =>
    rw [prune]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ w o rest
    · exact WhirHonestNonceScope.blank _

theorem replay (p : Program X) (w : World) (ok : clear p w) :
    (run (prune fallback p) (shared w)).run = (run p (shared w)).run := by
  unfold clear path at ok
  induction p with
  | pure a => rfl
  | start x tail ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have h := ih (fun o m => ok o (List.mem_append_right _ m))
    rw [prune,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    simp only [h]
  | read x off n next ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have hx : allowed x := ok (.output x off (bytes (shared w) x off n))
      (List.mem_append_left _ (List.mem_singleton_self _))
    have h := ih (bytes (shared w) x off n) (fun o m => ok o (List.mem_append_right _ m))
    rw [prune,ite_eq_left hx,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact congrArg (fun z => (z.1,[Observation.output x off (bytes (shared w) x off n)] ++ z.2)) h
  | hash x next ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have hx : allowed x := ok (.hash x (List.ofFn (sha512 (shared w) x)))
      (List.mem_append_left _ (List.mem_singleton_self _))
    have h := ih (sha512 (shared w) x) (fun o m => ok o (List.mem_append_right _ m))
    rw [prune,ite_eq_left hx,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact congrArg (fun z => (z.1,[Observation.hash x (List.ofFn (sha512 (shared w) x))] ++ z.2)) h

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEightyScope
