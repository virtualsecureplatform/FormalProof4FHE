module
public import FormalProof4FHE.HasteBoots.WhirHonestWideOpening

@[expose] public section
/-! Replace preparation reads outside the allowed domain by fixed replies on a reference tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLocalScope
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestNonceScope (outsideTrials cleanFor Guarded)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirHonestAdaptivePlan (cost)
open scoped Classical
noncomputable section

def allowed (x : Input) := outsideTrials x ∧ WhirHonestScalarFrame.clear x

variable {X : Type} (ref : World)

def freeze : Program X → Program X
  | .pure a => .pure a
  | .start x tail => .start x (freeze tail)
  | .read x off n next =>
    if allowed x then .read x off n (fun y => freeze (next y))
    else freeze (next (bytes (shared ref) x off n))
  | .hash x next =>
    if allowed x then .hash x (fun y => freeze (next y))
    else freeze (next (sha512 (shared ref) x))

def agrees (p : Program X) (w : World) :=
  ∀ o ∈ path p w, cleanFor allowed o ∨ ObservationReplay.Matches (shared ref) o

def clean (p : Program X) (w : World) := ∀ o ∈ path p w, cleanFor allowed o

theorem guarded (p : Program X) : Guarded (freeze ref p) := by
  induction p with
  | pure a => exact WhirHonestNonceScope.blank _
  | start x tail ih =>
    intro w o mem
    rw [freeze,run,ObservationReplay.run_bind] at mem
    rcases List.mem_append.mp mem with first|rest
    · obtain rfl := List.mem_singleton.mp first
      trivial
    · exact ih w o rest
  | read x off n next ih =>
    rw [freeze]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ w o rest
    · exact ih _
  | hash x next ih =>
    rw [freeze]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ w o rest
    · exact ih _

theorem replay (p : Program X) (w : World) (ok : agrees ref p w) :
    answer (freeze ref p) w = answer p w ∧ cost (freeze ref p) w ≤ cost p w := by
  unfold agrees path at ok
  unfold answer cost
  induction p with
  | pure a => exact ⟨rfl,le_rfl⟩
  | start x tail ih =>
    rw [run,ObservationReplay.run_bind] at ok
    obtain ⟨eq,le⟩ := ih (fun o h => ok o (List.mem_append_right _ h))
    rw [freeze,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact ⟨eq,by simp only [List.length_append]; exact Nat.add_le_add_left le _⟩
  | read x off n next ih =>
    rw [run,ObservationReplay.run_bind] at ok
    obtain ⟨eq,le⟩ := ih (bytes (shared w) x off n) (fun o h => ok o (List.mem_append_right _ h))
    rw [freeze,run,ObservationReplay.run_bind]
    split
    · rw [run,ObservationReplay.run_bind]
      exact ⟨eq,by simp only [List.length_append]; exact Nat.add_le_add_left le _⟩
    · rename_i no
      have h := (ok (.output x off (bytes (shared w) x off n))
        (List.mem_append_left _ (List.mem_singleton_self _))).resolve_left no
      change bytes (shared ref) x off (bytes (shared w) x off n).length = _ at h
      rw [show (bytes (shared w) x off n).length = n by simp [bytes]] at h
      rw [h]
      exact ⟨eq,le.trans ((List.sublist_append_right _ _).length_le)⟩
  | hash x next ih =>
    rw [run,ObservationReplay.run_bind] at ok
    obtain ⟨eq,le⟩ := ih (sha512 (shared w) x) (fun o h => ok o (List.mem_append_right _ h))
    rw [freeze,run,ObservationReplay.run_bind]
    split
    · rw [run,ObservationReplay.run_bind]
      exact ⟨eq,by simp only [List.length_append]; exact Nat.add_le_add_left le _⟩
    · rename_i no
      have h := (ok (.hash x (List.ofFn (sha512 (shared w) x)))
        (List.mem_append_left _ (List.mem_singleton_self _))).resolve_left no
      have same : sha512 (shared ref) x = sha512 (shared w) x := List.ofFn_injective h
      rw [same]
      exact ⟨eq,le.trans ((List.sublist_append_right _ _).length_le)⟩

theorem localReplay (p : Program X) (w : World) (ok : clean p w) :
    answer (freeze ref p) w = answer p w ∧ cost (freeze ref p) w ≤ cost p w :=
  replay ref p w (fun o h => .inl (ok o h))

end
end FormalProof4FHE.HasteBoots.WhirHonestLocalScope
