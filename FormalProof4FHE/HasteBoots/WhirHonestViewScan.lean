module
public import FormalProof4FHE.HasteBoots.WhirHonestViewOptions
public import FormalProof4FHE.HasteBoots.WhirHonestFeasible

@[expose] public section
/-! A guarded scan computing the exact set of possible selections, stopping when known. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestViewScan
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestLocalScope (allowed)
open WhirHonestNonceScope (Guarded)
open WhirHonestFeasible (sample member)
open WhirHonestViewOptions (options essential enough chunk)
open WhirGroundQueries (answer)
open WhirHonestAdaptivePlan (cost)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X)

def scan : List Input → Set World → Program (Finset X)
  | [],s => .pure (options p (sample s))
  | x :: xs,s =>
    if ∀ w ∈ s, options p w = options p (sample s) then .pure (options p (sample s))
    else .read x 0 (WhirHonestViewOptions.length p) fun y =>
      scan xs {w | w ∈ s ∧ chunk p w x = y}

def view := scan p (essential p).toList Set.univ

private theorem safe (xs : List Input) (s : Set World) (ok : ∀ x ∈ xs, allowed x) :
    Guarded (scan p xs s) := by
  induction xs generalizing s with
  | nil => exact WhirHonestNonceScope.blank _
  | cons x xs ih =>
    rw [scan]
    split
    · exact WhirHonestNonceScope.blank _
    · intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact ok x (List.mem_cons_self ..)
      · exact ih _ (fun y hy => ok y (List.mem_cons_of_mem _ hy)) w o rest

theorem guarded : Guarded (view p) := by
  apply safe
  intro x hx
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1).2

private theorem runScan (xs : List Input) (w : World) (s : Set World) (hw : w ∈ s)
    (det : ∀ v ∈ s, (∀ x ∈ xs, chunk p v x = chunk p w x) → options p v = options p w) :
    answer (scan p xs s) w = options p w ∧ cost (scan p xs s) w ≤ xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨det _ (member s ⟨w,hw⟩) (by simp),le_rfl⟩
  | cons x xs ih =>
    rw [scan]
    split
    · rename_i h
      exact ⟨(h w hw).symm,Nat.zero_le _⟩
    · obtain ⟨eq,le⟩ := ih {v | v ∈ s ∧ chunk p v x = chunk p w x} ⟨hw,rfl⟩ (by
        rintro v ⟨hv,same⟩ rest
        apply det v hv
        intro y hy
        rcases List.mem_cons.mp hy with rfl|inTail
        · exact same
        · exact rest y inTail)
      unfold answer cost
      rw [run,ObservationReplay.run_bind,List.length_append,List.length_cons,Nat.add_comm xs.length]
      exact ⟨eq,Nat.add_le_add_left le 1⟩

theorem exactView (w : World) :
    answer (view p) w = options p w ∧ cost (view p) w ≤ (essential p).card := by
  simpa only [view,Finset.length_toList] using
    runScan p (essential p).toList w Set.univ (Set.mem_univ w)
      (fun v _ h => enough p v w (fun x hx => h x (Finset.mem_toList.mpr hx)))

end
end FormalProof4FHE.HasteBoots.WhirHonestViewScan
