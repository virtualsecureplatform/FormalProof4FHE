module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchCode

@[expose] public section
/-! Replay the actual restricted branches with a single mixed-radix index. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchReplay
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestNonceScope (Guarded)
open WhirGroundQueries (answer)
open WhirHonestLocalScope (allowed)
open WhirHonestBranchCode (decode width encode)
open WhirHonestAdaptivePlan (cost)
open scoped Classical
noncomputable section

variable {X : Type}

def proxy : Program X → ℕ → Program X
  | .pure a,_ => .pure a
  | .start _ tail,j => proxy tail j
  | .read x off n next,j =>
    if allowed x then .read x off n (fun y => proxy (next y) j)
    else
      let f := fun y : Fin n → Byte => next (List.ofFn y)
      proxy (next (List.ofFn (decode f j))) (j / width f)
  | .hash x next,j =>
    if allowed x then .hash x (fun y => proxy (next y) j)
    else proxy (next (decode next j)) (j / width next)

def branches (w : World) : Program X → ℕ
  | .pure _ => 1
  | .start _ tail => branches w tail
  | .read x off n next =>
    (if allowed x then 1 else width (fun y : Fin n → Byte => next (List.ofFn y))) *
      branches w (next (bytes (shared w) x off n))
  | .hash x next =>
    (if allowed x then 1 else width next) * branches w (next (sha512 (shared w) x))

theorem guarded (p : Program X) (j : ℕ) : Guarded (proxy p j) := by
  induction p generalizing j with
  | pure a => exact WhirHonestNonceScope.blank _
  | start _ _ ih => exact ih j
  | read x off n next ih =>
    rw [proxy]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ j w o rest
    · exact ih _ _
  | hash x next ih =>
    rw [proxy]
    split
    · rename_i h
      intro w o mem
      rw [run,ObservationReplay.run_bind] at mem
      rcases List.mem_append.mp mem with first|rest
      · obtain rfl := List.mem_singleton.mp first
        exact h
      · exact ih _ j w o rest
    · exact ih _ _

def reads (w : World) : Program X → ℕ
  | .pure _ => 0
  | .start _ tail => reads w tail
  | .read x off n next =>
    (if allowed x then 1 else 0) + reads w (next (bytes (shared w) x off n))
  | .hash x next =>
    (if allowed x then 1 else 0) + reads w (next (sha512 (shared w) x))

theorem exactReplay (p : Program X) (w : World) :
    ∃ j < branches w p, answer (proxy p j) w = answer p w ∧ cost (proxy p j) w = reads w p := by
  unfold answer cost
  induction p with
  | pure a => exact ⟨0,Nat.zero_lt_one,rfl,rfl⟩
  | start x tail ih =>
    obtain ⟨i,lt,eq,size⟩ := ih
    refine ⟨i,lt,?_⟩
    rw [proxy,run,ObservationReplay.run_bind]
    exact ⟨eq,size⟩
  | read x off n next ih =>
    let y := block (shared w) x off n
    let f := fun d : Fin n → Byte => next (List.ofFn d)
    obtain ⟨i,lt,eq,size⟩ := ih (List.ofFn y)
    rw [branches,reads]
    by_cases h : allowed x
    · rw [ite_eq_left h,one_mul]
      refine ⟨i,lt,?_⟩
      rw [proxy,ite_eq_left h,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
      exact ⟨eq,by rw [List.length_append,ite_eq_left h]; exact congrArg (1 + ·) size⟩
    · rw [ite_eq_right h]
      obtain ⟨j,hj,same,div⟩ := encode f y i _ lt
      refine ⟨j,hj,?_⟩
      rw [proxy,ite_eq_right h]
      dsimp only
      unfold f at same div
      rw [same,div,run,ObservationReplay.run_bind]
      exact ⟨eq,by rw [ite_eq_right h,zero_add]; exact size⟩
  | hash x next ih =>
    let y := sha512 (shared w) x
    obtain ⟨i,lt,eq,size⟩ := ih y
    rw [branches,reads]
    by_cases h : allowed x
    · rw [ite_eq_left h,one_mul]
      refine ⟨i,lt,?_⟩
      rw [proxy,ite_eq_left h,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
      exact ⟨eq,by rw [List.length_append,ite_eq_left h]; exact congrArg (1 + ·) size⟩
    · rw [ite_eq_right h]
      obtain ⟨j,hj,same,div⟩ := encode next y i _ lt
      refine ⟨j,hj,?_⟩
      rw [proxy,ite_eq_right h]
      rw [same,div,run,ObservationReplay.run_bind]
      exact ⟨eq,by rw [ite_eq_right h,zero_add]; exact size⟩

theorem reads_le (p : Program X) (w : World) : reads w p ≤ cost p w := by
  unfold cost
  induction p with
  | pure a => exact le_rfl
  | start x tail ih =>
    rw [reads,run,ObservationReplay.run_bind,List.length_append]
    exact ih.trans (Nat.le_add_left _ _)
  | read x off n next ih =>
    rw [reads,run,ObservationReplay.run_bind,List.length_append]
    exact Nat.add_le_add (show (if allowed x then 1 else 0) ≤ 1 by split <;> decide) (ih _)
  | hash x next ih =>
    rw [reads,run,ObservationReplay.run_bind,List.length_append]
    exact Nat.add_le_add (show (if allowed x then 1 else 0) ≤ 1 by split <;> decide) (ih _)

theorem replay (p : Program X) (w : World) :
    ∃ j < branches w p, answer (proxy p j) w = answer p w ∧ cost (proxy p j) w ≤ cost p w := by
  obtain ⟨j,lt,eq,size⟩ := exactReplay p w
  exact ⟨j,lt,eq,size.le.trans (reads_le p w)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchReplay
