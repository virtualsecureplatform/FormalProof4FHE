module
public import FormalProof4FHE.HasteBoots.WhirTableSlots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSlotScan
open WhirTableSlots (Tables count key Valid reserve exhausted)
open scoped Classical
noncomputable section

variable {n cap : ℕ} (a : Tables n)

def Known (seen : Finset (Fin n)) (i : Fin n) :=
  ∃ j ∈ seen, key a i = key a j

/-- The slot accounting in resolve_lift_groups. A hit uses a previously
allocated vector. A miss does a checked subtraction before insertion. -/
def scan : List (Fin n) → Finset (Fin n) → ℕ → Option (Finset (Fin n) × ℕ)
  | [], seen, left => some (seen,left)
  | i :: xs, seen, left =>
    if Known a seen i then scan xs seen left
    else if count a i ≤ left then scan xs (insert i seen) (left - count a i)
    else none

def spent (seen : Finset (Fin n)) := ∑ i ∈ seen, count a i

/-- Applies also to incomplete or inconsistent metadata whenever the
scan has reached this prefix without rejecting. -/
theorem conserved (xs : List (Fin n)) (seen : Finset (Fin n)) (left : ℕ)
    {out : Finset (Fin n)} {rest : ℕ}
    (ok : scan a xs seen left = some (out,rest)) :
    spent a out + rest = spent a seen + left := by
  induction xs generalizing seen left with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | cons i xs ih =>
    rw [scan] at ok
    split at ok
    · exact ih _ _ ok
    next fresh =>
      split at ok
      next small =>
        have miss : i ∉ seen := fun hi => fresh ⟨i,hi,rfl⟩
        rw [ih _ _ ok,spent,Finset.sum_insert miss,spent]
        omega
      · contradiction

theorem fits (xs : List (Fin n)) {out : Finset (Fin n)} {rest : ℕ}
    (ok : scan a xs ∅ n = some (out,rest)) : spent a out ≤ n := by
  have h := conserved a xs _ _ ok
  simp only [spent,Finset.sum_empty,zero_add] at h
  exact (Nat.le_add_right _ _).trans_eq h

variable (valid : Valid a cap)
include valid

theorem accepted (xs : List (Fin n)) (seen : Finset (Fin n))
    (unique : Set.InjOn (key a) seen) :
    ∃ out, scan a xs seen (n - spent a seen) = some (out,n - spent a out) ∧
      Set.InjOn (key a) out ∧
      ∀ j, Known a seen j ∨ j ∈ xs → Known a out j := by
  induction xs generalizing seen with
  | nil => exact ⟨seen,rfl,unique,fun j h => h.resolve_right (List.not_mem_nil)⟩
  | cons i xs ih =>
    rw [scan]
    split
    next hit =>
      obtain ⟨out,h,u,cover⟩ := ih seen unique
      refine ⟨out,h,u,?_⟩
      rintro j (known|mem)
      · exact cover j (.inl known)
      rcases List.mem_cons.mp mem with rfl|tail
      · exact cover _ (.inl hit)
      · exact cover j (.inr tail)
    next fresh =>
      have newKey : ∀ j ∈ seen, key a i ≠ key a j := fun j hj eq => fresh ⟨j,hj,eq⟩
      have miss : i ∉ seen := fun hi => fresh ⟨i,hi,rfl⟩
      have inj : Set.InjOn (key a) (↑(insert i seen) : Set (Fin n)) := by
        intro x mx y my eq
        rcases Finset.mem_insert.mp mx with rfl|hx <;> rcases Finset.mem_insert.mp my with rfl|hy
        · rfl
        · exact (newKey _ hy eq).elim
        · exact (newKey _ hx eq.symm).elim
        · exact unique hx hy eq
      have eq : n - spent a seen - count a i = n - spent a (insert i seen) := by
        rw [spent,spent,Finset.sum_insert miss]
        omega
      have fitsNow : count a i ≤ n - spent a seen := reserve a valid seen unique i newKey
      rw [ite_eq_left fitsNow,eq]
      obtain ⟨out,h,u,cover⟩ := ih _ inj
      refine ⟨out,h,u,?_⟩
      rintro j (⟨k,hk,e⟩|mem)
      · exact cover j (.inl ⟨k,Finset.mem_insert_of_mem hk,e⟩)
      rcases List.mem_cons.mp mem with rfl|tail
      · exact cover _ (.inl ⟨_,Finset.mem_insert_self ..,rfl⟩)
      · exact cover j (.inr tail)

theorem complete :
    ∃ out, scan a (List.finRange n) ∅ n = some (out,0) := by
  obtain ⟨out,run,unq,cov⟩ := accepted a valid (List.finRange n) ∅ (by simp)
  have eq := exhausted a valid out unq (fun i => cov i (.inr (List.mem_finRange i)))
  exact ⟨out,by simpa [spent,eq] using run⟩

end
end FormalProof4FHE.HasteBoots.WhirSlotScan
