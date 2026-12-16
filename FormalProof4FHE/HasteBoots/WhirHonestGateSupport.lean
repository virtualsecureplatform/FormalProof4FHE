module
public import FormalProof4FHE.HasteBoots.WhirGateFrame

@[expose] public section
/-! Characterize exactly when a gate expression ignores changes below a slot boundary. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateSupport
open WhirOtp (Term Terms Memory eval)
open WhirStageWeights (dense dense_eval Fits)
open WhirGoldFour (K)
noncomputable section

variable (ts : Terms) (start : ℕ)

/-- Only coordinates whose total coefficient is nonzero constrain the prefix. -/
abbrev stable := ∀ e ∈ ts, start ≤ e.1 / 4 ∨ dense ts e.1 = 0

private theorem absent (i : ℕ) (h : ∀ e ∈ ts, e.1 ≠ i) : dense ts i = 0 := by
  unfold dense
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact ite_eq_right (h e he)

theorem unchanged {n : ℕ} (fits : Fits n ts) (ok : stable ts start) (a b : Memory)
    (same : ∀ i, i < n → start ≤ i / 4 → a i = b i) : eval a ts = eval b ts := by
  rw [← dense_eval a fits,← dense_eval b fits]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases low : start ≤ i / 4
  · rw [same i (Finset.mem_range.mp hi) low]
  have zero : dense ts i = 0 := by
    by_cases used : ∃ e ∈ ts, e.1 = i
    · obtain ⟨e,he,rfl⟩ := used
      exact (ok e he).resolve_left low
    · exact absent ts i (fun e he eq => used ⟨e,he,eq⟩)
  rw [zero,smul_zero,smul_zero]

private def bump (a : Memory) (i : ℕ) : Memory :=
  fun j => if j = i then a j + 1 else a j

private theorem difference (a : Memory) (i : ℕ) :
    eval (bump a i) ts = eval a ts + dense ts i := by
  induction ts with
  | nil => simp [eval,dense]
  | cons e ts ih =>
    simp only [eval,dense,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    by_cases eq : e.1 = i <;> simp [bump,eq,add_smul] <;> abel

theorem exactTest {n : ℕ} (fits : Fits n ts) (a : Memory) :
    stable ts start ↔ ∀ b : Memory, (∀ i, i < n → start ≤ i / 4 → a i = b i) →
      eval a ts = eval b ts := by
  refine ⟨fun ok b => unchanged ts start fits ok a b,?_⟩
  intro all e he
  by_cases low : start ≤ e.1 / 4
  · exact .inl low
  right
  have eq := all (bump a e.1) (by
    intro j _ high
    exact (ite_eq_right (show j ≠ e.1 from fun h => low (h ▸ high))).symm)
  rw [difference] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

theorem cancellation (i : ℕ) (z : K) :
    stable [(i,z),(i,-z)] start := by
  simp [stable,dense]

theorem differentLanes (i j : ℕ) (diff : i ≠ j) (low : i / 4 < start) (z : K) (nz : z ≠ 0) :
    ¬ stable [(i,z),(j,-z)] start := by
  intro ok
  have h := (ok (i,z) List.mem_cons_self).resolve_left (Nat.not_le.mpr low)
  simp [dense,diff.symm,nz] at h

end
end FormalProof4FHE.HasteBoots.WhirHonestGateSupport
