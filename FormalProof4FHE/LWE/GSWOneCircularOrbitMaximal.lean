import FormalProof4FHE.LWE.GSWOneCircularOrbitFamily

/-! # Exact characterization of all observations invariant under the hidden shifts -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Orbit
open GSWSampling Restriction

variable {q n d l : ℕ} [NeZero q]

def two (u : Triangle.Index d) (i : Fin d) : Bool :=
  decide (i = (Half.pair u).1 ∨ i = (Half.pair u).2)

omit [NeZero q] in
theorem unit_signal (u v : Triangle.Index d) :
    Triangle.signal (q := q) 0 (two u) v = if v = u then -1 else 0 := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers v
  rw [Triangle.signal_rank]
  by_cases h : Triangle.rank x y hxy = Triangle.rank i j hij
  · obtain ⟨rfl,rfl⟩ := Triangle.unique hxy hij h
    simp [GSWSelfKey.binaryEmbed, two, Half.pair_rank]
  rw [ite_eq_right h]
  have hn : ¬((x = i ∨ x = j) ∧ (y = i ∨ y = j)) := by
    rintro ⟨hx,hy⟩
    have hx' : x = i := by omega
    have hy' : y = j := by omega
    subst x y
    exact h rfl
  by_cases hx : x = i ∨ x = j
  · have hy : ¬(y = i ∨ y = j) := fun ha ↦ hn ⟨hx,ha⟩
    simp [GSWSelfKey.binaryEmbed, two, Half.pair_rank, hy]
  simp [GSWSelfKey.binaryEmbed, two, Half.pair_rank, hx]

theorem generated (z : Pivots q d) :
    ∑ u : Triangle.Index d, (-z u).val • (Triangle.signal 0 (two u) : Pivots q d) = z := by
  funext v
  rw [Finset.sum_apply, Finset.sum_eq_single v]
  · change (-z v).val • Triangle.signal (q := q) 0 (two v) v = z v
    rw [unit_signal, ite_eq_left rfl, nsmul_eq_mul, ZMod.natCast_zmod_val]
    ring
  · intro u _ hu
    change (-z u).val • Triangle.signal (q := q) 0 (two u) v = 0
    rw [unit_signal, ite_eq_right (Ne.symm hu), smul_zero]
  · simp

variable (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (hg : 0 < g.levels)


theorem spread_zero : spread e g p 0 = 0 := by
  have h := spread_add e g p 0 0
  rw [add_zero] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

variable {α : Type} (f : Sketch.Vec q (errorCount g n p) → α)

def ShiftStable := ∀ (s : Fin d → Bool) (b : Sketch.Vec q (errorCount g n p)), f (b + internal e g p s) = f b

theorem all_shifts (hf : ShiftStable e g p f) (z : Pivots q d) (b : Sketch.Vec q (errorCount g n p)) :
    f (b + spread e g p z) = f b := by
  let P := fun w : Pivots q d ↦ ∀ x : Sketch.Vec q (errorCount g n p), f (x + spread e g p w) = f x
  have hz : P 0 := by intro x; rw [spread_zero, add_zero]
  have ha (u v : Pivots q d) (hu : P u) (hv : P v) : P (u+v) := by
    intro x
    rw [spread_add, ← add_assoc, hv, hu]
  have hs (u : Triangle.Index d) (k : ℕ) : P (k • Triangle.signal 0 (two u)) := by
    induction k with
    | zero => rw [zero_smul]; exact hz
    | succ k ih =>
      rw [succ_nsmul]
      exact ha _ _ ih (fun x ↦ by rw [phase]; exact hf _ _)
  have ht (S : Finset (Triangle.Index d)) :
      P (∑ u ∈ S, (-z u).val • (Triangle.signal 0 (two u) : Pivots q d)) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hz
    | @insert i S hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (hs i _) ih
  have h := ht Finset.univ
  rw [generated] at h
  exact h b

theorem stable_iff :
    ShiftStable e g p f ↔ ∀ b : Sketch.Vec q (errorCount g n p), f (erase e g p hg b) = f b := by
  constructor
  · intro hf b
    have h := all_shifts e g p f hf (extract e g p hg b) (erase e g p hg b)
    rw [restore] at h
    exact h.symm
  · intro hf s b
    rw [← hf (b + internal e g p s), ← phase e g p s, invariant, hf]

end FormalProof4FHE.LWE.GSWOneCircular.Orbit
