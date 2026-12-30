module
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# Candidate preservation for a binary fold

Guruswami and Zheng, Appendix E.4. A pair of rows is represented in
intercept/slope form. Both the column maps and the OOD observations
are linear. Count agreeing columns jointly, with no loss in threshold.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffineFold
open Finset
open scoped Classical
noncomputable section

variable {F V W Y I : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

def line (a b : V) (z : F) := a + z • b

theorem recover {a b c d : V} {x y : F} (ne : x ≠ y)
    (hx : line a b x = line c d x) (hy : line a b y = line c d y) :
    a = c ∧ b = d := by
  unfold line at *
  have eq : (x-y) • b = (x-y) • d := by
    rw [sub_smul, sub_smul, ← add_sub_add_left_eq_sub _ _ a, hx, hy, add_sub_add_left_eq_sub]
  have e : b = d := by
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr ne)] using congrArg ((x-y)⁻¹ • ·) eq
  subst d
  exact ⟨add_right_cancel hx,rfl⟩

theorem incidence {Z : Type} (s : Finset Z) (cols : Finset I) (p : Z → I → Prop)
    {A : ℕ} (cap : A ≤ cols.card) (hits : ∀ z ∈ s, A ≤ (cols.filter (p z)).card)
    (c : Finset I) (sub : c ⊆ cols) (few : c.card < A)
    (single : ∀ i ∈ cols, i ∉ c → (s.filter (fun z => p z i)).card ≤ 1) :
    s.card + A ≤ cols.card + 1 := by
  have lo : s.card * A ≤ ∑ i ∈ cols, (s.filter (fun z => p z i)).card := by
    refine le_trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := s) (t := cols) p).le
    simpa [bipartiteAbove] using sum_le_sum hits
  rw [← sum_sdiff sub] at lo
  have hi : s.card * A ≤ (cols.card - c.card) + c.card * s.card := by
    refine lo.trans (add_le_add ?_ ?_)
    · simpa [card_sdiff_of_subset sub] using
        (sum_le_sum (s := cols \ c) (fun i hi =>
          single i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2))
    · simpa using (sum_le_sum (s := c) (fun i _ =>
        card_filter_le s (fun z => p z i)))
  have h := card_le_card sub
  by_cases empty : s.card = 0
  · omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero empty
  rw [ht, Nat.succ_eq_add_one] at hi ⊢
  nlinarith [Nat.sub_add_cancel h, Nat.mul_le_mul_right t (show c.card+1 ≤ A from few)]

variable (cols : Finset I) (C : I → V →ₗ[F] W)
  (read : V →ₗ[F] Y) (f g : I → W) (r t : Y) (A : ℕ)

def joint (a b : V) : Prop :=
  read a = r ∧ read b = t ∧
  A ≤ (cols.filter fun i => C i a = f i ∧ C i b = g i).card

def candidate (z : F) (v : V) : Prop :=
  read v = line r t z ∧ A ≤ (cols.filter fun i => C i v = line (f i) (g i) z).card

theorem forward {a b : V} (h : joint cols C read f g r t A a b) (z : F) :
    candidate cols C read f g r t A z (line a b z) := by
  refine ⟨by simp [line,h.1,h.2.1], h.2.2.trans (card_le_card ?_)⟩
  intro i hi
  obtain ⟨mem,ha,hb⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,by simp [line,ha,hb]⟩

theorem backward (cap : A ≤ cols.card)
    (s : Finset F) (big : cols.card + 1 < s.card + A) (a b : V)
    (h : ∀ z ∈ s, candidate cols C read f g r t A z (line a b z)) :
    joint cols C read f g r t A a b := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
  have pair := recover (a := read a) (b := read b) (c := r) (d := t) ne
    (by simpa [line] using (h x hx).1) (by simpa [line] using (h y hy).1)
  refine ⟨pair.1,pair.2,?_⟩
  by_contra! few
  apply (not_le.mpr big)
  refine incidence s cols (fun z i => C i (line a b z) = line (f i) (g i) z)
    cap (fun z hz => (h z hz).2) _ (filter_subset _ _) few ?_
  intro i hi bad
  apply card_le_one.mpr
  intro u hu v hv
  by_contra diff
  apply bad
  exact mem_filter.mpr ⟨hi,recover (a := C i a) (b := C i b) diff
    (by simpa [line] using (mem_filter.mp hu).2)
    (by simpa [line] using (mem_filter.mp hv).2)⟩

end
end FormalProof4FHE.HasteBoots.HayateAffineFold
