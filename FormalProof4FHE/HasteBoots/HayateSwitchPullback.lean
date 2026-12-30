module
public import FormalProof4FHE.HasteBoots.HayateSwitchClean

@[expose] public section
/-! Pull back arbitrary residual predicates through a fold. Both forms of failure use the same scalar challenge. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E] {m t d : ℕ}
variable (C : I → (J → E) →ₗ[E] E) (A : ℕ) (e : J → Bits m) (z : Tape m t E)

def Supports (y : Table I d E) (r : Table (Fin t) d E) (P : Table J d E → Prop) :=
  ∃ a, Valid C A e z y r a ∧ P a

def Few {X : Type} (u : ℕ) (P : X → Prop) :=
  ∀ s : Finset X, (∀ x ∈ s, P x) → s.card ≤ u

theorem Few.count {X : Type} [Fintype X] {u : ℕ} {P : X → Prop} (h : Few u P) :
    (univ.filter P).card ≤ u := h _ fun _ hx => (mem_filter.mp hx).2

theorem Few.mono {X : Type} {u v : ℕ} {P Q : X → Prop} (h : Few u P)
    (le : u ≤ v) (sub : ∀ x, Q x → P x) : Few v Q :=
  fun s hs => (h s (fun x hx => sub x (hs x hx))).trans le

variable {C A e z}

theorem fold_pullback {y : Table I (d+1) E} (cap : A ≤ Fintype.card I)
    (ok : Clean C A e z y) (r : Table (Fin t) (d+1) E)
    (P : Table J (d+1) E → Prop) (Q : E → Table J d E → Prop)
    {B : ℕ} (small : ∀ a, ¬P a → Few B (fun x => Q x (fold a x))) :
    Few (max (M I A) B) (fun x =>
      Supports C A e z (fold y x) (fold r x) (Q x) ∧ ¬Supports C A e z y r P) := by
  intro s bad
  by_cases has : ∃ a, Valid C A e z y r a
  · obtain ⟨a,ha⟩ := has
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have wrong : ¬P a := fun h => (bad x hx).2 ⟨a,ha,h⟩
    refine le_trans (small a wrong s ?_) (le_max_right _ _)
    intro u hu
    obtain ⟨b,hb,bq⟩ := (bad u hu).1
    rw [unique (ok.2.2 u) (valid_fold ha u) hb]
    exact bq
  refine le_trans (empty_parent cap ok r has s ?_) (le_max_left _ _)
  intro u hu
  obtain ⟨a,ha,_⟩ := (bad u hu).1
  exact ⟨a,ha⟩

theorem folds_clean {y : Table I (d+1) E} (ok : Clean C A e z y) (x : E) :
    Clean C A e z (fold y x) := ok.2.2 x


end
end FormalProof4FHE.HasteBoots.HayateSwitch
