module
public import FormalProof4FHE.HasteBoots.HayateSwitchRows

@[expose] public section
/-! A shared tape for all challenge prefixes, with replies selected after sampling. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E] {m t d : ℕ}
variable (C : I → (J → E) →ₗ[E] E) (A : ℕ) (e : J → Bits m) (z : Tape m t E)

def parents (y : Table I d E) :=
  near univ (bundle C) A y

def children (y : Table I (d+1) E) :=
  book univ (bundle C) A (takeBit false y) (slope y)

def Valid (y : Table I d E) (r : Table (Fin t) d E) (a : Table J d E) :=
  a ∈ parents C A y ∧ read e z a = r

def M (I : Type) [Fintype I] (A : ℕ) := Fintype.card I - A + 1

def collision (y : Table I d E) := collides (read e z) (parents C A y)
def crowded (y : Table I (d+1) E) :=
  (M I A).choose 2 ≤ (remaining (children C A y) (read e z)).card

def Clean : ∀ {d}, Table I d E → Prop
  | 0, y => ¬collision C A e z y
  | _+1, y => ¬collision C A e z y ∧ ¬crowded C A e z y ∧ ∀ x, Clean (fold y x)

variable {C A e z}

theorem unique {y : Table I d E} (ok : Clean C A e z y)
    {r : Table (Fin t) d E} {a b : Table J d E}
    (ha : Valid C A e z y r a) (hb : Valid C A e z y r b) : a = b := by
  have h : ¬collision C A e z y := by
    cases d with
    | zero => exact ok
    | succ _ => exact ok.1
  exact Classical.byContradiction fun ne =>
    h ⟨a,ha.1,b,hb.1,ne,ha.2.trans hb.2.symm⟩

theorem valid_fold {y : Table I (d+1) E} {r : Table (Fin t) (d+1) E} {a : Table J (d+1) E}
    (h : Valid C A e z y r a) (x : E) : Valid C A e z (fold y x) (fold r x) (fold a x) := by
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [read_fold,h.2]⟩
  refine (mem_filter.mp h.1).2.trans (card_le_card ?_)
  intro i hi
  obtain ⟨mem,eq⟩ := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hi
  refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem,?_⟩
  rw [bundle_fold]
  funext b
  simp only [fold,line,slope,takeBit,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,eq]

theorem valid_join {y : Table I (d+1) E} {r : Table (Fin t) (d+1) E}
    {a b : Table J d E} (h : joint univ (bundle C) (read e z) (takeBit false y) (slope y)
      (takeBit false r) (slope r) A a b) : Valid C A e z y r (joinRows a b) := by
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [read_join,h.1,h.2.1,unjoin]⟩
  refine h.2.2.trans (card_le_card ?_)
  intro i hi
  obtain ⟨mem,ha,hb⟩ := (@mem_filter _ _ (fun _ => @instDecidableAnd _ _
    (Classical.propDecidable _) (Classical.propDecidable _)) _ _).mp hi
  refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem,?_⟩
  rw [bundle_join]
  exact join_eq _ ha hb

theorem empty_parent {y : Table I (d+1) E} (cap : A ≤ Fintype.card I)
    (ok : Clean C A e z y) (r : Table (Fin t) (d+1) E)
    (none : ¬∃ a, Valid C A e z y r a) (s : Finset E)
    (has : ∀ x ∈ s, ∃ a, Valid C A e z (fold y x) (fold r x) a) :
    s.card ≤ M I A := by
  have few := lt_of_not_ge ok.2.1
  rw [← card_univ] at cap
  unfold M
  rw [← card_univ]
  refine preserve univ (bundle C) (takeBit false y) (slope y) A (complete _ _ _ _ _) cap (read e z)
    (by rw [card_univ]; exact few) (takeBit false r) (slope r) ?_ s ?_
  · rintro ⟨a,b,h⟩
    exact none ⟨_,valid_join h⟩
  intro x hx
  obtain ⟨a,ha,eq⟩ := has x hx
  exact ⟨a,eq,(mem_filter.mp ha).2⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
