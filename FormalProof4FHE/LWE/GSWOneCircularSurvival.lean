import FormalProof4FHE.LWE.GSWOneCircularShuffle

/-! # Survival bound from the number of disjoint matchings -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction

variable {d b m : ℕ}
local notation "Rows" => Groups (d.choose 2)

def survives (r : ℕ) (A : Rows) (e : Layouts d b m) :=
  r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card

open scoped Classical in
noncomputable def survivorsAt (b m r : ℕ) (A : Rows) :=
  Finset.univ.filter (survives (b := b) (m := m) r A)

open scoped Classical in
noncomputable def matchings (r : ℕ) (A : Rows) :=
  (A.powersetCard (2*r)).filter matching

theorem witness (r : ℕ) (A : Rows) (e : Layouts d b m) (hs : survives r A e) :
    ∃ H ∈ matchings r A, e ∈ good b m H := by
  classical
  obtain ⟨f,hf,hi⟩ := forces_internal e r A hs
  have hinj : Function.Injective f := by
    intro i j he
    apply hi i j (Half.pair (f i)).1 (.inl rfl)
    rw [he]
    exact .inl rfl
  refine ⟨Finset.univ.image f, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨?_,?_⟩,?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp (hf i)).1
  · simp [Finset.card_image_of_injective _ hinj]
  · intro c hc z hz x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact congrArg f (hi i j x hx hy)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp (hf i)).2

theorem survival (b m r : ℕ) (A : Rows) (hm : 0 < m) (hd : b*m + 4*r ≤ d) :
    (survivorsAt b m r A).card * b^(2*r) ≤
      (matchings r A).card * Fintype.card (Layouts d b m) := by
  classical
  have hsub : survivorsAt b m r A ⊆ (matchings r A).biUnion (good b m) :=
    fun e he ↦ Finset.mem_biUnion.mpr (witness r A e (Finset.mem_filter.mp he).2)
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans
    Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul, ← smul_eq_mul (matchings r A).card, ← Finset.sum_const]
  refine Finset.sum_le_sum fun H hh ↦ ?_
  obtain ⟨ha,hmatch⟩ := Finset.mem_filter.mp hh
  have he := (Finset.mem_powersetCard.mp ha).2
  rw [← he]
  exact count b m hm H hmatch (by omega)

theorem survival_choose (b m r : ℕ) (A : Rows) (hm : 0 < m) (hd : b*m + 4*r ≤ d) :
    (survivorsAt b m r A).card * b^(2*r) ≤
      A.card.choose (2*r) * Fintype.card (Layouts d b m) := by
  classical
  refine (survival b m r A hm hd).trans (Nat.mul_le_mul_right _ ?_)
  rw [← Finset.card_powersetCard]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end FormalProof4FHE.LWE.GSWOneCircular.Internal
