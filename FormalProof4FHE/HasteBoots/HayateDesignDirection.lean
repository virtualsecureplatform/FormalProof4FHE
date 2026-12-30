module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Abel

@[expose] public section
/-! Direction spaces of finite lists. A maximal sublist of smaller
affine dimension separates the remaining points in one rank increment. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable (F : Type) [Field F] {V I : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]

def dir (s : Finset V) : Submodule F V :=
  Submodule.span F {d | ∃ x ∈ s, ∃ y ∈ s, d = x - y}

def dim (s : Finset V) := finrank F (dir F s)

omit [FiniteDimensional F V] in
theorem difference {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    x - y ∈ dir F s :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

omit [FiniteDimensional F V] in
theorem dir_le {s : Finset V} {U : Submodule F V} :
    dir F s ≤ U ↔ ∀ x ∈ s, ∀ y ∈ s, x - y ∈ U := by
  refine ⟨fun h _ hx _ hy => h (difference F hx hy),?_⟩
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

omit [FiniteDimensional F V] in
theorem mono {s t : Finset V} (h : s ⊆ t) : dir F s ≤ dir F t :=
  (dir_le F).mpr fun _ hx _ hy => difference F (h hx) (h hy)

omit [FiniteDimensional F V] in
theorem step {s : Finset V} {y : V} (hy : y ∈ s) (x : V) :
    dir F (insert x s) = dir F s ⊔ Submodule.span F {x - y} := by
  apply le_antisymm
  · let U := dir F s ⊔ Submodule.span F {x - y}
    have toY (a) (ha : a ∈ insert x s) : a - y ∈ U := by
      rcases mem_insert.mp ha with rfl | ha
      · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · exact Submodule.mem_sup_left (difference F ha hy)
    exact (dir_le F).mpr fun a ha b hb => by
      simpa using U.sub_mem (toY a ha) (toY b hb)
  · exact sup_le (mono F (subset_insert _ _)) ((Submodule.span_singleton_le_iff_mem ..).mpr
      (difference F (mem_insert_self _ _) (mem_insert_of_mem hy)))

theorem zero_dim {s : Finset V} (h : s.card ≤ 1) : dim F s = 0 := by
  have e : dir F s = ⊥ := bot_unique ((dir_le F).mpr fun _ hx _ hy => by
    simp [card_le_one.mp h _ hx _ hy])
  simp [dim,e]

theorem positive {s : Finset V} (h : 1 < s.card) : 0 < dim F s := by
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp h
  have lt : (⊥ : Submodule F V) < dir F s := by
    refine ⟨bot_le, fun e => d ?_⟩
    exact sub_eq_zero.mp (e (difference F hx hy))
  simpa [dim] using Submodule.finrank_lt_finrank_of_lt lt

theorem split {s : Finset V} (h : 1 < s.card) :
    ∃ t : Finset V, t ⊂ s ∧ t.Nonempty ∧ dim F s = dim F t + 1 ∧
      ∀ x ∈ s \ t, ∀ y ∈ t, x - y ∉ dir F t := by
  let choices := s.powerset.filter fun t => dim F t < dim F s
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  have first : {x} ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
    by rw [zero_dim F (by simp)]; exact positive F h⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image choices card ⟨_,first⟩
  obtain ⟨sub,small⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp sub
  have ne : t.Nonempty := card_pos.mp (by simpa using maximal _ first)
  have strict : t ⊂ s := ⟨ts,fun st => small.ne (congrArg (dim F) (Subset.antisymm ts st))⟩
  have eq (a : V) (ha : a ∈ s \ t) : dim F s ≤ dim F (insert a t) := by
    obtain ⟨as_,at_⟩ := mem_sdiff.mp ha
    by_contra! sm
    have bigger := maximal (insert a t)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset as_ ts),sm⟩)
    simp [at_] at bigger
  have out (a) (ha : a ∈ s \ t) (b) (hb : b ∈ t) : a - b ∉ dir F t := by
    intro mem
    have le := eq a ha
    unfold dim at le
    rw [step F hb, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr mem)] at le
    exact small.not_ge le
  refine ⟨t,strict,ne,?_,out⟩
  obtain ⟨b,hb⟩ := ne
  obtain ⟨a,ha⟩ := sdiff_nonempty.mpr strict.2
  have le := eq a ha
  unfold dim at *
  rw [step F hb,Submodule.finrank_sup_span_singleton (out a ha b hb)] at le
  omega

end
end FormalProof4FHE.HasteBoots.HayateDesign
