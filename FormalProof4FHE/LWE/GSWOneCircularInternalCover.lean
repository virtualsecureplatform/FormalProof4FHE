import FormalProof4FHE.LWE.GSWOneCircularInternalGrid

/-! # Two disjoint block families force a large vertex cover -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction

variable {d b m : ℕ} (e : (Fin 2 × Fin b) × Fin m ≃ Fin d)

def side (u : Fin 2) : Blocks d b m where
  part i := Finset.univ.map ⟨fun j ↦ e ((u,i),j), fun _ _ h ↦
    congrArg Prod.snd (e.injective h)⟩
  size i := by simp

def label (x : Fin d) := (e.symm x).1

theorem label_part (u : Fin 2) (i : Fin b) (x : Fin d)
    (hx : x ∈ (side e u).part i) : label e x = (u,i) := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
  change (e.symm (e ((u,i),j))).1 = (u,i)
  rw [e.symm_apply_apply]

local notation "Rows" => Groups (d.choose 2)

def covered (A : Rows) (C : Groups d) :=
  ∀ c ∈ A, (Half.pair c).1 ∈ C ∨ (Half.pair c).2 ∈ C

def occupied (A : Rows) (u : Fin 2) :=
  (touches (side e u) A).image fun i ↦ (u,i)

theorem occupied_card (A : Rows) (u : Fin 2) :
    (occupied e A u).card = (touches (side e u) A).card :=
  Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)

theorem occupied_sub (A : Rows) (C : Groups d) (hc : covered A C) (u : Fin 2) :
    occupied e A u ⊆ C.image (label e) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨c,hc',h₁,h₂⟩ := (Finset.mem_filter.mp hi).2
  rcases hc c hc' with h | h
  · exact Finset.mem_image.mpr ⟨_,h,label_part e u i _ h₁⟩
  · exact Finset.mem_image.mpr ⟨_,h,label_part e u i _ h₂⟩

theorem cover_bound (A : Rows) (C : Groups d) (hc : covered A C) :
    (touches (side e 0) A).card + (touches (side e 1) A).card ≤ C.card := by
  have hd : Disjoint (occupied e A 0) (occupied e A 1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hq
    exact one_ne_zero (congrArg Prod.fst hj : (1 : Fin 2) = 0)
  rw [← occupied_card, ← occupied_card e A 1, ← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card (Finset.union_subset (occupied_sub e A C hc 0)
    (occupied_sub e A C hc 1))).trans Finset.card_image_le

def large (r : ℕ) (A : Rows) : Prop :=
  ∀ C : Groups d, covered A C → 2*r ≤ C.card

theorem forces_large (r : ℕ) (A : Rows)
    (h : r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card) :
    large r A := by
  intro C hc
  rw [two_mul]
  exact (Nat.add_le_add h.1 h.2).trans (cover_bound e A C hc)

noncomputable def project (r : ℕ) (f : Rows → ℝ) :=
  ∑ A ∈ Finset.univ.filter (fun A : Rows ↦
    r ≤ (touches (side e 0) A).card ∧ r ≤ (touches (side e 1) A).card),
    f A * Sides.multiplier 1 r (touches (side e 1) A) *
      Sides.multiplier 1 r (touches (side e 0) A)

theorem project_congr (r : ℕ) (f g : Rows → ℝ)
    (hg : ∀ A, large r A → f A = g A) : project e r f = project e r g := by
  refine Finset.sum_congr rfl fun A ha ↦ ?_
  rw [hg A (forces_large e r A (Finset.mem_filter.mp ha).2)]

end FormalProof4FHE.LWE.GSWOneCircular.Internal
