module
public import FormalProof4FHE.TFHE.PBSExpansionGraph
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

open Chronology (graph)
local notation "D" => address (schedule t)

theorem latest :
    (∃ z, below z x ∧ D z = (pair t x).1) ∧
    D (left x) ≤ (pair t x).1 ∧ D (right x) ≤ (pair t x).1 := by
  have hp : (pair t x).1 = max (D (left x)) (D (right x)) := by
    rw [pair,ordered]
    split
    next h => exact (max_eq_right (le_of_lt h)).symm
    next h => exact (max_eq_left (not_lt.mp h)).symm
  rw [hp]
  refine ⟨?_,le_max_left _ _,le_max_right _ _⟩
  rcases le_total (D (left x)) (D (right x)) with h|h
  · exact ⟨_,.inr rfl,(max_eq_right h).symm⟩
  exact ⟨_,.inl rfl,(max_eq_left h).symm⟩

theorem common (hx : x ∈ schedule t) (hy : y ∈ schedule t)
    (hn : x ≠ y) (h : (pair t x).1 = (pair t y).1) :
    ∃ z, known (schedule t) z ∧ early t z ∧ D z = (pair t x).1 := by
  obtain ⟨z,hz,hl⟩ := (latest t x).1
  obtain ⟨w,hw,hr⟩ := (latest t y).1
  have hk := (ready t).linked _ hx _ hz
  have he := identity _ _ _ hk ((ready t).linked _ hy _ hw) (hl.trans (h.trans hr.symm))
  subst w
  refine ⟨z,hk,?_,hl⟩
  by_cases hd : depth z = 0
  · exact .inl hd
  exact .inr (twice t x z y (Nat.pos_of_ne_zero hd) ((listed t x).mp hx)
    ((listed t y).mp hy) hn hz hw)

theorem image_subset (hu : known (schedule t) u) (he : early t u) :
    (graph n (code t)).toFinset.filter (fun p => p.1 ≤ D u) ⊆
      (front t).image (pair t) := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  rw [List.mem_toFinset,pairs,List.mem_map] at h₁
  obtain ⟨v,hv,rfl⟩ := h₁
  obtain ⟨_,hl,hr⟩ := latest t v
  refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((listed t v).mp hv),
    ?_,?_⟩,rfl⟩
  · exact early_number t _ _ hu (left_ok t v hv) he (hl.trans h₂)
  exact early_number t _ _ hu (right_ok t v hv) he (hr.trans h₂)

theorem tapered (k : ℕ) (hk : (front t).card ≤ k) :
    Leaf.tapered (graph n (code t)).toFinset k := by
  intro p hp q hq h
  rw [List.mem_toFinset,pairs,List.mem_map] at hp hq
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  by_cases he : x = y
  · exact .inl (congrArg _ he)
  obtain ⟨u,hu,h₁,h₂⟩ := common t x y hx hy he h
  right
  rw [←h₂]
  exact (Finset.card_le_card (image_subset t u hu h₁)).trans (Finset.card_image_le.trans hk)

theorem fits (ht : normalized t) {k : ℕ} (hk : (front t).card ≤ k) :
    Leaf.accepts k n (code t) := ⟨nodup t ht,tapered t k hk⟩
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
