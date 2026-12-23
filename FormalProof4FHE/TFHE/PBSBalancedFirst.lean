module
public import FormalProof4FHE.TFHE.PBSBalancedCapacity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
variable {n : ℕ} (t z : Term n)
local notation "G" => List.toFinset (Chronology.graph n (Expansion.code t))
local notation "D" => Expansion.address (schedule t)
variable (σ : Equiv.Perm (Fin (n+1))) (u : Finset Op) (a : ℕ)
local notation "S" => Relabel.image σ G

theorem project (p : Op) (hp : p ∈ G) :
    ∃ x ∈ schedule t, pair t x = p := by
  rwa [List.mem_toFinset,pairs,List.mem_map] at hp

theorem front_limit (hu : u ⊆ S) (hl : lastAt u a) (ha : a < n+1) :
    u.card ≤ (front t).card := by
  have hsub : u ⊆ Relabel.image σ ((front t).image (pair t)) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hu hp)
    have hn : q.1 < n+1 := by
      by_contra! h
      have hh := hl _ hp
      rw [Relabel.fixed σ q (FanIn.order _ _ _ hq) h] at hh
      omega
    refine Finset.mem_image.mpr ⟨q,?_,rfl⟩
    obtain ⟨x,hx,rfl⟩ := project t q hq
    obtain ⟨_,hl,hr⟩ := latest t x
    have he (y) (hy : known (schedule t) y) (h : D y ≤ (pair t x).1) : early t y :=
      .inl (hy.resolve_right (fun hh => Nat.not_le.mpr (h.trans_lt hn) (generated y _ hh)))
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((listed t x).mp hx),
      he _ (left_ok t x hx) hl,he _ (right_ok t x hx) hr⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans Finset.card_image_le)
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
