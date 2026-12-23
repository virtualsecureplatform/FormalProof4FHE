module
public import FormalProof4FHE.TFHE.PBSBalancedLast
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

theorem tied (hu : u ⊆ S) (hl : lastAt u a) (ha : n+1 ≤ a)
    (hd : 2 ≤ (high u a).card) :
    u.card ≤ (front t).card ∧ 2*u.card + (high u a).card ≤ (nodes t).length + 3 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (high u a).card by omega)
  obtain ⟨x,hx,_,he⟩ := terminal t σ u a hu ha p hp
  obtain ⟨y,_,hy⟩ := (latest t x).1
  have hi := hy.trans he
  have hm : y ∈ schedule t :=
    Classical.byContradiction fun h => Nat.not_le.mpr (unknown y _ h) (ha.trans_eq hi.symm)
  have hc := uses t y σ u a hu ha hm hi
  have ha' := image_subset t y (.inr hm) (.inr (hd.trans hc))
  have hs : u ⊆ Relabel.image σ ((front t).image (pair t)) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hu hp)
    refine Finset.mem_image.mpr ⟨q,ha' (Finset.mem_filter.mpr ⟨hq,?_⟩),rfl⟩
    rw [hi]
    by_cases hn : q.1 < n+1
    · exact hn.le.trans ha
    rw [← Relabel.fixed σ q (FanIn.order _ _ _ hq) (not_lt.mp hn)]
    exact hl _ hp
  have hh := (Finset.card_le_card hs).trans (Finset.card_image_le.trans Finset.card_image_le)
  exact ⟨hh,(Nat.add_le_add (Nat.mul_le_mul_left _ hh) hc).trans (reserve t y hm)⟩
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
