module
public import FormalProof4FHE.TFHE.PBSBalancedFirst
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

theorem terminal (hu : u ⊆ S) (ha : n+1 ≤ a) :
    ∀ p ∈ high u a, ∃ x ∈ schedule t,
      Relabel.edge σ (pair t x) = p ∧ (pair t x).1 = a := by
  intro p hp
  obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hu h)
  have ho := FanIn.order _ _ _ hq
  have hh : n+1 ≤ q.1 := by
    by_contra! hx
    exact Nat.not_le.mpr (Relabel.limit σ q ho hx) (ha.trans_eq he.symm)
  obtain ⟨x,hx,rfl⟩ := project t q hq
  exact ⟨x,hx,rfl,(Relabel.fixed σ _ ho hh).symm.trans he⟩

theorem uses (hu : u ⊆ S) (ha : n+1 ≤ a) (hz : z ∈ schedule t) (he : D z = a) :
    (high u a).card ≤ count t z := by
  have hs : high u a ⊆ (Expansion.raw t z).toFinset.image (fun x => Relabel.edge σ (pair t x)) := by
    intro p hp
    obtain ⟨x,hx,rfl,h⟩ := terminal t σ u a hu ha p hp
    obtain ⟨y,hy,hy'⟩ := (latest t x).1
    have hk := (Expansion.ready t).linked _ hx _ hy
    have heq := Expansion.identity _ _ _ hk (.inr hz) (hy'.trans (h.trans he.symm))
    subst y
    exact Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨(listed t x).mp hx,decide_eq_true hy⟩),rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans
    ((List.toFinset_card_le _).trans ((Nat.le_add_right _ _).trans
      (uses_bound t z (internal t z ((listed t z).mp hz))))))
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
