module
public import FormalProof4FHE.TFHE.PBSBalancedTied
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
def covered (s : Finset Op) (k K b : ℕ) :=
  ∀ u ⊆ s, ∀ a, lastAt u a → 2 ≤ (high u a).card →
    u.card ≤ K ∧ (u.card ≤ k ∨ u.card + (high u a).card ≤ b)

theorem inherited {s v : Finset Op} {k K b : ℕ} (h : covered s k K b) (hv : v ⊆ s) :
    covered v k K b := fun u hu => h u (hu.trans hv)

variable {n : ℕ} (t : Term n)
local notation "G" => List.toFinset (Chronology.graph n (Expansion.code t))
local notation "S" => Relabel.image (Relabel.order G n) G

theorem size : (G).card ≤ (pool t).card :=
  (List.toFinset_card_le _).trans ((Chronology.graph_length _ _).trans_le (code_length t).le)

theorem rearrange {k K b r : ℕ} (hk : (front t).card ≤ K)
    (hs : (nodes t).length + 2 ≤ k+b) (he : 2*(pool t).card < (r+1)*(r+1))
    (hr : K+r ≤ b) : covered S k K b := by
  intro u hu a hl hd
  by_cases ha : a < n+1
  · have hh := (front_limit t _ u a hu hl ha).trans hk
    refine ⟨hh,.inr ((Nat.add_le_add hh ?_).trans hr)⟩
    have ho := (Relabel.square _ _ _ ha hu).trans (Nat.mul_le_mul_left 2 (size t))
    by_contra! h
    exact (Nat.not_le.mpr he) ((Nat.mul_le_mul h h).trans ho)
  obtain ⟨hf,hg⟩ := tied t _ u a hu hl (not_lt.mp ha) hd
  exact ⟨hf.trans hk,by omega⟩
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
