module
public import FormalProof4FHE.TFHE.PBSExpansionSlots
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
variable {n : ℕ} (bits : Fin (n+1) → Bool) (w : Twiddles) (d : ℕ)
variable (os : List Op) (o : Op)
local notation "T" => expr n (o::os) 0

theorem parts (x y z : Term n) (hz : z ∈ nodes (make x y)) :
    z = make x y ∨ z ∈ nodes x ∨ z ∈ nodes y := by
  rcases either x y with h|h
  · rw [h,nodes,List.mem_cons,List.mem_append] at hz
    rwa [h]
  rw [h,nodes,List.mem_cons,List.mem_append] at hz
  rw [h]
  exact hz.imp_right Or.symm

theorem root (n : ℕ) : expr n (o::os) 0 = make (expr n os o.1) (expr n os o.2) := rfl

theorem positive (n : ℕ) : 0 < depth (expr n (o::os) 0) := by
  rw [root,scale];exact Nat.zero_lt_succ _

theorem present (v : Term n) (i : ℕ) (h : v ∈ nodes (expr n os i)) :
    ∃ j < os.length, expr n os j = v := by
  induction os generalizing i with
  | nil => contradiction
  | cons o ps ih =>
    have keep (k) (hk : v ∈ nodes (expr n ps k)) :
        ∃ j < (o::ps).length, expr n (o::ps) j = v := by
      obtain ⟨j,hj,he⟩ := ih k hk
      exact ⟨j+1,Nat.succ_lt_succ hj,he⟩
    cases i with
    | succ i => exact keep i h
    | zero =>
      rw [root] at h
      rcases parts _ _ _ h with hh|hh|hh
      · exact ⟨0,Nat.zero_lt_succ _,hh.symm⟩
      · exact keep _ hh
      exact keep _ hh

theorem earlier_slot (i : ℕ) (h : i+1 < (code T).length) :
    ∃ j < os.length, expr n os j ∈ schedule T ∧ position T (expr n os j) = i+1 := by
  obtain ⟨v,hv,hn,he⟩ := from_tail _ (positive os o n) i h
  have hx := (listed _ _).mp hv
  rw [root] at hx hn
  obtain ⟨j,hj,hv'⟩ : ∃ j < os.length, expr n os j = v := by
    rcases (parts _ _ _ hx).resolve_left hn with hh|hh
    · exact present os v _ hh
    exact present os v _ hh
  exact ⟨j,hj,by rw [hv'];exact hv,by rw [hv'];exact he⟩
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
