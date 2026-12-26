module
public import FormalProof4FHE.TFHE.PBSExpansionParents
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

theorem uses_bound (hx : 0 < depth x) :
    (raw t x).length + (if t = x then 1 else 0) ≤ count t x := by
  induction t with
  | wireIn i =>
    have h : wireIn i ≠ x := by
      rintro rfl
      contradiction
    simp [raw,count,nodes,h]
  | nandNode a b ha hb =>
    simp only [raw,count,←List.countP_eq_length_filter] at ha hb ⊢
    have hr : below x (nandNode a b) ↔ a = x ∨ b = x := Iff.rfl
    simp only [nodes,List.count_cons,List.count_append,List.countP_cons,List.countP_append,
      beq_iff_eq,hr]
    by_cases h₁ : a = x <;> by_cases h₂ : b = x <;>
      simp [h₁,h₂] at ha hb ⊢ <;> omega

theorem monotone (hx : 0 < depth x) (h : below x y) :
    count t y ≤ count t x := by
  have h₁ : (raw t x).count y = count t y :=
    List.count_filter (show decide (below x y) = true from decide_eq_true h)
  have h₂ := uses_bound t x hx
  exact h₁.symm.trans_le (List.count_le_length.trans ((Nat.le_add_right _ _).trans h₂))

theorem twice (hx : 0 < depth x) (hu : u ∈ nodes t) (hy : y ∈ nodes t)
    (hn : u ≠ y) (h₁ : below x u) (h₂ : below x y) : 2 ≤ count t x := by
  have hs : ({u,y} : Finset (Term n)) ⊆ (raw t x).toFinset := by
    intro z hz
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hu,decide_eq_true h₁⟩)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy,decide_eq_true h₂⟩)
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  rw [Finset.card_pair hn] at hc
  exact hc.trans ((Nat.le_add_right _ _).trans (uses_bound t x hx))

def pool := (nodes t).toFinset
def shared := (pool t).filter fun x => 2 ≤ count t x

theorem capacity :
    (pool t).card + (shared t).card ≤ (nodes t).length := by
  rw [←List.sum_toFinset_count_eq_length]
  have h : (shared t).card = ∑ x ∈ pool t, if 2 ≤ count t x then 1 else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,shared]
  rw [h]
  calc
    _ = ∑ x ∈ pool t, (1 + if 2 ≤ count t x then 1 else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
    _ ≤ _ := Finset.sum_le_sum fun x hx => by
      have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      unfold count
      split <;> omega
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
