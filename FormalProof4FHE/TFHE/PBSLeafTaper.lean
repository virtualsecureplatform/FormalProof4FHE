module
public import FormalProof4FHE.TFHE.PBSLeafPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high)
variable (s : Finset Op) (k : ℕ)

/-- Edges are ordered by the more recent of their two input vertices.
Equal first endpoints are allowed within the initial k edges. -/
def tapered := ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 →
  p = q ∨ (s.filter fun e => e.1 ≤ p.1).card ≤ k

instance test : Decidable (tapered s k) := by unfold tapered;infer_instance

theorem subset (h : tapered s k) {w : Finset Op} (hw : w ⊆ s) : tapered w k :=
  fun p hp q hq he => (h p (hw hp) q (hw hq) he).imp_right fun ht =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hw)).trans ht

theorem distinct (h : tapered s k) (hs : k < s.card) (p : Op) (hp : p ∈ s)
    (hl : lastAt s p.1) : (high s p.1).card = 1 := by
  have ht : s.filter (fun e => e.1 ≤ p.1) = s := Finset.filter_true_of_mem fun e he => hl e he
  apply Finset.card_eq_one.mpr
  refine ⟨p,Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hp,rfl⟩))⟩
  intro q hq
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_singleton.mpr ((h p hp q hq he.symm).resolve_right (by rw [ht];omega)).symm

def balance (m : ℕ) := Parity.charge (m-1)
theorem monotone : Monotone balance := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Folded.price_mono (Nat.sub_le_sub_right h 1)) (by norm_num)

theorem pay_step (m : ℕ) (hn : m+1 ≤ 5517) :
    (if m = 0 then 0 else balance m) + Folded.price m ≤ balance (m+1) := by
  cases m with
  | zero =>
    have he := Folded.positive 0
    simp only [ite_true,zero_add,balance,Parity.charge]
    linarith
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    unfold balance
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact (Parity.step (by omega)).le

def startPrice (k : ℕ) (b : ℝ) :=
  ∀ u : Finset Op, orderedEdges u → u.card ≤ k → Padded.budget u b

variable {b : ℝ}

theorem total (hb : 0 ≤ b) (hc : startPrice k b)
    (ho : orderedEdges s) (ht : tapered s k) (hn : s.card ≤ 5517) :
    budget s (b + balance s.card) := by
  intro ρ _ _ v hv
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hf : s.card ≤ k
    · exact (hc s ho hf v (ready v s hv)).trans (le_add_of_nonneg_right (Parity.charge_nonneg _))
    obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst (Finset.card_pos.mp (by omega))
    have hx : lastAt s p.1 := hl
    have he := distinct s k ht (by omega) p hp hx
    have hh := Grouped.partition s p.1 hx
    have hq : Grouped.low s p.1 ⊆ s := Finset.filter_subset _ _
    have hr : (Grouped.low s p.1).card + 1 = s.card := by omega
    have hs : Grouped.low s p.1 ⊂ s :=
      Finset.ssubset_iff_of_subset hq |>.mpr ⟨p,hp,by simp [Grouped.low]⟩
    have hw := ih _ hs (fun e h => ho e (hq h)) (subset s k ht hq) (by omega) (fun e h => hv e (hq h))
    have hx' : Grouped.cost v (Grouped.low s p.1) ≤
        b + if (Grouped.low s p.1).card = 0 then 0 else balance (Grouped.low s p.1).card := by
      split
      next hz =>
        rw [Finset.card_eq_zero.mp hz,add_zero]
        exact (Slope.empty v 0).trans (by simpa [Slope.reserve] using hb)
      exact hw
    have hy := pay_step (Grouped.low s p.1).card (by omega)
    rw [hr] at hy
    refine (peel v s p.1 ho hx hv he).trans ((add_le_add hx' le_rfl).trans ?_)
    rw [add_assoc]
    exact add_le_add le_rfl hy
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
