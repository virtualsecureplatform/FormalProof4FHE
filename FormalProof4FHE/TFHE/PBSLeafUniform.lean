module
public import FormalProof4FHE.TFHE.PBSLeafSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Leaf
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Folded (Entries price)
open Signed (Fingerprint marks)
variable (b : Bool)

set_option exponentiation.threshold 8192

theorem primary_point (a : Cipher) (p : Fingerprint) :
    (𝔼 x : Space, flag (report b a x = p)) ≤ 1/2^5516 := by
  apply perm_bound _ (fun u => Equiv.addRight (delta b u))
  intro x
  refine (Five.unique_bound (fun u => report b a (x + delta b u) = p)
    (fun u v h k => separated b x a u v (h.trans k.symm))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Suffix = 394 from Fintype.card_fin 394]
  rw [show (16384:ℕ)^394 = 2^5516 by decide +kernel]
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem occupancy (m : ℕ) : Fintype.card (Entries m) * ((1:ℝ)/2^5516) ≤ price m/2048 := by
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by unfold Folded.size;positivity : 0 ≤ Folded.size m)) (by positivity)).trans ?_
  have hh : (3/4:ℝ)^(5516-m) ≤ (181/209:ℝ)^(5516-m) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold Folded.size Folded.price
  rw [mul_right_comm,div_eq_mul_inv _ (2048:ℝ),mul_right_comm _ _ (2048:ℝ)⁻¹]
  exact mul_le_mul (by norm_num) hh (by positivity) (by positivity)

theorem primary : sharp (fun _ => (id : Space → Space)) := by
  intro m reuse a T
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  exact (Four.sum_bound (fun i x => report reuse (a R) x = T R i)
    (fun i => primary_point reuse (a R) (T R i))).trans (occupancy m)

variable {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (a : ℕ)
def supplied :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (F : Exposure.Cell → RingTape → β → Space),
    Exposure.Supplies v a F ∧ ∀ i, sharp (F i)

theorem weaker (h : supplied v a) : Exposure.Available v a := by
  obtain ⟨β,hf,hn,F,h,_⟩ := h
  exact ⟨β,hf,hn,F,h⟩

def prepared (s : Finset Op) :=
  ∀ p ∈ s, supplied v p.1 ∧ supplied v p.2

theorem ready (s : Finset Op) (h : prepared v s) : Grouped.ready v s :=
  fun p hp => ⟨weaker v _ (h p hp).1,weaker v _ (h p hp).2⟩
end Circuit.Leaf
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
