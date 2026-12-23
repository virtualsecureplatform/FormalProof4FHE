module
public import FormalProof4FHE.TFHE.PBSRenewalCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (initialCost increase estimate)

def covers (d : ℕ) (a q : ℝ) :=
  42 ≤ d ∧ d ≤ 55 ∧ 0 < a ∧ ∃ u n, n ≤ 1003 ∧ 2786 + q + a^2*bill d u n ≤ 2*a/2^40

theorem budget {d : ℕ} {a q v : ℝ} {u : Dyadic.Rate} {n : ℕ}
    (hd : 42 ≤ d) (hu : d ≤ 55) (ha : 0 < a) (hn : n ≤ 1003)
    (h₁ : Dyadic.bill u n d ≤ v)
    (h : 2786 + q + a^2*(1/2^2075 + (545/2^200+v)) ≤ 2*a/2^40) : covers d a q :=
  ⟨hd,hu,ha,u,n,hn,(add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add le_rfl h₁)) (sq_nonneg a))).trans h⟩

variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (g : ℕ)
  {d : ℕ} {a q : ℝ}

theorem residual (h : covers d a q) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      initialCost + g*(1/2^40) + (increase rows t b d g - g*q)/(2*a) := by
  obtain ⟨hd,hu,ha,u,n,hn,ht⟩ := h
  refine (joint rows t b d u n hd hn hu g a ha).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  have hx := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) g)
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ (by positivity)]
  linarith only [hx,Merge.estimate rows t b d g]

theorem certified (h : covers d a q) (hq : increase rows t b d g ≤ g*q) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  refine (residual rows t b g h).trans ?_
  apply le_trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
    (mul_nonneg (by norm_num) h.2.2.1.le)))
  rw [Nat.cast_succ,add_mul,one_mul,add_comm]
  exact add_le_add le_rfl (by norm_num [initialCost])
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
