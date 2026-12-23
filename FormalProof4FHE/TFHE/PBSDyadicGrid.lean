module
public import FormalProof4FHE.TFHE.PBSInteriorAddress
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
/-- The centered exponential sum on the consecutive integers below n. -/
def total (x : ℝ) (n : ℕ) :=
  ∑ k : Fin n, Real.exp (x*((k.val:ℝ) - ((n:ℝ)-1)/2))

theorem halve (x : ℝ) (n : ℕ) :
    total x (n+n) = 2 * Real.cosh (x*n/2) * total x n := by
  let f := fun k : Fin n => Real.exp (x*((k.val:ℝ) - ((n:ℝ)-1)/2))
  have h (k : Fin n) :
      Real.exp (x*(((Fin.castAdd n k).val:ℝ) - ((↑(n+n):ℝ)-1)/2)) =
        Real.exp (-(x*n/2)) * f k := by
    unfold f
    rw [←Real.exp_add,Fin.val_castAdd,Nat.cast_add]
    ring_nf
  have g (k : Fin n) :
      Real.exp (x*(((Fin.natAdd n k).val:ℝ) - ((↑(n+n):ℝ)-1)/2)) =
        Real.exp (x*n/2) * f k := by
    unfold f
    rw [←Real.exp_add,Fin.val_natAdd,Nat.cast_add,Nat.cast_add]
    ring_nf
  unfold total
  rw [Fin.sum_univ_add]
  simp only [h,g,← Finset.mul_sum]
  rw [Real.cosh_eq]
  unfold f
  ring

theorem doubled (x : ℝ) (n : ℕ)
    (h : total x n ≤ n * Real.exp (x^2 * ((n:ℝ)^2-1)/24)) :
    total x (n+n) ≤ ((n+n:ℕ):ℝ) * Real.exp (x^2 * (((n+n:ℕ):ℝ)^2-1)/24) := by
  rw [halve]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num : (0:ℝ) ≤ 2))
    h (by unfold total;positivity) (by positivity)).trans_eq ?_
  rw [Nat.cast_add,show x^2*((n+n:ℝ)^2-1)/24 =
    (x*n/2)^2/2 + x^2*((n:ℝ)^2-1)/24 by ring, Real.exp_add]
  ring

theorem power (x : ℝ) (k : ℕ) :
    total x (2^k) ≤ ((2^k:ℕ):ℝ) * Real.exp (x^2 * (((2^k:ℕ):ℝ)^2-1)/24) := by
  induction k with
  | zero => norm_num [total]
  | succ k ih =>
    rw [pow_succ,mul_two]
    exact doubled x _ ih

theorem centered (x : ℝ) (k : ℕ) :
    (𝔼 i : Fin (2^k), Real.exp (x*((i.val:ℝ)-(((2^k:ℕ):ℝ)-1)/2))) ≤
      Real.exp (x^2 * (((2^k:ℕ):ℝ)^2-1)/24) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀ (by positivity),mul_comm]
  exact power x k
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
