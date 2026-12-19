module
public import FormalProof4FHE.TFHE.PBSSlopeSlice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
def factorPrice : ℝ := 6610292 * (306688 / 4294967296)^2

theorem marginal (X Y : Word → Word)
    (h : ∀ d p i j, matchesAt d p (X i) (Y i) → matchesAt d p (X j) (Y j) → i = j) :
    (𝔼 w, tax (X w) (Y w)) ≤ factorPrice := by
  have hp (d : Delta) (p : Limits) :
      (𝔼 w, flag (matchesAt d p (X w) (Y w))) ≤ 1/Fintype.card Word :=
    Five.unique_bound _ (h d p)
  have he (d : Delta) :
      (𝔼 w, amount d (X w) (Y w)) ≤ (height 6 d.val:ℝ) * (306688 / 4294967296)^2 := by
    simp only [amount,← Finset.mul_expect,Finset.expect_sum_comm,← Finset.expect_mul]
    refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hp d p) (by positivity : (0:ℝ) ≤ 1/Fintype.card Word)) ?_)
        (by positivity)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num [Limits,Span,Word]
  simp only [tax,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun d _ => he d).trans ?_
  rw [←Finset.sum_mul,←Nat.cast_sum]
  unfold factorPrice
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast number

theorem row (x : Word) : (𝔼 y, tax x y) ≤ factorPrice := by
  apply marginal (fun _ => x) id
  intro d p i j hi hj
  apply Fin.ext
  have he := Int.ModEq.trans hi (Int.ModEq.symm hj)
  norm_num [Int.ModEq] at he
  omega

theorem column (y : Word) : (𝔼 x, tax x y) ≤ factorPrice := by
  apply marginal id (fun _ => y)
  intro d p i j hi hj
  apply Fin.ext
  have he := Int.ModEq.trans hi (Int.ModEq.symm hj)
  norm_num [Int.ModEq] at he
  omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
