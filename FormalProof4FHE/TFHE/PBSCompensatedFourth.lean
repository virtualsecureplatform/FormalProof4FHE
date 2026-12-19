module
public import FormalProof4FHE.TFHE.PBSCollapseSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
/-- Fourth moment of the normalized centered mask word. -/
theorem fourth_sum (n : ℕ) (c : ℝ) :
    30 * (∑ i ∈ Finset.range n, ((i:ℝ)-c)^4) =
      n * (((n:ℝ)-1)*(2*n-1)*(3*(n:ℝ)^2-3*n-1) -
        30*c*n*(n-1)^2 + 30*c^2*(n-1)*(2*n-1) - 60*c^3*(n-1)+30*c^4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem fourth : (𝔼 x, (powerOf x)^2) ≤ 200001/1000000 := by
  have ht := fourth_sum (2^32) (2^31)
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)-2^31)^4) (2^32)] at ht
  rw [Fintype.expect_eq_sum_div_card]
  simp only [powerOf,div_pow,← pow_mul,← Finset.sum_div,Word,Fintype.card_fin]
  norm_num at ht ⊢
  linarith only [ht]

theorem exp_bound (v : ℝ) (h : 0 ≤ v) (hu : v ≤ 2/5) :
    Real.exp v ≤ 1 + v + 59/100*v^2 := by
  have hx : |v| ≤ 1 := (abs_of_nonneg h).le.trans (hu.trans (by norm_num))
  have he := (abs_le.mp (Real.exp_bound hx (show (0:ℕ) < 5 by decide))).2
  rw [abs_of_nonneg h] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg v)
  have h₃ := mul_le_mul_of_nonneg_right hu (pow_nonneg h 3)
  have h₄ := mul_le_mul_of_nonneg_right hu (pow_nonneg h 4)
  linarith only [he,h₂,h₃,h₄,sq_nonneg v]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
