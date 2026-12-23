module
public import FormalProof4FHE.TFHE.PBSPreciseWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Tilt (drift binary)
variable (g : ℝ)

theorem translate (x : BinaryKey) :
    quadratic*(lowWeight x:ℝ)^2 + linear g*lowWeight x =
      quadratic*(315+offset g+drift x)^2 - quadratic*(offset g)^2 := by
  have hw : drift x = (lowWeight x:ℝ) - 315 := by
    change (lowWeight x:ℝ) - (stock.n:ℝ)/2 = _
    rw [show (stock.n:ℝ)/2 = 315 by norm_num [stock,tfhepp]]
  have he : 2*quadratic*offset g = linear g := by
    unfold offset
    exact mul_div_cancel₀ _ (by norm_num [quadratic,α,unitPrice])
  rw [hw]
  linarith only [congrArg (fun t => (lowWeight x:ℝ) * t) he]

theorem prefix_mean :
    (𝔼 x : BinaryKey, Real.exp (quadratic*(lowWeight x:ℝ)^2 + linear g*lowWeight x + fixedCost g)) ≤
      Real.exp (premium g) := by
  rw [premium, Real.exp_add]
  simp only [translate, Real.exp_add,Real.exp_sub,← Finset.expect_mul,← Finset.expect_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (binary quadratic (by norm_num [quadratic,α,unitPrice]) 630 (by norm_num [quadratic,α,unitPrice]) _)
    (Real.exp_pos _).le) (by positivity)

theorem joint_mean :
    (𝔼 k : Secret, Real.exp (weighted (secret k) g)) ≤ Real.exp (premium g) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.expect_le_expect fun x _ => suffix_mean g x).trans (prefix_mean g)

theorem zero_mean :
    (𝔼 k : Secret, Real.exp (charge (secret k))) ≤ Real.exp (premium 0) := by
  simpa only [weighted,zero_mul,add_zero] using joint_mean 0
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
