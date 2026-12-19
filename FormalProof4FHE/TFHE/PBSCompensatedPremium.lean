module
public import FormalProof4FHE.TFHE.PBSCompensatedBounds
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
open Tilt (drift binary)
variable (u : Pair) (g : ℝ)

theorem translate (x : BinaryKey) :
    quadratic u*(lowWeight x:ℝ)^2 + linear u g*lowWeight x =
      quadratic u*(315+offset u g+drift x)^2 - quadratic u*(offset u g)^2 := by
  have hw : drift x = (lowWeight x:ℝ) - 315 := by
    change (lowWeight x:ℝ) - (stock.n:ℝ)/2 = _
    rw [show (stock.n:ℝ)/2 = 315 by norm_num [stock,tfhepp]]
  have he : 2*quadratic u*offset u g = linear u g := by
    unfold offset
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) (quadratic_pos u)).ne'
  rw [hw]
  linarith only [congrArg (fun t => (lowWeight x:ℝ) * t) he]

theorem prefix_mean :
    (𝔼 x : BinaryKey, Real.exp (quadratic u*(lowWeight x:ℝ)^2 + linear u g*lowWeight x + fixedCost g)) ≤
      Real.exp (premium u g) := by
  rw [premium, Real.exp_add]
  simp only [translate, Real.exp_add,Real.exp_sub,← Finset.expect_mul,← Finset.expect_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (binary (quadratic u) (quadratic_pos u).le 630 (quadratic_lt u) _)
    (Real.exp_pos _).le) (by positivity)

theorem joint_mean :
    (𝔼 k : Secret, Real.exp (weighted u (secret k) g)) ≤ Real.exp (premium u g) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.expect_le_expect fun x _ => suffix_mean u g x).trans (prefix_mean u g)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
