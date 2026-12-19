module
public import FormalProof4FHE.TFHE.PBSMixedMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Tilt (drift binary)
variable (q : Dyadic.Rate) (g p r : ℝ)

theorem translate (x : BinaryKey) :
    Dyadic.quadratic q*(lowWeight x:ℝ)^2 + slope q g p r*lowWeight x =
      Dyadic.quadratic q*(315+offset q g p r+drift x)^2 - Dyadic.quadratic q*(offset q g p r)^2 := by
  have hw : drift x = (lowWeight x:ℝ) - 315 := by
    change (lowWeight x:ℝ) - (stock.n:ℝ)/2 = _
    rw [show (stock.n:ℝ)/2 = 315 by norm_num [stock,tfhepp]]
  have he : 2*Dyadic.quadratic q*offset q g p r = slope q g p r := by
    unfold offset
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) (Dyadic.quadratic_pos q)).ne'
  rw [hw]
  linarith only [congrArg (fun t => (lowWeight x:ℝ) * t) he]

theorem prefix_mean :
    (𝔼 x : BinaryKey, Real.exp (Dyadic.quadratic q*(lowWeight x:ℝ)^2 + slope q g p r*lowWeight x + constantPart g p r)) ≤
      Real.exp (premium q g p r) := by
  rw [premium, Real.exp_add]
  simp only [translate, Real.exp_add,Real.exp_sub,← Finset.expect_mul,← Finset.expect_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (binary (Dyadic.quadratic q) (Dyadic.quadratic_pos q).le 630 (Dyadic.quadratic_lt q) _)
    (Real.exp_pos _).le) (by positivity)

theorem joint_mean :
    (𝔼 k : Secret, Real.exp (exponent q g p r k)) ≤ Real.exp (premium q g p r) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.expect_le_expect fun x _ => suffix q g p r x).trans (prefix_mean q g p r)
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
