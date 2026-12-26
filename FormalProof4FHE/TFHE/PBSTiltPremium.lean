module
public import FormalProof4FHE.TFHE.PBSTiltSuffix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit

theorem translate (x : BinaryKey) :
    quadratic*(lowWeight x:ℝ)^2 + linear*lowWeight x =
      quadratic*(315+offset+drift x)^2 - quadratic*offset^2 := by
  have hw : drift x = (lowWeight x:ℝ) - 315 := by
    change (lowWeight x:ℝ) - (stock.n:ℝ)/2 = _
    rw [show (stock.n:ℝ)/2 = 315 by norm_num [stock,tfhepp]]
  have he : 2*quadratic*offset = linear := by norm_num [offset,linear,quadratic,α,β]
  rw [hw]
  linarith only [congrArg (fun t => (lowWeight x:ℝ) * t) he]

theorem prefix_mean :
    (𝔼 x : BinaryKey, Real.exp (quadratic*(lowWeight x:ℝ)^2 + linear*lowWeight x)) ≤
      Real.exp premium := by
  simp only [translate,Real.exp_sub,← Finset.expect_div]
  rw [premium,Real.exp_sub]
  exact div_le_div_of_nonneg_right
    (binary quadratic (by norm_num [quadratic,α]) 630 (by norm_num [quadratic,α]) _)
    (Real.exp_pos _).le

/-- Average over the *shared* secret. The square in the binary count
comes from its simultaneous appearance in both weights. -/
theorem joint_mean :
    (𝔼 k : Secret, Real.exp (charge (secret k))) ≤ Real.exp premium := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.expect_le_expect fun x _ => suffix_mean x).trans prefix_mean

def bill (d : ℕ) (z : ℝ) := z + 511*(2*Real.exp (premium - threshold d) + 9/2^63)

theorem mean_cost (d : ℕ) (z : ℝ) :
    (𝔼 k : Secret, cost d (secret k) z) ≤ bill d z := by
  simp only [cost,bill,Real.exp_sub,Finset.expect_add_distrib,Fintype.expect_const,
    ← Finset.mul_expect,← Finset.expect_div]
  gcongr
  exact joint_mean

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
