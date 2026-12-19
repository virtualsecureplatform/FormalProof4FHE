module
public import FormalProof4FHE.TFHE.PBSPairedAlgebra
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
theorem scale {p x y z a b c u : ℝ} (hu : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (ht : 0 ≤ u) (hr : a*b*c ≤ u^3)
    (h : p^2 ≤ x*y*z) : p ≤ u * (x/a + y/b + z/c) / 3 := by
  have hv : p^3 ≤ x*y*z := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) hu).trans h
  have hk : (x/a)*(y/b)*(z/c)*(a*b*c) = x*y*z := by field_simp
  have hw : p^3 ≤ ((x/a)*(y/b)*(z/c))*u^3 :=
    (hv.trans_eq hk.symm).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hd := cube (x/a) (y/b) (z/c) (by positivity) (by positivity) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  linarith only [hw,mul_le_mul_of_nonneg_right hd (pow_nonneg ht 3)]
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
