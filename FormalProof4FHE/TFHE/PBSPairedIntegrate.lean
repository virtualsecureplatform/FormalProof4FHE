module
public import FormalProof4FHE.TFHE.PBSPairedUnit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
variable {K : Type} [Fintype K] [MeasurableSpace K]
  (μ : Measure K)
  (p x y z : K → ℝ)

theorem integrate {a b c u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ u)
    (hx : ∑ k, μ.real {k} * x k ≤ a)
    (hy : ∑ k, μ.real {k} * y k ≤ b)
    (hz : ∑ k, μ.real {k} * z k ≤ c)
    (h : ∀ k, p k ≤ u * (x k/a+y k/b+z k/c) / 3) :
    ∑ k, μ.real {k} * p k ≤ u := by
  have he (k : K) : μ.real {k} * p k ≤ (u/3) *
      (μ.real {k}*x k/a + μ.real {k}*y k/b + μ.real {k}*z k/c) :=
    (mul_le_mul_of_nonneg_left (h k) measureReal_nonneg).trans_eq (by ring)
  refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_div,←Finset.sum_div,←Finset.sum_div]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ((div_le_one ha).mpr hx)
      ((div_le_one hb).mpr hy)) ((div_le_one hc).mpr hz)) (by positivity : 0 ≤ u/3)).trans_eq (by ring)
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
