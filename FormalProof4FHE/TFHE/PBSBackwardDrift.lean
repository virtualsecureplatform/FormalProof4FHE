module
public import FormalProof4FHE.TFHE.PBSBackwardDegree
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
variable {K Z : Type} [Fintype K] [MeasurableSpace K] [Fintype Z]
  (μ : Measure K) (T : K → Z → Z) (B A : K → Z → Prop)

theorem unfold_mass (n : ℕ) :
    mass μ (reach T B A (n+1)) =
      mass μ (reach T B A n) + mass μ (layer T B A n) := by
  simp only [mass,average,together,Finset.expect_add_distrib,mul_add,Finset.sum_add_distrib]

theorem decompose (n : ℕ) :
    mass μ (reach T B A (n+1)) =
      mass μ B + mass μ (move T B A (reach T B A n)) := by
  simp only [mass,average,start,Finset.expect_add_distrib,mul_add,Finset.sum_add_distrib]

/-- The cost of a first hit exactly n moves away is the original cost
plus a single signed count over states reaching the danger set sooner. -/
theorem first_hit (n : ℕ) :
    mass μ (layer T B A n) = mass μ B + drift μ T B A (reach T B A n) := by
  have h := (unfold_mass μ T B A n).symm.trans (decompose μ T B A n)
  rw [drift_eq]
  linarith only [h]

theorem by_layer (n : ℕ) :
    mass μ (reach T B A n) = ∑ i ∈ Finset.range n, mass μ (layer T B A i) := by
  induction n with
  | zero => simp [mass,average,reach]
  | succ n ih =>
    rw [Finset.sum_range_succ,unfold_mass,ih]

theorem expansion (n : ℕ) :
    mass μ (reach T B A n) = n * mass μ B +
      ∑ i ∈ Finset.range n, drift μ T B A (reach T B A i) := by
  rw [by_layer]
  simp only [first_hit,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
