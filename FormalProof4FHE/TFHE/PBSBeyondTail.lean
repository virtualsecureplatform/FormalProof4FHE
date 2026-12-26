module
public import FormalProof4FHE.TFHE.PBSBeyondDrift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Beyond
open Triple.Dormant Backward
variable {K Z : Type} [Fintype K] [MeasurableSpace K] [Fintype Z]
  (μ : Measure K) (T : K → Z → Z) (B A : K → Z → Prop)

def remainder (m n : ℕ) :=
  Backward.average μ (fun k z => (degree T B A k z - 1) *
    discounted (fun i => flag (part T B A m i k z)) n)

theorem sum (m n : ℕ) :
    remainder μ T B A m n =
      discounted (fun i => drift μ T B A (part T B A m i)) n := by
  simp only [remainder,Backward.average,discounted,drift,Finset.mul_sum,← mul_assoc,
    Finset.expect_sum_comm,← Finset.expect_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem remove (m n : ℕ) :
    Backward.cost μ T B A n ≤ harmonic n * mass μ (reach T B A (m+1)) +
      remainder μ T B A m n := by
  rw [sum,←optimal]
  simp only [Backward.cost,discounted,←Finset.sum_add_distrib,←add_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (charge μ T B A m i) (Backward.positive i).le
end Circuit.Beyond
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
