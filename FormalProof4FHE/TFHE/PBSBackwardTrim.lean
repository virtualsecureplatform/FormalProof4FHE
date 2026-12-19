module
public import FormalProof4FHE.TFHE.PBSBackwardSecond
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

def tail (n : ℕ) (k : K) (z : Z) :=
  ¬B k z ∧ reach T B A n k z

theorem shift (g : ℕ) :
    drift μ T B A (reach T B A (g+1)) =
      drift μ T B A B + drift μ T B A (tail T B A (g+1)) := by
  have he (k z) : flag (reach T B A (g+1) k z) =
      flag (B k z) + flag (tail T B A (g+1) k z) := by
    by_cases h : B k z <;> simp [tail,reach,h]
  simp only [drift,average,he,mul_add,Finset.expect_add_distrib,Finset.sum_add_distrib]

theorem miss (n : ℕ) :
    mass μ (layer T B A n) ≤ mass μ B + mass μ (layer T B A 1) +
      drift μ T B A (tail T B A n) := by
  cases n with
  | zero =>
    have he : drift μ T B A (tail T B A 0) = 0 := by simp [tail,reach,drift,average]
    rw [he,add_zero,layer]
    exact le_add_of_nonneg_right (mass_nonneg _ _)
  | succ n =>
    rw [first_hit,shift,add_assoc (mass μ B) (mass μ _)]
    rw [drift_eq μ T B A B]
    have hp := mass_nonneg μ B
    change mass μ B + (mass μ (layer T B A 1) - mass μ B + _) ≤ _
    linarith only [hp]

def remainder (n : ℕ) :=
  average μ (fun k z => (degree T B A k z - 1) *
    discounted (fun i => flag (tail T B A i k z)) n)

theorem exclude (n : ℕ) :
    remainder μ T B A n =
      discounted (fun i => drift μ T B A (tail T B A i)) n := by
  simp only [remainder,average,discounted,drift,Finset.mul_sum,← mul_assoc,
    Finset.expect_sum_comm,← Finset.expect_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem trimmed (n : ℕ) :
    cost μ T B A n ≤ harmonic n * (mass μ B + mass μ (layer T B A 1)) +
      remainder μ T B A n := by
  rw [exclude,←optimal]
  simp only [cost,discounted,←Finset.sum_add_distrib,←add_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (miss μ T B A i) (positive i).le
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
