module
public import FormalProof4FHE.TFHE.PBSRevisitNumbers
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

/-- Only states in the reverse search beyond the first m layers. -/
def part (m n : ℕ) (k : K) (z : Z) :=
  ¬reach T B A m k z ∧ reach T B A n k z

omit [Fintype Z] [Fintype K] [MeasurableSpace K] in
theorem nested {m n : ℕ} (h : m ≤ n) (k : K) (z : Z) :
    reach T B A m k z → reach T B A n k z := by
  rw [Backward.hit,Backward.hit]
  exact fun ⟨j,hj,he⟩ => ⟨j,hj.trans_le h,he⟩

theorem shifted {m n : ℕ} (h : m ≤ n) :
    mass μ (layer T B A n) = mass μ (layer T B A m) + drift μ T B A (part T B A m n) := by
  have he (k z) : flag (reach T B A n k z) =
      flag (reach T B A m k z) + flag (part T B A m n k z) := by
    by_cases hx : reach T B A m k z
    · simp [part,hx,nested T B A h k z hx]
    simp [part,hx]
  rw [first_hit,first_hit,add_assoc]
  simp only [drift,Backward.average,he,mul_add,Finset.expect_add_distrib,Finset.sum_add_distrib]

theorem charge (m n : ℕ) :
    mass μ (layer T B A n) ≤
      mass μ (reach T B A (m+1)) + drift μ T B A (part T B A m n) := by
  have hl (j : ℕ) (hj : j ≤ m) : mass μ (layer T B A j) ≤ mass μ (reach T B A (m+1)) := by
    rw [by_layer]
    exact Finset.single_le_sum (f := fun i => mass μ (layer T B A i))
      (fun i _ => mass_nonneg _ _) (Finset.mem_range.mpr (by omega : j < m+1))
  by_cases h : m ≤ n
  · rw [shifted μ T B A h]
    exact add_le_add (hl m le_rfl) le_rfl
  have hz (k z) : ¬part T B A m n k z :=
    fun he => he.1 (nested T B A (le_of_not_ge h) k z he.2)
  have he : drift μ T B A (part T B A m n) = 0 := by
    simp [drift,Backward.average,hz]
  rw [he,add_zero]
  exact hl n (by omega)
end Circuit.Beyond
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
