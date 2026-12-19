module
public import FormalProof4FHE.TFHE.PBSBackwardWalk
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

/-- Number of allowed predecessors that have not themselves failed.
The count, the transition and every test depend on the very same key. -/
def degree (k : K) (y : Z) :=
  ∑ x, flag ((A k x ∧ ¬B k x) ∧ T k x = y)

omit [Fintype K] [MeasurableSpace K] in
theorem degree_nonneg (k : K) (y : Z) : 0 ≤ degree T B A k y :=
  Finset.sum_nonneg fun _ _ => flag_nonneg _

omit [Fintype K] [MeasurableSpace K] in
theorem count (k : K) (S : K → Z → Prop) :
    (𝔼 x, flag (move T B A S k x)) = 𝔼 y, degree T B A k y * flag (S k y) := by
  classical
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [degree,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (T k x)]
  · by_cases h : A k x ∧ ¬ B k x
    · rw [flag_true (And.intro h rfl),one_mul]
      simp [move,h.1,h.2]
    have he : ¬move T B A S k x := fun he => h he.1
    rw [flag_false he,flag_false (fun ha => h ha.1),zero_mul]
  · exact fun y _ hy => by rw [flag_false (fun h => hy h.2.symm),zero_mul]
  simp

def average (f : K → Z → ℝ) := ∑ k, μ.real {k} * (𝔼 z, f k z)
def mass (P : K → Z → Prop) := average μ (fun k z => flag (P k z))

theorem mass_nonneg (P : K → Z → Prop) : 0 ≤ mass μ P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg
    (Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem from_keys [MeasurableSingletonClass K] [IsProbabilityMeasure μ]
    (S : K → Z → Prop) : mass μ S = 𝔼 z, μ.real {k | S k z} :=
  (Merge.exchange μ S).symm

/-- Signed excess of incoming edges over vertices on the given test. -/
def drift (S : K → Z → Prop) :=
  average μ (fun k y => (degree T B A k y - 1) * flag (S k y))

theorem drift_eq (S : K → Z → Prop) :
    drift μ T B A S = mass μ (move T B A S) - mass μ S := by
  simp only [drift,mass,average,count,sub_mul,one_mul,Finset.expect_sub_distrib,
    mul_sub,Finset.sum_sub_distrib]
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
