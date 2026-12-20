module
public import FormalProof4FHE.TFHE.PBSPairSize
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem menu_mass (f : α → β) (A : Finset β) :
    (𝔼 u, flag (f u ∈ A)) = ∑ z ∈ A, mass f z := by
  rw [push f (fun z => flag (z ∈ A))]
  simp only [flag,mul_ite,mul_one,mul_zero,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem menu_le (f : α → β) (A : Finset β) :
    (𝔼 u, flag (f u ∈ A))^2 ≤ energy f * A.card := by
  rw [menu_mass]
  have hq := Finset.sum_mul_sq_le_sq_mul_sq A (mass f) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hq
  refine hq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
