module
public import FormalProof4FHE.TFHE.PBSPairLaw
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

variable (f : α → β) (box : β → γ → Prop)
def score (w : γ) := ∑ z, mass f z ^ 2 * flag (box z w)

omit [Fintype γ] in
theorem positive (w : γ) : 0 ≤ score f box w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (flag_nonneg _)

omit [Fintype γ] in
theorem covered (a : α) (w : γ) (h : box (f a) w) :
    mass f (f a) ≤ Real.sqrt (score f box w) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (Finset.single_le_sum (f := fun z => mass f z ^ 2 * flag (box z w))
    (fun _ _ => mul_nonneg (sq_nonneg _) (flag_nonneg _)) (Finset.mem_univ (f a)))
  rw [flag_true h,mul_one]

theorem average {v : ℝ} (hv : ∀ z, (𝔼 w, flag (box z w)) ≤ v) :
    (𝔼 w, (Real.sqrt (score f box w))^2) ≤ energy f * v := by
  simp only [Real.sq_sqrt (positive f box _)]
  simp only [score,Finset.expect_sum_comm,
    ← Finset.mul_expect,energy,Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hv z) (sq_nonneg _)
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
