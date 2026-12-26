module
public import FormalProof4FHE.TFHE.PBSAngleCountBoxes
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Smooth
variable {α δ : Type} [Fintype α] [Fintype δ]
    (F : RingTape → α × δ → Space) {c : ℝ}

theorem moment :
    (𝔼 R, 𝔼 x, weight (F R) x ^ 2) =
      (Fintype.card Space:ℝ) *
      𝔼 v, 𝔼 e, 𝔼 R, 𝔼 u, 𝔼 d, flag (F R (u,d) = F R (v,e)) := by
  simp only [second_moment,←Finset.mul_expect]
  apply congrArg (fun x : ℝ => (Fintype.card Space:ℝ) * x)
  have he (R) : (𝔼 u, 𝔼 v, flag (F R u = F R v)) =
      𝔼 v, 𝔼 u, flag (F R u = F R v) := by rw [Finset.expect_comm]
  simp_rw [he]
  rw [Finset.expect_comm]
  simp only [← Finset.univ_product_univ,Finset.expect_product]

theorem bound [Nonempty α] [Nonempty δ]
    (h : ∀ v e, (𝔼 R, 𝔼 u, 𝔼 d, flag (F R (u,d) = F R (v,e))) ≤ c) :
    (𝔼 R, 𝔼 x, weight (F R) x ^ 2) ≤ (Fintype.card Space:ℝ) * c := by
  rw [moment]
  exact mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty fun v _ =>
    Finset.expect_le Finset.univ_nonempty fun e _ => h v e) (by positivity)

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
