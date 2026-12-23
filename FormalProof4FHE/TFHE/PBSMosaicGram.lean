module
public import FormalProof4FHE.TFHE.PBSMosaicNorm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
variable {α β : Type} [Fintype α] [Fintype β]

theorem bilinear (f : α → Stamp) (g : β → Stamp) :
    (𝔼 u, 𝔼 v, kernel (f u) (g v)) =
      ∑ z, (𝔼 u, feature (f u) z) * 𝔼 v, feature (g v) z := by
  simp only [kernel,Finset.expect_sum_comm,←Finset.mul_expect,←Finset.expect_mul]

theorem gram (f : α → Stamp) (g : β → Stamp) (a : Stamp) :
    2 * (𝔼 u, 𝔼 v, kernel (f u) (g v + a)) ≤
      (𝔼 u, 𝔼 v, kernel (f u) (f v)) + 𝔼 u, 𝔼 v, kernel (g u) (g v) := by
  have ht : (𝔼 u, 𝔼 v, kernel (g u) (g v)) =
      (𝔼 u, 𝔼 v, kernel (g u + a) (g v + a)) := by simp only [shift]
  rw [ht,bilinear f (fun v => g v + a),bilinear f f,
    bilinear (fun u => g u + a) (fun v => g v + a),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  nlinarith only [sq_nonneg ((𝔼 u, feature (f u) z) - 𝔼 v, feature (g v + a) z)]
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
