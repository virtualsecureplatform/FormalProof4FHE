module
public import FormalProof4FHE.TFHE.PBSDoubleViewShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 8192

theorem schur {α : Type} [Fintype α] (D : α → ℝ)
    (K : α → α → ℝ) (c : ℝ) (hp : ∀ u v, 0 ≤ K u v)
    (h₁ : ∀ u, (𝔼 v, K u v) ≤ c) (h₂ : ∀ v, (𝔼 u, K u v) ≤ c) :
    (𝔼 u, 𝔼 v, D u * (D v * K u v)) ≤ (𝔼 u, D u ^ 2) * c := by
  let L (u v) := D u^2 * K u v
  let H (u v) := D v^2 * K u v
  have hl : (𝔼 u, 𝔼 v, L u v) ≤ (𝔼 u, D u ^ 2) * c := by
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun u _ => ?_
    unfold L
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (h₁ _) (sq_nonneg _)
  have hr : (𝔼 u, 𝔼 v, H u v) ≤ (𝔼 u, D u ^ 2) * c := by
    rw [Finset.expect_comm,Finset.expect_mul]
    refine Finset.expect_le_expect fun v _ => ?_
    unfold H
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (h₂ _) (sq_nonneg _)
  refine le_trans (b := ((𝔼 u, 𝔼 v, L u v)+(𝔼 u, 𝔼 v, H u v))/2) ?_
    (by linarith only [hl,hr])
  simp only [←Finset.expect_add_distrib,div_eq_mul_inv,Finset.expect_mul]
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => ?_
  unfold L H
  linarith only [mul_nonneg (sq_nonneg (D u-D v)) (hp u v)]

def allowance (x z : Space) := 𝔼 d, 𝔼 e, table (x+widen d) (z+widen e)

variable {α : Type} [Fintype α]

theorem billed (f : α → Space) :
    (𝔼 u, 𝔼 v, allowance (f u) (f v)) ≤ norm2 f * (1/2^2594) := by
  refine le_trans (le_of_eq ?_) (schur (density f) table _ pos row column)
  simp only [← Finset.mul_expect]
  rw [density,Smooth.change (blur f) (fun u => 𝔼 v, weight (blur f) v * table u v)]
  simp only [Smooth.change]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro u _
  unfold allowance
  rw [Finset.expect_comm]
  simp only [Finset.expect_product,blur]

theorem area_bound (F : RingTape → α → Space) (h : Light F) :
    (𝔼 R, 𝔼 u, 𝔼 v, allowance (F R u) (F R v)) ≤ 1/2^2578 := by
  refine (Finset.expect_le_expect fun R _ => billed (F R)).trans ?_
  rw [← Finset.expect_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 1/2^2594)).trans (by norm_num)
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
