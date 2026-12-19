module
public import FormalProof4FHE.TFHE.PBSRectangleUniform
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
variable {α β : Type} [Fintype α] [Fintype β]
variable {γ δ : Type} [Fintype γ] [Fintype δ]

theorem pair_avg (f : α × β → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem pair_weight (f : α → γ) (g : β → δ) (x : γ × δ) :
    weight (Prod.map f g) x = weight f x.1 * weight g x.2 := by
  have hh (a b) : flag (Prod.map f g (a,b) = x) = flag (f a = x.1) * flag (g b = x.2) := by
    cases x
    simp only [Prod.map_apply,Prod.mk.injEq,flag]
    split_ifs <;> simp_all
  simp only [Smooth.weight,Fintype.card_prod,Nat.cast_mul,pair_avg (α := α) (β := β),hh,
    ← Finset.mul_expect,← Finset.expect_mul]
  ring

theorem pair_moment (f : α → γ) (g : β → δ) :
    (𝔼 x, weight (Prod.map f g) x ^ 2) =
      (𝔼 y, weight f y ^ 2) * (𝔼 z, weight g z ^ 2) := by
  rw [pair_avg]
  simp only [pair_weight,mul_pow,← Finset.mul_expect,← Finset.expect_mul]

theorem compare [Nonempty γ] (f : α → γ) (P : γ → Prop) :
    (𝔼 a, flag (P (f a))) ^ 2 ≤ (𝔼 x, weight f x ^ 2) * 𝔼 x, flag (P x) := by
  rw [←Smooth.change f (fun x => flag (P x))]
  refine (Smooth.cauchy _ _).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply Finset.expect_le_expect
  intro x _
  unfold flag
  split <;> norm_num
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
