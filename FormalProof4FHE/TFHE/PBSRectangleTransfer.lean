module
public import FormalProof4FHE.TFHE.PBSRectangleLift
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
variable (f : α → Space) (g : β → Space)

def image := Prod.map (Prod.map (blur f) (blur f)) (Prod.map (blur g) (blur g))

def mass := 𝔼 x, 𝔼 x', 𝔼 y, 𝔼 y', flag (rect (f x) (f x') (g y) (g y'))

theorem bigger : mass f g ≤ 𝔼 a, flag (possible (image f g a).1 (image f g a).2) := by
  unfold mass
  simp only [pair_avg,image,Prod.map_apply,blur]
  apply Finset.expect_le_expect
  intro x _
  apply Finset.le_expect Finset.univ_nonempty
  intro d _
  apply Finset.expect_le_expect
  intro x' _
  apply Finset.le_expect Finset.univ_nonempty
  intro d' _
  apply Finset.expect_le_expect
  intro y _
  apply Finset.le_expect Finset.univ_nonempty
  intro e _
  apply Finset.expect_le_expect
  intro y' _
  apply Finset.le_expect Finset.univ_nonempty
  exact fun e' _ => monoFlag fun h => Rectangle.cover _ _ _ _ h d d' e e'

set_option exponentiation.threshold 4096 in
theorem mass_bound : mass f g ≤ norm2 f * norm2 g * (1/2^1296) := by
  have hp := norm_nonneg f
  have hq := norm_nonneg g
  apply le_of_sq_le_sq _ (by positivity)
  have ht := compare (image f g) (fun p => possible p.1 p.2)
  rw [pair_avg (fun p : Pair × Pair => flag (possible p.1 p.2)),image,
    pair_moment,pair_moment,pair_moment] at ht
  have h₀ : 0 ≤ mass f g :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
  refine (pow_le_pow_left₀ h₀ (bigger f g) 2).trans (ht.trans ?_)
  change (norm2 f * norm2 f) * (norm2 g * norm2 g) * _ ≤ _
  rw [mul_pow,mul_pow,←sq,←sq]
  exact mul_le_mul_of_nonneg_left (Rectangle.uniform.trans (by norm_num)) (by positivity)
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
