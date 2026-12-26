module
public import FormalProof4FHE.TFHE.PBSSlopeSpread
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)

def mixture (R : RingTape) (y : Space) := ∑ i, density (G i R) y

theorem positive (R : RingTape) (y : Space) : 0 ≤ mixture G R y :=
  Finset.sum_nonneg fun _ _ => weight_nonneg _ _

theorem integrate (R : RingTape) (P : Space → ℝ) :
    (∑ i, 𝔼 y, 𝔼 e, P (G i R y + widen e)) =
      𝔼 v, mixture G R v * P v := by
  simp only [mixture,Finset.sum_mul,Finset.expect_sum_comm,density,Smooth.change]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rfl

theorem moment_point (R : RingTape) (y : Space) :
    mixture G R y ^ 2 ≤ 2048 * ∑ i, density (G i R) y ^ 2 := by
  have h := Smooth.square (fun i => density (G i R) y)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Nat.cast_ofNat,div_pow,div_le_div_iff₀ (by norm_num) (by norm_num)] at h
  unfold mixture
  linarith only [h]

theorem moment (h : ∀ i, Light (G i)) :
    (𝔼 R, 𝔼 y, mixture G R y ^ 2) ≤ 2^38 := by
  refine (Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun y _ => moment_point G R y).trans ?_
  simp only [← Finset.mul_expect,Finset.expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i)
    (by norm_num : (0:ℝ) ≤ 2048)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
