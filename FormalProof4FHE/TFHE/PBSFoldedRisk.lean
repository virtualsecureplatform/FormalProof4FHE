module
public import FormalProof4FHE.TFHE.PBSFoldedAvg
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option exponentiation.threshold 1024

def risk (g : ℕ) : ℝ := 1/2^80 + 209/28 * price (g-1)

theorem price_mono : Monotone price := by
  intro i j h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (Nat.sub_le_sub_left h _)) (by positivity)

theorem risk_mono : Monotone risk :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (price_mono (Nat.sub_le_sub_right h 1)) (by norm_num))

theorem basic (g : ℕ) : 1/2^80 ≤ risk g :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (positive _).le)

theorem geometric {g : ℕ} (hg : 1 ≤ g) (h : g ≤ 5516) :
    risk g + price g = risk (g+1) := by
  have he : price (g-1) = price g * (181/209) := by
    rw [price,price,show 5516-(g-1) = 5516-g+1 by omega,pow_succ (181/209:ℝ),mul_assoc]
  rw [risk,risk,Nat.add_sub_cancel,he]
  ring
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
