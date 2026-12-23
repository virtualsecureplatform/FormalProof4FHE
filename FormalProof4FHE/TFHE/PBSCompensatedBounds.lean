module
public import FormalProof4FHE.TFHE.PBSCompensatedWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
theorem alpha_pos (u : Pair) : 0 < α u :=
  mul_pos (fraction_pos _) (mul_pos (by norm_num) (positive _))

theorem alpha_bound (u : Pair) : α u ≤ 1/3000 := by
  refine le_trans ?_ (Margin.alpha_bound u.high)
  unfold α Margin.α
  refine (mul_le_of_le_one_left (mul_pos (by norm_num : (0:ℝ) < 31/32) (positive _)).le
    (fraction_lt _).le).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold maskCost unitCost Margin.maskCost price allowance centerEnergy
  linarith only [mask_pos u.high]

theorem quadratic_pos (u : Pair) : 0 < quadratic u := by
  have h := alpha_pos u
  unfold quadratic
  positivity

theorem quadratic_lt (u : Pair) : (↑(630:ℕ):ℝ)*quadratic u < 2 := by
  have h := alpha_bound u
  have h' := alpha_pos u
  refine lt_of_le_of_lt (b := (630:ℝ) * (1/3000+394*(1/3000)^2/8)) ?_ (by norm_num)
  rw [quadratic,Nat.cast_ofNat]
  gcongr
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
