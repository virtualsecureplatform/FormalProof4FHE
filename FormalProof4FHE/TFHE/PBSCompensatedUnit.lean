module
public import FormalProof4FHE.TFHE.PBSCompensatedRate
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
def allowance : ℝ := 119/40 + centerEnergy/931000
def unitCost (u : Rate) (d : ℝ) := price (maskUnit u) 8 d + 1/2^50
def maskCost (u : Rate) := unitCost u (2*allowance)

def exponent (u : Rate) (w : Poly) := weight w * maskCost u
def slope (u : Rate) (w : Poly) := weight w * (4*maskUnit u/931000)

variable (u : Rate) (w : Poly)

theorem weight_nonneg : 0 ≤ weight w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem unit_pos {d : ℝ} (hd : 0 ≤ d) : 0 < unitCost u d := by
  have hx := mask_pos u
  unfold unitCost price
  norm_num
  positivity

theorem positive : 0 < maskCost u :=
  unit_pos _ (by norm_num [allowance,centerEnergy])

theorem nonnegative : 0 ≤ exponent u w :=
  mul_nonneg (weight_nonneg _) (positive _).le

theorem slope_nonneg : 0 ≤ slope u w :=
  mul_nonneg (weight_nonneg _) (by have := mask_pos u;positivity)

theorem slope_small (hw : ∀ j, |w j| ≤ 1) : slope u w ≤ 1/(384*147456) := by
  have hu := Margin.unit_upper u
  unfold slope
  refine le_trans (b := (1024:ℝ)*(4*(14000*32/(31*2^32))/931000)) ?_ (by norm_num)
  have hx := mask_pos u
  gcongr
  exact Margin.weight_le w hw

theorem affine (a : AddressData stock) (i : RoundIdx) (v : Stored) :
    weight w * unitCost u (span a i v) ≤
      exponent u w + slope u w * surplus a i v := by
  have he : ((span a i v):ℝ) ≤ 2*(119/40 + digitSize a i v/931000) := by
    unfold span
    push_cast
    exact mul_le_mul_of_nonneg_left (envelope_le _) (by norm_num)
  have hc := mul_le_mul_of_nonneg_left he (mul_nonneg (weight_nonneg w) (mask_pos u).le)
  unfold unitCost exponent maskCost slope surplus allowance
  unfold unitCost price
  linarith only [hc]

theorem affine_nonneg (a : AddressData stock) (i : RoundIdx) (v : Stored) :
    0 ≤ exponent u w + slope u w * surplus a i v :=
  (mul_nonneg (weight_nonneg _) (unit_pos _ (by unfold span; positivity)).le).trans
    (affine u w a i v)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
