module
public import FormalProof4FHE.TFHE.PBSDyadicShift
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
/-- The interval accommodates the one coarse mask displacement at
startup, including the already reserved half unit in its log moment. -/
structure Rate where
  value : ℕ
  positive : 0 < value
  maximum : value ≤ 14000

def tilt (u : Rate) : ℝ := u.value
def maskUnit (u : Rate) := tilt u * 32 / (31*2^32)
def bodyUnit (u : Rate) := tilt u * 32 / 2^32
def maskCost (u : Rate) := price (maskUnit u) 8 26
def bodyCost (u : Rate) := price (bodyUnit u) 256 34

theorem tilt_pos (u : Rate) : 0 < tilt u := Nat.cast_pos.mpr u.positive
theorem mask_pos (u : Rate) : 0 < maskUnit u := by
  have h := tilt_pos u
  unfold maskUnit
  positivity

theorem body_pos (u : Rate) : 0 < bodyUnit u := by
  have h := tilt_pos u
  unfold bodyUnit
  positivity

theorem mask_positive (u : Rate) : 0 < maskCost u := by
  have hx := mask_pos u
  unfold maskCost price
  norm_num
  positivity

theorem body_positive (u : Rate) : 0 < bodyCost u := by
  have hx := body_pos u
  unfold bodyCost price
  norm_num
  positivity

theorem extra (u : Rate) (a : ℝ) (h : a ≤ 1024) :
    a * price (maskUnit u) 8 98 ≤ a * maskCost u + 1/2 := by
  have h₁ := mul_le_mul_of_nonneg_left h (mask_pos u).le
  have h₂ : maskUnit u ≤ 14000 * 32 / (31*2^32) := by
    unfold maskUnit tilt
    gcongr
    exact_mod_cast u.maximum
  unfold maskCost price
  linarith only [h₁,h₂]
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
