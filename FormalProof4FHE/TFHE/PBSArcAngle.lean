module
public import FormalProof4FHE.TFHE.PBSRotorSingle
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000

def radius (a : Z) := min a.val (65536-a.val)
def angle (a : Z) : ℚ := (314/100) * radius a / 65536

theorem chord (a : Z) :
    2 * Real.sin (Real.pi * radius a / 65536) ≤ ‖chi a - 1‖ := by
  have he : chi a = Complex.exp (Complex.I * ((2 * Real.pi * a.val / 65536 : ℝ) : ℂ)) := by
    rw [chi]
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*Real.pi*a.val/65536/2 = Real.pi*a.val/65536 by ring]
  refine le_trans ?_ (le_abs_self _)
  unfold radius
  rcases le_total a.val (65536-a.val) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.cast_sub (by omega)]
  rw [show Real.pi * ((65536:ℕ)- (a.val:ℝ)) / 65536 =
    Real.pi - Real.pi*a.val/65536 by push_cast; ring,Real.sin_pi_sub]

theorem sine (a : Z) :
    angle a - (angle a : ℝ)^3 / 6 ≤ Real.sin (Real.pi * radius a / 65536) := by
  have hx : 0 ≤ (angle a:ℝ) := by unfold angle; positivity
  have hh : (radius a:ℝ) ≤ 32768 := by exact_mod_cast (show radius a ≤ 32768 by unfold radius;omega)
  have hp : (314:ℝ)/100 ≤ Real.pi := by linarith only [Real.pi_gt_d2]
  refine (Real.sin_ge_sub_cube hx).trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hx,Real.pi_pos]) ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  unfold angle
  push_cast
  gcongr
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
