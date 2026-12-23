module
public import FormalProof4FHE.TFHE.PBSMarginScatter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
variable (u : Rate) (w : Poly)

theorem unit_upper : maskUnit u ≤ 14000*32/(31*2^32) := by
  unfold maskUnit tilt
  gcongr
  exact_mod_cast u.maximum

def weight (w : Poly) := ∑ j, |(w j:ℝ)|

theorem weight_le (hw : ∀ j, |w j| ≤ 1) : weight w ≤ 1024 := by
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => by exact_mod_cast hw i)).trans ?_
  simp [Index]

theorem weight_positive (hw : w ≠ 0) : 1 ≤ weight w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have he : 1 ≤ |w i| := by have ht := abs_pos.mpr (show w i ≠ 0 from hi);omega
  exact (show (1:ℝ) ≤ |(w i:ℝ)| by exact_mod_cast he).trans
    (Finset.single_le_sum (f := fun j => |(w j:ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem extreme (hw : ∀ j, |w j| ≤ 1) (a : Poly) :
    Real.exp ((maskUnit u*262144)*Primitive.score w a) ≤ 2^42 := by
  have hx : Primitive.score w a ≤ weight w * 8192/262144 := by
    rw [Primitive.score,weight,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h : |(roundingError (a i) 14:ℝ)| ≤ 8192 := by
      simpa only [show halfStep 14 = 8192 by decide +kernel,Nat.cast_ofNat]
        using roundingError_le (a i) 14
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow]
  have hu := mask_pos u
  refine le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) ?_
  have h := mul_le_mul_of_nonneg_left (weight_le w hw) hu.le
  push_cast
  linarith only [Real.log_two_gt_d9,unit_upper u,h]
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
