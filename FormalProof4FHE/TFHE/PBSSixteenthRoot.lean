module
public import FormalProof4FHE.TFHE.PBSOctSumBatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000
open Eighth (pair fee fee_bound)

theorem square (a : Z) (h : a+a = HalfWave.half) : ‖chi a-1‖^2 = 2 := by
  have hu : chi a * chi a = -1 := by rw [←Harmonic.add,h,HalfWave.amplitude]
  have he : (chi a - 1)^2 = -2 * chi a := by
    linear_combination hu
  rw [←norm_pow,he,norm_mul,norm_neg,Harmonic.unit]
  norm_num

theorem large {x y : ℝ} (hx : 0 ≤ x) (he : x^2+y^2=4) (hp : (x*y)^2=2) (h : 2 ≤ x^2) :
    7/4 ≤ x := by
  by_contra! hh
  have hl : x^2 ≤ 49/16 := by nlinarith only [hh,hx]
  have hu := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)
  nlinarith only [hu,h,congrArg (fun z : ℝ => x^2*z) he,hp]

theorem lift {x y : ℝ} (hx : 0 ≤ x) (he : x^2+y^2=4) (hp : 7/4 ≤ x*y) :
    1 ≤ x := by
  by_contra! hh
  have hl : x^2 ≤ 1 := by nlinarith only [hh,hx]
  have hu := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3-x^2 by linarith only [hl])
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/4) hp 2
  nlinarith only [hu,congrArg (fun z : ℝ => x^2*z) he,hh']

theorem standard {x y : ℝ} (hx : 0 ≤ x) (he : x^2+y^2=4) (hp : 3/4 ≤ x*y) :
    3/8 ≤ x := by
  have hh : y ≤ 2 := by nlinarith only [he,sq_nonneg x]
  nlinarith only [hp,mul_le_mul_of_nonneg_left hh hx]
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
