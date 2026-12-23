module
public import FormalProof4FHE.TFHE.PBSLettersAny
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Eighth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

theorem pair (a : Z) :
    ‖chi a - 1‖^2 + ‖chi (a+HalfWave.half)-1‖^2 = 4 ∧
    ‖chi a - 1‖ * ‖chi (a+HalfWave.half)-1‖ = ‖chi (a+a)-1‖ := by
  have he : chi (a+HalfWave.half)-1 = -(chi a+1) := by
    rw [Harmonic.add,HalfWave.amplitude]
    ring
  rw [he,norm_neg]
  constructor
  · have hi := parallelogram_law_with_norm ℂ (chi a) 1
    rw [Harmonic.unit,norm_one] at hi
    linarith only [hi]
  rw [← norm_mul,Harmonic.add]
  apply congrArg norm
  ring

theorem small {u v : ℝ} (hu : 0 ≤ u) (he : u^2 + v^2 = 4) (hh : 113/80 ≤ u*v) :
    3/4 ≤ u := by
  by_contra! h
  have hs : u^2 ≤ 9/16 := by nlinarith only [hu,h]
  have hx := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 4-9/16-u^2 by linarith only [hs])
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 113/80) hh 2
  nlinarith only [hx,hl,congrArg (fun a : ℝ => a*u^2) he]
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
