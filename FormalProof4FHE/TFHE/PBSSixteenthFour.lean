module
public import FormalProof4FHE.TFHE.PBSSixteenthPair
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

def price : ℝ := (8/13)^3 + (8/23)^3 + 2*(10/37)^3

theorem four (a b : Z) (ha : a+a+(a+a)+(a+a+(a+a)) = HalfWave.half)
    (hb : b+b = a+a+HalfWave.half) : both a + both b ≤ price := by
  have hq := square _ ha
  obtain ⟨he,hp⟩ := pair (a+a)
  rw [← hb] at he hp
  have hm := congrArg (fun x : ℝ => x^2) hp
  have hv : (‖chi (a+a)-1‖ * ‖chi (b+b)-1‖)^2 = 2 := hm.trans hq
  have hh : 113/80 ≤ ‖chi (a+a)-1‖ * ‖chi (b+b)-1‖ := by
    rw [hp]
    nlinarith only [hq,norm_nonneg (chi (a+a+(a+a))-1)]
  have he' := (add_comm _ _).trans he
  unfold price
  rcases le_total 2 (‖chi (a+a)-1‖^2) with h|h
  · have hx := large_fee a (large (norm_nonneg _) he hv h)
    have hy := small_fee b (Eighth.small (norm_nonneg _) he' (hh.trans_eq (mul_comm _ _)))
    linarith only [hx,hy]
  have hx := small_fee a (Eighth.small (norm_nonneg _) he hh)
  have hy := large_fee b (large (norm_nonneg _) he' (by rw [mul_comm]; exact hv)
    (by linarith only [h,he]))
  linarith only [hx,hy]
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
