module
public import FormalProof4FHE.TFHE.PBSEighthRoot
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

def fee (a : Z) := (gain a)⁻¹ ^ 3

theorem fee_bound (a : Z) (b : ℝ) (hb : 0 < b) (h : b ≤ gain a) :
    fee a ≤ (1/b)^3 := by
  rw [fee,←one_div]
  exact pow_le_pow_left₀ (by have := Quarter.gain_pos a; positivity)
    (one_div_le_one_div_of_le hb h) 3

theorem broad (a : Z) (ha : 3/4 ≤ ‖chi a - 1‖) : fee a ≤ (8/19)^3 := by
  refine (fee_bound a (19/8) (by norm_num) ?_).trans_eq (by norm_num)
  exact le_trans (by linarith only [ha]) (le_max_right _ _)

theorem narrow (a : Z) (ha : 2 ≤ ‖chi a - 1‖^2) : fee a ≤ (10/37)^3 := by
  refine (fee_bound a (37/10) (by norm_num) ?_).trans_eq (by norm_num)
  exact le_trans (by nlinarith only [ha,norm_nonneg (chi a-1)]) (le_max_right _ _)

theorem odd_pair (a : Z) (ha : low (a+a)) (hn : a+a ≠ 0) :
    fee a + fee (a+HalfWave.half) ≤ (8/19)^3 + (10/37)^3 := by
  obtain ⟨he,hp⟩ := pair a
  have hu := (Quarter.amplitude _ ha hn).trans_eq hp.symm
  rcases le_total 2 (‖chi a - 1‖^2) with h|h
  · rw [add_comm]
    exact add_le_add (broad _ (small (norm_nonneg _) (by linarith only [he])
      (hu.trans_eq (mul_comm _ _)))) (narrow a h)
  exact add_le_add (broad _ (small (norm_nonneg _) he hu)) (narrow _ (by linarith only [he,h]))
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
