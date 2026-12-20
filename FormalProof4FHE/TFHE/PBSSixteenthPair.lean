module
public import FormalProof4FHE.TFHE.PBSSixteenthRoot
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

theorem lower_fee (a : Z) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ ‖chi a-1‖) :
    fee a ≤ (1/(7/8 + 2*x))^3 :=
  fee_bound _ _ (by positivity) (le_trans (by linarith only [hu]) (le_max_right _ _))

def both (a : Z) := fee a + fee (a+HalfWave.half)

theorem two_fee (a : Z) (x y : ℝ) (hx : 0 ≤ x)
    (h : y ≤ ‖chi (a+a)-1‖)
    (hc : ∀ {u v : ℝ}, 0 ≤ u → u^2+v^2=4 → y ≤ u*v → x ≤ u) :
    both a ≤ (1/(7/8+2*x))^3 + (10/37)^3 := by
  obtain ⟨he,hp⟩ := pair a
  have hu := h.trans_eq hp.symm
  unfold both
  rcases le_total 2 (‖chi a-1‖^2) with ha|ha
  · rw [add_comm]
    exact add_le_add (lower_fee _ x hx
      (hc (norm_nonneg _) (by linarith only [he]) (hu.trans_eq (mul_comm _ _))))
      (Eighth.narrow a ha)
  exact add_le_add (lower_fee _ x hx (hc (norm_nonneg _) he hu))
    (Eighth.narrow _ (by linarith only [he,ha]))

theorem small_fee (a : Z) (h : 3/4 ≤ ‖chi (a+a)-1‖) :
    both a ≤ (8/13)^3 + (10/37)^3 :=
  (two_fee a (3/8) _ (by norm_num) h standard).trans (by norm_num)

theorem large_fee (a : Z) (h : 7/4 ≤ ‖chi (a+a)-1‖) :
    both a ≤ (8/23)^3 + (10/37)^3 :=
  (two_fee a 1 _ (by norm_num) h lift).trans (by norm_num)
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
