module
public import FormalProof4FHE.TFHE.PBSArcAngle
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

def rational (a : Z) : ℚ := max 1 (7/8 + 4 * (angle a - (angle a)^3/6))
def fee (a : Z) : ℝ := (gain a)⁻¹ ^ 4

theorem bound (a : Z) : (rational a : ℝ) ≤ gain a := by
  rw [rational,Rat.cast_max,Rat.cast_one]
  refine max_le (Quarter.lower _) (le_trans ?_ (le_max_right _ _))
  push_cast
  linarith only [chord a,sine a]

theorem major (a : Z) : fee a ≤ ((rational a)⁻¹^4 : ℚ) := by
  push_cast
  have he : (1:ℝ) ≤ (rational a : ℝ) := by exact_mod_cast (le_max_left (1:ℚ) _)
  unfold fee
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Quarter.gain_pos a).le)
    ((inv_le_inv₀ (Quarter.gain_pos a) (lt_of_lt_of_le zero_lt_one he)).mpr (bound a)) 4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem tally : ∑ a : C, (rational (point a))⁻¹^4 ≤ (75/32:ℚ) := by
  decide +kernel

theorem total : ∑ a : C, fee (point a) ≤ (75/32:ℝ) := by
  refine (Finset.sum_le_sum fun a _ => major (point a)).trans ?_
  rw [←Rat.cast_sum]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr tally
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
