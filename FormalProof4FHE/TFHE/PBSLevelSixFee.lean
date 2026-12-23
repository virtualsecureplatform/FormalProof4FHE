module
public import FormalProof4FHE.TFHE.PBSTwoWeightsTuned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000

open Arc (chord sine)

def rational (a : Z) : ℚ := max 1 (15/32 + 17 * (Arc.angle a - (Arc.angle a)^3/6))
def fee (a : Z) : ℝ := (TwoWeights.gain tuned a)⁻¹ ^ 2

theorem bound (a : Z) : (rational a : ℝ) ≤ TwoWeights.gain tuned a := by
  rw [rational,Rat.cast_max,Rat.cast_one]
  refine max_le (TwoWeights.lower tuned _) (le_trans ?_ (le_max_right _ _))
  change _ ≤ 1 - (17:ℝ)/32 + 16*(17/32:ℝ)*‖chi a-1‖
  push_cast
  linarith only [chord a,sine a]

theorem major (a : Z) : fee a ≤ ((rational a)⁻¹^2 : ℚ) := by
  push_cast
  have he : (1:ℝ) ≤ (rational a : ℝ) := by exact_mod_cast (le_max_left (1:ℚ) _)
  unfold fee
  exact pow_le_pow_left₀ (inv_nonneg.mpr (TwoWeights.gain_pos tuned a).le)
    ((inv_le_inv₀ (TwoWeights.gain_pos tuned a) (lt_of_lt_of_le zero_lt_one he)).mpr (bound a)) 2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem tally : ∑ a : C, (rational (point a))⁻¹^2 ≤ (3541/1000:ℚ) := by
  decide +kernel

theorem total : ∑ a : C, fee (point a) ≤ (3541/1000:ℝ) := by
  refine (Finset.sum_le_sum fun a _ => major (point a)).trans ?_
  rw [←Rat.cast_sum]
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr tally
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
