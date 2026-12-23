module
public import FormalProof4FHE.TFHE.PBSParityWalkCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
set_option exponentiation.threshold 18000
set_option maxRecDepth 16000

theorem short (hn : n ≤ 5517) : (small n 1490).card ≤ 2^4643 :=
  estimate 1490 4643 hn (27/10) (by norm_num) (by decide +kernel)

theorem medium (hn : n ≤ 8019) : (small n 1105).card ≤ 2^4643 :=
  estimate 1105 4643 hn (25/4) (by norm_num) (by decide +kernel)

theorem scales {a : ℚ} (h : a ≤ (32/31:ℚ)^4096) :
    a * ((2:ℚ)^33)^135 ≤ 2^4643 :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans (by decide +kernel)

theorem large :
    (1 + (1 : ℚ)/2^33)^(2^40) * ((2:ℚ)^33)^135 ≤ 2^4643 := by
  apply scales
  rw [show (2:ℕ)^40 = 2^28*4096 by decide]
  exact Distance.grouped _ (by positivity) _ (by norm_num)

theorem long (hn : n ≤ 2^40) : (small n 135).card ≤ 2^4643 :=
  estimate 135 4643 hn (2^33) (by norm_num) large

def cutoff (g : ℕ) := if g ≤ 5517 then 1490 else if g ≤ 8019 then 1105 else 135

theorem card (hn : n ≤ 2^40) : (menu n (cutoff n)).card ≤ 2^4644 := by
  refine (allowance _ _).trans ?_
  rw [show 4644=4643+1 from rfl,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < (2:ℕ))]
  unfold cutoff
  split
  · exact short ‹_›
  split
  · exact medium ‹_›
  exact long hn
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
