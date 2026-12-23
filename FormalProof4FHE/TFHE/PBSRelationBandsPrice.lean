module
public import FormalProof4FHE.TFHE.PBSGreedyStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
open Quarter (scale price grid scale_pos remainder)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

/-- The factor 9/8 comes from summing over observations of one mask
coordinate. The 61 extra bits include the columns and grid choices. -/
def pad (n : ℕ) := (17*n+99)/100 + 61
def threshold (n : ℕ) := 1/(2:ℝ)^pad n

theorem small_pad (hn : n ≤ 5517) : pad n ≤ 999 := by
  unfold pad
  omega

theorem ceiling (n : ℕ) : (9/8:ℝ)^n ≤ 2^((17*n+99)/100) := by
  have ht : ((9/8:ℝ)^n)^100 ≤ ((2:ℝ)^((17*n+99)/100))^100 := by
    rw [pow_right_comm,←pow_mul (2:ℝ)]
    refine (pow_le_pow_left₀ (by positivity) (show (9/8:ℝ)^100 ≤ 2^17 by norm_num) n).trans ?_
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  by_contra! he
  exact (pow_lt_pow_left₀ he (by positivity) (by decide : (100:ℕ) ≠ 0)).not_ge ht

theorem numeric (n : ℕ) : 630 * (18 * threshold n * (9/8)^n) ≤ 1/2^47 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ceiling n)
    (by unfold threshold;positivity : (0:ℝ) ≤ 18 * threshold n)) (by norm_num :
    (0:ℝ) ≤ 630)).trans ?_
  rw [threshold,pad,pow_add]
  field_simp
  norm_num
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
