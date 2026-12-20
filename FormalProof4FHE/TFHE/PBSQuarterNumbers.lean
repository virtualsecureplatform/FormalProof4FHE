module
public import FormalProof4FHE.TFHE.PBSQuarterSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (cs : Fin n → Cipher) (p : ℕ) (k : Tuple n)
set_option exponentiation.threshold 18000

def tariff : ℝ := 2^744 * (1/(37/10:ℝ)^923)

theorem numeric : tariff * (9/8)^5517 ≤ 1/2^60 := by norm_num [tariff]

theorem pay (hn : n ≤ 5517) : 630 * (tariff * (9/8)^n) ≤ 1/2^50 := by
  have ht : 0 ≤ tariff := by unfold tariff;positivity
  have hh := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hn) ht).trans numeric
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 630)).trans (by norm_num)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
