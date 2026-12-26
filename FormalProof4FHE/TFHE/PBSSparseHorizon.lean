module
public import FormalProof4FHE.TFHE.PBSSparseTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
set_option exponentiation.threshold 18000
set_option maxRecDepth 16000

theorem grouped (x : ℚ) (hx : 0 ≤ x) (j : ℕ) (h : j*x = 1/8) :
    (1+x)^(j*512) ≤ (8/7:ℚ)^512 := by
  have hg := geometric x hx j
  rw [h] at hg
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hg]) _

theorem scales {a : ℚ} (h : a ≤ (8/7:ℚ)^512) :
    a * ((2:ℚ)^34)^71 ≤ 2^2514 :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans (by decide +kernel)

theorem large :
    (1 + (1 : ℚ)/2^34)^(2^40) * ((2:ℚ)^34)^71 ≤ 2^2514 := by
  apply scales
  rw [show (2:ℕ)^40 = 2^31*512 by decide]
  exact grouped _ (by positivity) _ (by norm_num)

theorem long {n : ℕ} (j : Fin n) (hn : n ≤ 2^40) : (earlier j 72).card ≤ 2^2514 :=
  count j 71 2514 hn (2^34) (by norm_num) large
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
