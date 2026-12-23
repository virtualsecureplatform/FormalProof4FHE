module
public import FormalProof4FHE.TFHE.PBSDistanceStage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Distance
open Double Triple.Dormant Transcript
variable {n : ℕ} (j : Fin n)
set_option exponentiation.threshold 18000
set_option maxRecDepth 16000

theorem short (hn : n ≤ 5517) : (Sparse.earlier j 922).card ≤ 2^3590 :=
  Sparse.count j 921 3590 hn 5 (by norm_num) (by decide +kernel)

theorem medium (hn : n ≤ 8019) : (Sparse.earlier j 749).card ≤ 2^3590 :=
  Sparse.count j 748 3590 hn 10 (by norm_num) (by decide +kernel)

theorem grouped (x : ℚ) (hx : 0 ≤ x) (j : ℕ) (h : j*x = 1/32) :
    (1+x)^(j*4096) ≤ (32/31:ℚ)^4096 := by
  have hg := Sparse.geometric x hx j
  rw [h] at hg
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hg]) _

theorem scales {a : ℚ} (h : a ≤ (32/31:ℚ)^4096) :
    a * ((2:ℚ)^33)^103 ≤ 2^3590 :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans (by decide +kernel)

theorem large :
    (1 + (1 : ℚ)/2^33)^(2^40) * ((2:ℚ)^33)^103 ≤ 2^3590 := by
  apply scales
  rw [show (2:ℕ)^40 = 2^28*4096 by decide]
  exact grouped _ (by positivity) _ (by norm_num)

theorem long (hn : n ≤ 2^40) : (Sparse.earlier j 104).card ≤ 2^3590 :=
  Sparse.count j 103 3590 hn (2^33) (by norm_num) large
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
