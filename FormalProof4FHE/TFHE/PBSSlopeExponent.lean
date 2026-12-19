module
public import FormalProof4FHE.TFHE.PBSSlopeFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 8192

theorem square_price {g i h : ℕ} (hg : g+11*i ≤ 2*h) :
    2^g * (2^(level i+1) * (1/(2:ℝ)^1911)) ≤ (2^h/2^901)^2 := by
  rw [←mul_assoc,←pow_add,mul_one_div,div_pow,←pow_mul,←pow_mul,div_le_div_iff₀
    (by positivity) (by positivity),←pow_add,←pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  unfold level
  omega
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
