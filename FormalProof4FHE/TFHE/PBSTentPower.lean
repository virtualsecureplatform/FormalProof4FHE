module
public import FormalProof4FHE.TFHE.PBSTentFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 8192

theorem square_price {g i h : ℕ} (hg : g+i+2*h ≤ 2183) :
    2^g * (2^(i+1) * (1/(2:ℝ)^2184)) ≤ (1/2^h)^2 := by
  rw [←mul_assoc,←pow_add,mul_one_div,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem loop_price {g h : ℕ} (hg : g+2*h ≤ 2652) :
    2^16 * (2^g * (1/(2:ℝ)^2668)) ≤ (1/2^h)^2 := by
  rw [←mul_assoc,←pow_add,mul_one_div,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
