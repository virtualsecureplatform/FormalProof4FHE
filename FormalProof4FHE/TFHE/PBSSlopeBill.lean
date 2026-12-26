module
public import FormalProof4FHE.TFHE.PBSSlopeQuota
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096

def reserve (g i : ℕ) : ℝ := g * (1 / 2^(68+11*i))

theorem rotate_budget {g i : ℕ} : 2048 * reserve g (i+1) = reserve g i := by
  unfold reserve
  rw [show 68+11*(i+1) = 68+11*i+11 by omega,pow_add]
  ring

theorem payment (d i : ℕ) (hd : 1 ≤ d) (hi : i ≤ 8) :
    d * (2^39/2^level i) + 2^(821-11*i)/2^890 ≤ reserve d i := by
  have hh : (2:ℝ)^39 / 2^level i = 1/2^(69+11*i) := by
    unfold level
    rw [show 108+11*i = 39+(69+11*i) by omega,pow_add]
    field_simp
  have he : (2:ℝ)^(821-11*i)/2^890 = 1/2^(69+11*i) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add,show 821-11*i+(69+11*i) = 890 by omega,one_mul]
  rw [hh,he,reserve,show 69+11*i = 68+11*i+1 by omega,pow_succ]
  have hn : (1:ℝ) ≤ d := by exact_mod_cast hd
  field_simp
  linarith only [hn]
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
