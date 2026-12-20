module
public import FormalProof4FHE.TFHE.PBSFringeSpend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
theorem split_fee {e x d : ℕ} (he : 35 ≤ e) (hd : 0 < d) (hx : d ≤ x) :
    ∃ i k : ℕ, 41 ≤ i ∧ d+i+2*k ≤ x+24+3*e ∧
      d*(2^21/2^i) + 1/2^k ≤ (d:ℝ)*tariff (x+d)/(512*2^e) := by
  obtain ⟨j,hj,hh⟩ := spend x d hd hx
  let t := (x-d)/2
  let k := e+1+t-j
  refine ⟨e+22+2*j,k,by omega,by unfold k t;omega,?_⟩
  have hv : (512:ℝ)*(d*2^t + 2^(3*j)) ≤
      d*2^t*tariff (x+d)*2^(1+2*j) := by exact_mod_cast hh
  have h₁ : (d:ℝ)*(2^21/2^(e+22+2*j)) =
      d*2^t/(2^e*2^(1+2*j)*2^t) := by
    rw [←mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
    simp only [pow_add]
    ring
  have h₂ : (1:ℝ)/2^k = 2^(3*j)/(2^e*2^(1+2*j)*2^t) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,
      ←pow_add,←pow_add,←pow_add,show e+(1+2*j)+t = 3*j+k by unfold k;omega]
  rw [h₁,h₂,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ 2^e)
  convert hm using 1 <;> ring
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
