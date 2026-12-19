module
public import FormalProof4FHE.TFHE.PBSDyadicWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
theorem alpha_bound (u : Rate) : α u ≤ 1/3000 := by
  have h : maskUnit u ≤ 14000 * 32 / (31*2^32) := by
    unfold maskUnit tilt
    gcongr
    exact_mod_cast u.maximum
  have hv := mask_pos u
  unfold α maskCost price
  refine le_trans (b := (31/32)*((14000*32/(31*2^32))*(8/2+2*26) +
    (14000*32/(31*2^32))^2*(16384^2-8^2)/24)) ?_ (by norm_num)
  linarith only [h,pow_le_pow_left₀ hv.le h 2]

theorem quadratic_pos (u : Rate) : 0 < quadratic u := by
  have h := mask_positive u
  unfold quadratic α
  positivity

theorem quadratic_lt (u : Rate) : (↑(630:ℕ):ℝ)*quadratic u < 2 := by
  have h := alpha_bound u
  have h' : 0 < α u := mul_pos (by norm_num) (mask_positive u)
  refine lt_of_le_of_lt (b := (630:ℝ) * (1/3000+394*(1/3000)^2/8)) ?_ (by norm_num)
  rw [quadratic,Nat.cast_ofNat]
  gcongr
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
