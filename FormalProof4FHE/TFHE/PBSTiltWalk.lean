module
public import FormalProof4FHE.TFHE.PBSTiltGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

def scale (a : ℝ) (n : ℕ) := a / (1 - (n:ℝ)*a/2)
def cap (a : ℝ) (n : ℕ) (x : ℝ) := scale a n * (x^2 + n/4)

theorem grow (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (hd : ((n:ℝ)+1)*a < 2) :
    scale a n + (scale a n)^2 / 2 ≤ scale a (n+1) := by
  have h : 0 < 1 - (n:ℝ) * a / 2 := by linarith
  have h' : 0 < 1 - ((n:ℝ)+1) * a / 2 := by linarith
  have he : scale a n * (1-(n:ℝ)*a/2) = a := div_mul_cancel₀ _ h.ne'
  change _ ≤ a / (1 - ((↑(n+1):ℝ))*a/2)
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ h']
  linarith only [he,congrArg (fun t => scale a n * t) he, mul_nonneg (sq_nonneg (scale a n)) ha]

theorem walk_step (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (hd : ((n:ℝ)+1)*a < 2) (x : ℝ) :
    (Real.exp (cap a n (x+1/2)) + Real.exp (cap a n (x-1/2)))/2 ≤
      Real.exp (cap a (n+1) x) := by
  let z := scale a n
  let u := z*(x^2 + ((n:ℝ)+1)/4)
  have ht : cap a n (x+1/2) = u+z*x := by unfold cap u z; ring
  have hm : cap a n (x-1/2) = u + -(z*x) := by unfold cap u z; ring
  rw [ht,hm,Real.exp_add,Real.exp_add,← mul_add,mul_div_assoc,← Real.cosh_eq]
  refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,cap,Nat.cast_add,Nat.cast_one]
  have hz : z + z^2 / 2 ≤ scale a (n+1) := grow a n ha hd
  have hp : 0 ≤ (n:ℝ) + 1 := by positivity
  unfold u
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg x),
    mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hz) hp]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
