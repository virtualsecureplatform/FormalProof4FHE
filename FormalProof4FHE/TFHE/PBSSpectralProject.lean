module
public import FormalProof4FHE.TFHE.PBSSpectralMasks
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
variable (s : Setup stock)

theorem projection (e : Stored) (j : ℤ) (m : ℝ)
    (mask : ∀ i, |(e false i:ℝ)| ≤ m) (body : ∀ i, |(e true i:ℝ)| ≤ 13) :
    |(Words.projection s.highKey (Words.extend e) j : ℝ)| ≤ 13 + highWeight s*m := by
  have he (b : Bool) (k : ℤ) : |(Words.extend e b k : ℝ)| = |(e b (position k):ℝ)| := by
    have hs : |(sign k : ℝ)| = 1 := by exact_mod_cast abs_sign _
    rw [Words.extend,Int.cast_mul,abs_mul,hs,one_mul]
  simp only [Words.projection,Int.cast_sub,Int.cast_sum,Int.cast_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun i => |(s.highKey i:ℝ)| * m) ?_).trans_eq ?_)))
  · rw [he]
    exact body _
  · intro i _
    rw [abs_mul,he]
    exact mul_le_mul_of_nonneg_left (mask _) (abs_nonneg _)
  rw [←Finset.sum_mul,high_sum]
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
