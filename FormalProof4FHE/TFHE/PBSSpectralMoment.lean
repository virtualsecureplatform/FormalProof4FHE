module
public import FormalProof4FHE.TFHE.PBSSpectralWord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
def premium : ℝ := (1/32 + 73/144/1024)*(333334/1000000)
def term (z : ℤ) (x : Word) : ℝ := (Fourier.signed ((x.val:ℤ)+z):ℝ)^2/2^62/32

theorem translated (z : ℤ) (x : Word) :
    term z x = powerOf (addWord (z+2^31) x) / 32 := by
  have he := addWord_mod (z+2^31) x
  have hs : Fourier.signed ((x.val:ℤ)+z) = ((addWord (z+2^31) x).val:ℤ) - 2^31 := by
    unfold Fourier.signed
    rw [add_assoc]
    have hh := (addWord (z+2^31) x).isLt
    unfold Word at hh
    unfold Int.ModEq at he
    omega
  rw [term,powerOf,hs]
  norm_num

theorem word_bound (z : ℤ) :
    (𝔼 x, Real.exp (term z x)) ≤ Real.exp premium := by
  rw [show (𝔼 x, Real.exp (term z x)) = 𝔼 x, Real.exp (powerOf x/32) from
    Fintype.expect_equiv (addWord (z+2^31)) _ _ (fun x => by rw [translated])]
  have hb (x) : Real.exp (powerOf x/32) ≤ 1 + (1/32 + 73/144/1024)*powerOf x := by
    obtain ⟨hx,hu⟩ := power_range x
    refine (Tilt.exp_small (by rw [abs_of_nonneg (by positivity : 0 ≤ powerOf x/32)]
                               linarith only [hu])).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hu hx]
  refine (Finset.expect_le_expect fun x _ => hb x).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,add_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left power_mean
    (by norm_num : (0:ℝ) ≤ 1/32 + 73/144/1024)) _).trans (Real.add_one_le_exp _)
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
