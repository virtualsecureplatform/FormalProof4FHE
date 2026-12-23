module
public import FormalProof4FHE.TFHE.PBSHarmonicLinear
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

def transform (f : Tuple n → ℂ) (k : Tuple n) :=
  𝔼 a, chi (-dot k a) * f a

theorem sum_cancel (x a : Tuple n) :
    (𝔼 k, chi (dot k (x-a))) = (flag (x = a) : ℂ) := by
  rw [cancel _ (fun v w => left v w (x-a)),separates,sub_eq_zero]

theorem diagonal {X : Type} [Fintype X] (h : X → X → ℂ) :
    (∑ k, 𝔼 a, h k a) = ∑ a, 𝔼 k, h k a := by
  simp only [Finset.expect_eq_sum_div_card,←Finset.sum_div]
  rw [Finset.sum_comm]

theorem invert (f : Tuple n → ℂ) (x : Tuple n) :
    (∑ k, chi (dot k x) * transform f k) = f x := by
  simp only [transform,Finset.mul_expect,←mul_assoc,←add,←sub_eq_add_neg,←diff]
  rw [diagonal]
  simp only [←Finset.expect_mul,sum_cancel]
  rw [Finset.sum_eq_single x,flag_true rfl,Complex.ofReal_one,one_mul]
  · intro y _ h
    rw [flag_false (Ne.symm h),Complex.ofReal_zero,zero_mul]
  simp

theorem at_zero (f : Tuple n → ℂ) :
    transform f 0 = 𝔼 a, f a := by simp [transform,dot,zero]

theorem response (k : Tuple n) (f : Tuple n → ℂ) (x : Tuple n) :
    chi (dot k x) * transform f k =
      𝔼 a, chi (dot k (x-a)) * f a := by
  simp only [transform,Finset.mul_expect,←mul_assoc,←add,←sub_eq_add_neg,←diff]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
