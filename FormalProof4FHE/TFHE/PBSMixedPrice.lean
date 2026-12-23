module
public import FormalProof4FHE.TFHE.PBSMixedMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
variable (q : Dyadic.Rate) (n d l : ℕ)

def cost (k : Secret) :=
  2 * Real.exp (Dyadic.weighted q (secret k) (RMS.γ q) - RMS.threshold q n l)

def atom (p : ℝ) :=
  2 * Real.exp (premium q (RMS.γ q) p (5/64) + (Address.base d - RMS.threshold q n l))

def signed (p : ℝ) (k : Secret) :=
  2 * Real.exp (exponent q (RMS.γ q) p (5/64) k + (Address.base d - RMS.threshold q n l))

theorem decomposition (k : Secret) :
    Address.price d k * cost q n l k =
      signed q n d l 0 k + signed q n d l (5/128) k := by
  simp only [Address.price,Address.left,Address.right,cost,signed,exponent,zero_mul,add_zero,
    Real.exp_add,Real.exp_sub]
  ring

theorem sign_bound (p : ℝ) :
    (𝔼 k, signed q n d l p k) ≤ atom q n d l p := by
  simp only [signed,atom,Real.exp_add,← Finset.expect_mul,← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (joint_mean q (RMS.γ q) p _) (by positivity)) (by norm_num)

def penalty := atom q n d l 0 + atom q n d l (5/128) + Address.bill d * (1/2^n)

theorem average :
    (𝔼 k, Address.price d k * (cost q n l k + 1/2^n)) ≤ penalty q n d l := by
  simp only [mul_add,decomposition,Finset.expect_add_distrib,← Finset.expect_mul]
  exact add_le_add (add_le_add (sign_bound q n d l _) (sign_bound q n d l _))
    (mul_le_mul_of_nonneg_right (Address.average d) (by positivity))
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
