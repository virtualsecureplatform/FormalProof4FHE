module
public import FormalProof4FHE.TFHE.PBSResponseStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

theorem apply_kernel (f : Frame → ℝ) :
    (∑ y, kernel t d k z y * f y) =
      𝔼 W, flag (keep t d k z (successor t k z W)) * f (successor t k z W) := by
  simp only [kernel,Finset.expect_mul,← Finset.expect_sum_comm,edge_sum]

theorem residual (j : ℕ) :
    bias t d k z j =
      first t d k z j - ∑ y, kernel t d k z y * future t d k j y := by
  rw [apply_kernel t d k z (future t d k j)]
  simp only [bias,first,mul_sub,Finset.expect_sub_distrib]

theorem recursion (j : ℕ) :
    future t d k (j+1) z =
      charge t d k z j + bias t d k z j +
        ∑ y, kernel t d k z y * future t d k j y := by
  rw [decompose,residual]
  abel

theorem adjoint (p f : Frame → ℝ) :
    (∑ z, p z * ∑ y, kernel t d k z y * f y) =
      ∑ y, push t d k p y * f y := by
  simp only [push,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
