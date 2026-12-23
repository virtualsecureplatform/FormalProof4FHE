module
public import FormalProof4FHE.TFHE.PBSCountdownTrim
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Backward
variable {K Z : Type} [Fintype K] [MeasurableSpace K] [Fintype Z]
  (ν : Measure K) (T : K → Z → Z) (B A : K → Z → Prop)

def remaining (h n : ℕ) :=
  Backward.average ν (fun a y => (degree T B A a y - 1) *
    discounted (fun i => flag (outside T B A h i a y)) n)

theorem express (h n : ℕ) :
    remaining ν T B A h n =
      discounted (fun i => drift ν T B A (outside T B A h i)) n := by
  simp only [remaining,Backward.average,discounted,drift,Finset.mul_sum,←mul_assoc,
    Finset.expect_sum_comm,←Finset.expect_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem equation (h n : ℕ) :
    Backward.cost ν T B A n =
      discounted (fun i => mass ν (layer T B A (min h i))) n + remaining ν T B A h n := by
  rw [express,Backward.cost,discounted,discounted,discounted,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [peel ν T B A h i,add_mul]

theorem bracket (h n : ℕ) :
    remaining ν T B A h n ≤ Backward.cost ν T B A n ∧ Backward.cost ν T B A n ≤
      harmonic n * mass ν (reach T B A (h+1)) + remaining ν T B A h n := by
  rw [equation ν T B A h n,←optimal]
  constructor
  · exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mass_nonneg _ _) (Backward.positive i).le)
  refine add_le_add ?_ le_rfl
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (early_layer ν T B A h i) (Backward.positive i).le
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
