module
public import FormalProof4FHE.TFHE.PBSPanelSparse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble
section
variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure B) [IsProbabilityMeasure ν]

def mean (f : A → ℝ) := ∑ a, μ.real {a} * f a

omit [MeasurableSingletonClass A] [IsProbabilityMeasure μ] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] in
theorem prod (f : A × B → ℝ) :
    mean (μ.prod ν) f = mean μ fun a => mean ν fun b => f (a,b) := by
  rw [mean,Fintype.sum_prod_type]
  simp only [mean,←Set.singleton_prod_singleton,measureReal_prod_prod,Finset.mul_sum,mul_assoc]

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass A] in
theorem commute {D : Type} [Fintype D] (f : D → A → ℝ) :
    (𝔼 u, mean μ (f u)) = mean μ fun a => 𝔼 u, f u a := by
  simp only [mean,Finset.expect_sum_comm,←Finset.mul_expect]

theorem constant (f : A → ℝ) (a : ℝ) (h : ∀ u, a ≤ f u) : a ≤ mean μ f := by
  have ht : (∑ u, μ.real {u}) = 1 := by
    rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]
  calc
    a = ∑ u, μ.real {u} * a := by rw [←Finset.sum_mul,ht,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) measureReal_nonneg

theorem count (f : A → ℝ) : mean (uniform A) f = 𝔼 u, f u := by
  have hw (u : A) : (uniform A).real {u} = 1 / (Fintype.card A:ℝ) := by
    rw [measureReal_def,uniform_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast,one_div]
  simp only [mean,hw,←Finset.mul_sum,Fintype.expect_eq_sum_div_card]
  ring
end
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
