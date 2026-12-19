module
public import FormalProof4FHE.TFHE.PBSInteriorRequests
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Fintype A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem sliced (P : A → Prop) (F : A → B → Prop) {c : ℝ}
    (h : ∀ a, ν.real (Set.ofPred (F a)) ≤ c) :
    (μ.prod ν).real {p | P p.1 ∧ F p.1 p.2} ≤ c * μ.real (Set.ofPred P) := by
  rw [Merge.split μ ν (fun a b => P a ∧ F a b)]
  have ht : (μ.prod ν).real {w | P w.1} = μ.real (Set.ofPred P) := by
    rw [show {w : A × B | P w.1} = Set.ofPred P ×ˢ Set.univ by ext; simp,
      measureReal_prod_prod,probReal_univ,mul_one]
  rw [←ht,Merge.split μ ν (fun a _ => P a),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  by_cases ha : P a
  · simpa only [ha,true_and,Set.ofPred_true,probReal_univ,mul_one] using h a
  simp [ha]
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
