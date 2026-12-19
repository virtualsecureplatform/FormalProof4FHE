module
public import FormalProof4FHE.TFHE.PBSOverflowUnion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
variable {K X Y : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [Fintype Y] [Nonempty Y]
  (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
  (P : K → X → Prop) (f : K → X → Y) {a : ℝ}

def loss (a : ℝ) := ∑ k, μ.real {k} * excess ν (P k) (f k) a

omit [MeasurableSingletonClass K] [MeasurableSingletonClass X] [Nonempty Y] [Countable X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem loss_nonneg (a : ℝ) : 0 ≤ loss μ ν P f a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (nonneg _ _ _ _)

omit [Nonempty Y] [MeasurableSingletonClass K] [IsProbabilityMeasure μ] in
theorem push (g : K → Y → Y) (ha : 0 ≤ a) :
    loss μ ν P f a ≤ loss μ ν P (fun k => g k ∘ f k) a :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (forward ν (P k) (f k) (g k) ha) measureReal_nonneg

omit [Nonempty Y] in
/-- After the last observation, all watched states admit a deterministic
map to a common state. We charge its excess only once. -/
theorem family {J : Type} (L : Finset J) (B : J → K → Y → Prop)
    (F : J → K → X → Y) (g : J → K → Y → Y)
    (ha : 0 ≤ a) (he : ∀ i ∈ L, ∀ k x, P k x → g i k (F i k x) = f k x) :
    (μ.prod ν).real {w | P w.1 w.2 ∧ ∃ i ∈ L, B i w.1 (F i w.1 w.2)} ≤
      a * (∑ i ∈ L, 𝔼 y, μ.real {k | B i k y}) + loss μ ν P f a := by
  rw [Merge.split μ ν (fun k x => P k x ∧ ∃ i ∈ L, B i k (F i k x))]
  refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (many ν (P k) (f k) L (fun i => B i k) (fun i => F i k) (fun i => g i k)
      ha (fun i hi x => he i hi k x)) (show 0 ≤ μ.real {k} from measureReal_nonneg)) ?_
  simp only [mul_add,Finset.sum_add_distrib,loss,Merge.exchange μ (B _)]
  refine add_le_add ?_ le_rfl
  rw [Finset.sum_comm,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum];ring)
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
