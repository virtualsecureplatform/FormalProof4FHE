module
public import FormalProof4FHE.TFHE.PBSOverflowKeys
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

theorem square (ha : 0 < a) :
    loss μ ν P f a ≤ Merge.moment μ ν P f / (4*a) := by
  rw [loss,Merge.moment,Merge.split μ _ (fun k => Merge.together (P k) (f k)),
    Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Merge.pairs]
  have hh := Profile.square (Transport.mass ν (P k) (f k))
    (fun _ => 1 / Fintype.card Y) ha (fun _ => by positivity)
    (fun _ h => False.elim ((by positivity : (0:ℝ) < 1 / Fintype.card Y).ne' h))
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ μ.real {k} from measureReal_nonneg)).trans_eq ?_
  simp only [Profile.pairs,one_div,div_inv_eq_mul,←Finset.sum_mul]
  ring
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
