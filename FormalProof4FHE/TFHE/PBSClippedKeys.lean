module
public import FormalProof4FHE.TFHE.PBSClippedProduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
variable {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  (μ : Measure K) [IsProbabilityMeasure μ]
variable {X Y U V : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] [Fintype U] [Fintype V]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

theorem integrated (f : K → X → U) (g : K → Y → V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P : K → U → Prop) (Q : K → V → Prop) (J : K → U × V → Prop) :
    (μ.prod (ν.prod ρ)).real
      {w | P w.1 (f w.1 w.2.1) ∨ Q w.1 (g w.1 w.2.2) ∨ J w.1 (f w.1 w.2.1,g w.1 w.2.2)} ≤
       Overflow.loss μ ν (fun _ _ => True) f a + Overflow.loss μ ρ (fun _ _ => True) g b +
       (a*(𝔼 x, μ.real {k | P k x}) + b*(𝔼 y, μ.real {k | Q k y}) +
        a*b*(𝔼 p, μ.real {k | J k p})) := by
  rw [Merge.split μ (ν.prod ρ) (fun k p => P k (f k p.1) ∨ Q k (g k p.2) ∨ J k (f k p.1,g k p.2))]
  refine le_trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (product ν ρ (f k) (g k) ha hb (P k) (Q k) (J k))
      (show 0 ≤ μ.real {k} from measureReal_nonneg)) ?_
  rw [Merge.exchange μ P,Merge.exchange μ Q,Merge.exchange μ J]
  unfold Overflow.loss risk
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  simp only [←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring))
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
