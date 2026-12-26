module
public import FormalProof4FHE.TFHE.PBSPairedIntegrate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
open Merge (Frame)
variable {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  (μ : Measure K) [IsProbabilityMeasure μ]
  {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  (P : K → X → Prop) (Q : K → Y → Prop) (f : K → X → Frame) (g : K → Y → Frame)

theorem average :
    Merge.moment μ ν P f =
      ∑ k, μ.real {k} * collision ν (P k) (f k) := by
  rw [Merge.moment,Merge.split μ _ (fun k => Merge.together (P k) (f k)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by unfold collision;ring

/-- The shared draw may include common inputs as well as the key. Only
the two private collections of primitive inputs use a product law. -/
theorem fork (U : K → Frame × Frame → Prop) {a b c u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ u) (hr : a*b*c ≤ u^3)
    (hf : Merge.moment μ ν P f ≤ a)
    (hg : Merge.moment μ ρ Q g ≤ b)
    (hu : (𝔼 v, μ.real {k | U k v}) ≤ c) :
    (μ.prod (ν.prod ρ)).real
      {w | (P w.1 w.2.1 ∧ Q w.1 w.2.2) ∧ U w.1 (f w.1 w.2.1,g w.1 w.2.2)} ≤ u := by
  rw [average] at hf hg
  rw [Merge.exchange] at hu
  rw [Merge.split μ (ν.prod ρ) (fun k p => (P k p.1 ∧ Q k p.2) ∧ U k (f k p.1,g k p.2))]
  exact integrate μ _ _ _ _ ha hb hc ht hf hg hu
    (fun k => fork_unit ν ρ (P k) (Q k) (f k) (g k) (U k) ha hb hc ht hr)
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
