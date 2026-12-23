module
public import FormalProof4FHE.TFHE.PBSPairedProduct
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
variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
  (ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  (P : X → Prop) (Q : Y → Prop) (f : X → Frame) (g : Y → Frame)

theorem fork_unit (U : Frame × Frame → Prop) {a b c u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ u) (hr : a*b*c ≤ u^3) :
    (ν.prod ρ).real {p | (P p.1 ∧ Q p.2) ∧ U (f p.1,g p.2)} ≤
      u * (collision ν P f / a + collision ρ Q g / b + (𝔼 v, flag (U v))/c) / 3 := by
  have h := Merge.unit (ν.prod ρ) (fun p => P p.1 ∧ Q p.2) (fun p => (f p.1,g p.2)) U
  simp only [product] at h
  have hp : (ν.prod ρ).real {p | (P p.1 ∧ Q p.2) ∧ U (f p.1,g p.2)} ≤ 1 := by
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hz : 0 ≤ 𝔼 v, flag (U v) := Finset.expect_nonneg fun _ _ => flag_nonneg _
  exact scale hp (by unfold collision; positivity)
    (by unfold collision; positivity) hz ha hb hc ht hr (discriminant _ _ _ hz h)
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
