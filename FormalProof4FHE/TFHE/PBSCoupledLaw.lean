module
public import FormalProof4FHE.TFHE.PBSCoupledSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open scoped ENNReal
variable {α β : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
  (μ : Measure β) [IsProbabilityMeasure μ]

theorem mean_left (P : α → β → Prop) :
    ((uniform α).prod μ).real {z | P z.1 z.2} = 𝔼 i, μ.real (Set.ofPred (P i)) := by
  rw [measureReal_def,Measure.prod_apply ((Set.to_countable _).measurableSet),uniform,
    lintegral_smul_measure,smul_eq_mul,lintegral_count,tsum_fintype,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  rfl

theorem mean_right [Nonempty α] (P : α → β → Prop) :
    (μ.prod (uniform α)).real {z | P z.2 z.1} = 𝔼 i, μ.real (Set.ofPred (P i)) := by
  have hp : MeasurePreserving Prod.swap (μ.prod (uniform α)) ((uniform α).prod μ) :=
    Measure.measurePreserving_swap
  rw [← mean_left μ P]
  exact hp.hasLaw.measureReal_eq (p := fun z => P z.1 z.2) ((Set.to_countable _).measurableSet)

theorem avg_flag [Nonempty α] (P : α → β → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, (𝔼 i, flag (P i y)) ≤ b) : (𝔼 i, μ.real (Set.ofPred (P i))) ≤ b := by
  rw [← mean_right μ P]
  apply Gates.average _ _ hb
  intro y
  rw [uniform_mean]
  exact h y

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
