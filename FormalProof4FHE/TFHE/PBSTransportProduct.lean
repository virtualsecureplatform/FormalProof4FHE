module
public import FormalProof4FHE.TFHE.PBSTransportReduce
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
open scoped ENNReal
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [Countable Z]
    (μ : Measure Ω) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem outer (P Q : Ω → Z → Prop)
    (h : ∀ x, ν.real (Set.ofPred (P x)) ≤ ν.real (Set.ofPred (Q x))) :
    (μ.prod ν).real {v | P v.1 v.2} ≤ (μ.prod ν).real {v | Q v.1 v.2} := by
  rw [measureReal_def,measureReal_def,Measure.prod_apply ((Set.to_countable _).measurableSet),
    Measure.prod_apply ((Set.to_countable _).measurableSet)]
  refine ENNReal.toReal_mono ?_ (lintegral_mono fun x =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h x))
  rw [←Measure.prod_apply ((Set.to_countable _).measurableSet)]
  exact measure_ne_top _ _

omit [MeasurableSingletonClass Ω] [Countable Ω] [IsProbabilityMeasure ν] in
theorem marginal (P : Z → Prop) : (μ.prod ν).real {v | P v.2} = ν.real (Set.ofPred P) := by
  have hs : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
  exact hs.measureReal_eq (p := P) ((Set.to_countable _).measurableSet)

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
