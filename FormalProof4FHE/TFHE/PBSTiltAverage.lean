module
public import FormalProof4FHE.TFHE.PBSTiltProjection
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
open Coupled (pool)
open scoped ENNReal
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)

theorem average_tail [Nonempty ι] [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (A : ι → Set Ω) (b u : ℝ) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ A i → Real.exp u ≤ f i x)
    (hc : pool μ f ≤ Fintype.card ι * Energy.mass b) : (𝔼 i, μ.real (A i)) ≤ Real.exp (b-u) := by
  have ht (i : ι) : ENNReal.ofReal (Real.exp u) * μ (A i) ≤
      ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := μ) (hf i).ennreal_ofReal
      (ENNReal.ofReal (Real.exp u)))
    refine mul_le_mul_right (measure_mono_ae ?_) _
    filter_upwards [h i] with x hx
    exact fun ha => ENNReal.ofReal_le_ofReal (hx ha)
  have hu := ENNReal.toReal_mono (by unfold Energy.mass; finiteness) ((Finset.sum_le_sum (fun i _ => ht i)).trans hc)
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Energy.mass,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.exp u),
    ← Finset.mul_sum,← measureReal_def] at hu
  rw [Fintype.expect_eq_sum_div_card,Real.exp_sub,div_le_div_iff₀ (by positivity) (by positivity)]
  rwa [mul_comm,mul_comm (Real.exp b)]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
