module
public import FormalProof4FHE.TFHE.PBSCoupledMask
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
variable {α Ω : Type} [Fintype α] [MeasurableSpace Ω]
  (μ : Measure Ω)

def pool (f : α → Ω → ℝ) :=
  ∑ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ

theorem pool_eq (f : α → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x) :
    pool μ f = ∫⁻ x, ENNReal.ofReal (∑ i, f i x) ∂μ := by
  have he (x) : ENNReal.ofReal (∑ i, f i x) = ∑ i, ENNReal.ofReal (f i x) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i x)
  simp_rw [he]
  exact (lintegral_finsetSum _ fun i _ => (hf i).ennreal_ofReal).symm

theorem pool_le [Nonempty α] {f g : α → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hg : ∀ i, Measurable (g i)) (hq : ∀ i x, 0 ≤ g i x)
    (d : ℝ) (h : ∀ x, (𝔼 i, f i x) ≤ (𝔼 i, g i x)*d) :
    pool μ f ≤ pool μ g * ENNReal.ofReal d := by
  rw [pool_eq μ f hf hp,pool_eq μ g hg hq,
    ← lintegral_mul_const _ (by exact (Finset.measurable_fun_sum _ (fun i _ => hg i)).ennreal_ofReal)]
  apply lintegral_mono
  intro x
  have hx := h x
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div] at hx
  dsimp only
  rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => hq i x)]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right (by positivity)).mp hx)

theorem pool_base [IsProbabilityMeasure μ] {f : α → Ω → ℝ}
    (d : ℝ) (h : ∀ i x, f i x ≤ d) :
    pool μ f ≤ Fintype.card α * ENNReal.ofReal d := by
  refine le_trans (b := ∑ _ : α, ∫⁻ _ : Ω, ENNReal.ofReal d ∂μ) ?_ ?_
  · exact Finset.sum_le_sum fun i _ => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h i x)
  simp [nsmul_eq_mul]

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
