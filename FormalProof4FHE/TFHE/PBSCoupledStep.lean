module
public import FormalProof4FHE.TFHE.PBSConeFan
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Keep a nonnegative history weight while eliminating one primitive draw.
The weight may depend on all the same earlier draws as the coefficient. -/
theorem step {A D X F : Ω → ℝ} {σ : ℝ}
    (ha : Measurable A) (hd : Measurable D) (hx : Measurable X) (hw : Measurable F)
    (hi : IndepFun (fun x => ((A x,D x),F x)) X μ)
    (hX : HasSubgaussianMGF X (sqProxy σ) μ) :
    (∫⁻ x, ENNReal.ofReal (F x) * Energy.mass (A x + D x * X x - σ^2 * (D x)^2 / 2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (F x) * Energy.mass (A x) ∂μ := by
  let f := fun z : (ℝ × ℝ) × ℝ => Energy.mass (z.1.1 + z.1.2 * z.2 - σ^2 * z.1.2^2 / 2)
  let g := fun z : ((ℝ × ℝ) × ℝ) × ℝ => ENNReal.ofReal z.1.2 * f (z.1.1,z.2)
  have hf : Measurable f := by unfold f Energy.mass; fun_prop
  have hg : Measurable g := by unfold g f Energy.mass; fun_prop
  have hm := (ha.prodMk hd).prodMk hw
  have hh := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hx.aemeasurable).mp hi
  rw [← lintegral_map hg (hm.prodMk hx), hh, lintegral_prod _ hg.aemeasurable]
  have hy : Measurable (fun a : (ℝ × ℝ) × ℝ => ENNReal.ofReal a.2 * Energy.mass a.1.1) := by
    unfold Energy.mass; fun_prop
  rw [← lintegral_map hy hm]
  apply lintegral_mono
  rintro ⟨a,b⟩
  change (∫⁻ y, ENNReal.ofReal b * f (a,y) ∂μ.map X) ≤ ENNReal.ofReal b * Energy.mass a.1
  have hf' : Measurable (fun y : ℝ => f (a,y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hf']
  refine mul_le_mul_right ?_ _
  rw [lintegral_map hf' hx]
  have he (x : Ω) : f (a,X x) = Energy.mass (a.1 - σ^2 * a.2^2 / 2) * Energy.mass (a.2 * X x) := by
    unfold f Energy.mass
    simp only
    rw [add_sub_right_comm, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [he]
  rw [lintegral_const_mul _ (by unfold Energy.mass; fun_prop)]
  have hi' := ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_mul a.2)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hb : (∫⁻ x, Energy.mass (a.2 * X x) ∂μ) ≤ Energy.mass (σ^2 * a.2^2 / 2) := by
    unfold Energy.mass
    rw [← hi']
    exact ENNReal.ofReal_le_ofReal (hX.mgf_le a.2)
  refine (mul_le_mul_right hb _).trans_eq ?_
  unfold Energy.mass
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sub_add_cancel]


end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
