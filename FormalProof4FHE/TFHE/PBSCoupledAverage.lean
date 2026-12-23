module
public import FormalProof4FHE.TFHE.PBSCoupledProcess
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

def blend (f g : α → Ω → ℝ) (b : ℝ) (i : α) (x : Ω) :=
  (f i x * Real.exp (-b) + g i x) * (1/2)

theorem blend_bound (f g : α → Ω → ℝ) (b : ℝ)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hg : ∀ i, Measurable (g i)) (hq : ∀ i x, 0 ≤ g i x)
    (ha : pool μ f ≤ Fintype.card α * Energy.mass b)
    (hb : pool μ g ≤ Fintype.card α) : pool μ (blend f g b) ≤ Fintype.card α := by
  have ht : pool μ (blend f g b) =
      (pool μ f * Energy.mass (-b) + pool μ g) * ENNReal.ofReal (1/2) := by
    unfold pool
    rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hx (x) : 0 ≤ f i x * Real.exp (-b) := mul_nonneg (hp i x) (Real.exp_pos _).le
    simp only [blend,ENNReal.ofReal_mul (add_nonneg (hx _) (hq i _)),
      ENNReal.ofReal_add (hx _) (hq i _),ENNReal.ofReal_mul (hp i _),Energy.mass]
    have hm := (hf i).ennreal_ofReal.mul (measurable_const (a := ENNReal.ofReal (Real.exp (-b))))
    erw [lintegral_mul_const _ (hm.add (hg i).ennreal_ofReal),
      lintegral_add_left hm,lintegral_mul_const _ (hf i).ennreal_ofReal]
  rw [ht]
  refine (mul_le_mul_left (add_le_add (mul_le_mul_left ha _) hb) _).trans_eq ?_
  rw [mul_assoc,Energy.mass,Energy.mass,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,mul_one,← mul_two,mul_assoc]
  have hh : (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 := by
    rw [← show ENNReal.ofReal 2 = 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hh,mul_one]

theorem average_tail [Nonempty α] [IsProbabilityMeasure μ] {f : α → Ω → ℝ}
    (A : α → Set Ω) (bits : ℕ) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ A i → 2^bits ≤ f i x)
    (hc : pool μ f ≤ Fintype.card α) : (𝔼 i, μ.real (A i)) ≤ 1/2^bits := by
  have ht (i : α) : ENNReal.ofReal (2^bits) * μ (A i) ≤
      ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := μ) (hf i).ennreal_ofReal
      (ENNReal.ofReal (2^bits)))
    refine mul_le_mul_right (measure_mono_ae ?_) _
    filter_upwards [h i] with x hx
    exact fun ha => ENNReal.ofReal_le_ofReal (hx ha)
  have hu := ENNReal.toReal_mono (by finiteness) ((Finset.sum_le_sum (fun i _ => ht i)).trans hc)
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_natCast] at hu
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2^bits),
    ← Finset.mul_sum,← measureReal_def] at hu
  rw [Fintype.expect_eq_sum_div_card,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,one_mul]
  exact hu

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
