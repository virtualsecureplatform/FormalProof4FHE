module
public import FormalProof4FHE.TFHE.PBSCompensatedScatter
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
open Margin (extreme)
variable (u : Rate)
variable {z : Row stock → Poly} {f : Block → Poly} {d : ℤ}

theorem good (h : Punctured z f 8 d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 W, flag (¬large z W) * Real.exp ((maskUnit u*262144)*Primitive.score w (f W))) ≤
      Real.exp (weight w * price (maskUnit u) 8 d) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Cell => hg (fun j => w j * (y j).val)
  apply perm_bound _ e
  intro a
  rw [Margin.weight,Finset.sum_mul]
  refine le_trans ?_ (exp_product_le (fun i => Dyadic.cap u d (w i) (g a i))
    (fun i => Dyadic.cap_mgf u d _ _ (hw i)))
  refine Finset.expect_le_expect fun y _ => ?_
  by_cases ha : ¬large z (e y a)
  · rw [flag_true ha,one_mul,Real.exp_le_exp,Primitive.score,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨δ, hδ, hv⟩ := he y a ha i
    exact Dyadic.cap_le u _ _ _ _ _ (hw i) hδ (y i) hv
  rw [flag_false ha,zero_mul]
  exact (Real.exp_pos _).le

theorem total (h : Punctured z f 8 d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 W, Real.exp ((maskUnit u*262144)*Primitive.score w (f W))) ≤
      Real.exp (weight w * price (maskUnit u) 8 d) + 1/2^50 := by
  refine le_trans ?_ (add_le_add (good u h w hw) ((mul_le_mul_of_nonneg_left (rare z)
    (by positivity : (0:ℝ) ≤ 2^42)).trans (by norm_num : (2:ℝ)^42 * (1/2^92) ≤ 1/2^50)))
  rw [Finset.mul_expect,←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun W _ => ?_
  by_cases ha : large z W
  · rw [flag_true ha,flag_false (not_not.mpr ha),zero_mul,zero_add,mul_one]
    exact extreme u w hw _
  rw [flag_true ha,flag_false ha,one_mul,mul_zero,add_zero]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
