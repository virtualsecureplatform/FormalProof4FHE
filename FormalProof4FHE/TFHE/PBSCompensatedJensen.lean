module
public import FormalProof4FHE.TFHE.PBSCompensatedGrid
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
variable {X : Type} [Fintype X] [Nonempty X]

theorem jensen (f : X → ℝ) :
    Real.exp (𝔼 i, f i) ≤ 𝔼 i, Real.exp (f i) := by
  have he (i : X) : f i-(𝔼 i, f i)+1 ≤ Real.exp (f i) / Real.exp (𝔼 i, f i) := by
    rw [←Real.exp_sub]
    exact Real.add_one_le_exp _
  have h := Finset.expect_le_expect (s := Finset.univ) fun i _ => he i
  rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const,
    Fintype.expect_const,sub_self,zero_add,← Finset.expect_div] at h
  exact (one_le_div (Real.exp_pos _)).mp h

theorem interpolate (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : b+c = 1)
    (z : ℝ) : Real.exp (b*a+c*z) ≤ b * Real.exp a + c * Real.exp z :=
  convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hb hc he

omit [Nonempty X] in
theorem joint {f g : X → ℝ} {a b u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (hf : (𝔼 i, Real.exp (f i)) ≤ Real.exp a) (hg : (𝔼 i, Real.exp (g i)) ≤ Real.exp b) :
    (𝔼 i, Real.exp (u*f i+v*g i)) ≤ Real.exp (u*a+v*b) := by
  rw [← div_le_one (Real.exp_pos _),Finset.expect_div]
  have ha := (div_le_one (Real.exp_pos a)).mpr hf
  have hb := (div_le_one (Real.exp_pos b)).mpr hg
  refine le_trans (b := 𝔼 i, (u*(Real.exp (f i)/Real.exp a)+v*(Real.exp (g i)/Real.exp b))) ?_ ?_
  · refine Finset.expect_le_expect fun i _ => ?_
    rw [← Real.exp_sub,← Real.exp_sub,← Real.exp_sub,
      show u*f i+v*g i-(u*a+v*b) = u*(f i-a)+v*(g i-b) by ring]
    exact interpolate _ _ _ hu hv he _
  simp only [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.expect_div]
  exact (add_le_add (mul_le_of_le_one_right hu ha) (mul_le_of_le_one_right hv hb)).trans_eq he

theorem subunit {f : X → ℝ} (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : (𝔼 i, Real.exp (f i)) ≤ 1) :
    (𝔼 i, Real.exp (a*f i)) ≤ 1 := by
  have h' : (𝔼 i, Real.exp (f i)) ≤ Real.exp 0 := by rwa [Real.exp_zero]
  simpa only [mul_zero,add_zero,Real.exp_zero] using
    joint (g := fun _ => 0) ha (sub_nonneg.mpr hb) (by ring) h'
      (show (𝔼 _ : X, Real.exp 0) ≤ Real.exp 0 by rw [Fintype.expect_const])
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
