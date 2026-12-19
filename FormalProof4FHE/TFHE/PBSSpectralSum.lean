module
public import FormalProof4FHE.TFHE.PBSSpectralFused
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
abbrev Family := RoundIdx → Row stock → Poly

def squares (x : Family) := ∑ i, ∑ r, ∑ j, (x i r j:ℝ)^2

theorem squares_nonneg (x : Family) : 0 ≤ squares x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sum (x : Family) :
    (∑ w : RoundIdx × Row stock, rms (x w.1 w.2) ^ 2) = squares x/1024 := by
  simp only [Fintype.sum_prod_type,square,← Finset.sum_div,squares]

theorem paired (x y : Family) :
    (∑ i, total (x i) (y i))^2 ≤ (squares x/1024) * (squares y/1024) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w : RoundIdx × Row stock => rms (x w.1 w.2))
    (fun w : RoundIdx × Row stock => rms (y w.1 w.2))
  rw [energy_sum,energy_sum,Fintype.sum_prod_type] at h
  exact h

def maskCap : ℝ := 1330560 * 2^62

theorem summed (x y : Family) (hx : squares x ≤ 1360800000) (hy : squares y ≤ maskCap) :
    (∑ i, allowance (x i) (y i)) ≤ 3200 := by
  have hp : (∑ i, total (x i) (y i)) ≤ 89240000000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    refine (paired x y).trans ((mul_le_mul
      (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 1024))
      (div_le_div_of_nonneg_right hy (by norm_num : (0:ℝ) ≤ 1024))
      (div_nonneg (squares_nonneg _) (by norm_num)) (by norm_num)).trans ?_)
    norm_num [maskCap]
  simp only [allowance,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,RoundIdx,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp factor_bounds.1) le_rfl).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right factor_bounds.2 (by positivity)) le_rfl).trans ?_
  norm_num [stock,tfhepp]
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
